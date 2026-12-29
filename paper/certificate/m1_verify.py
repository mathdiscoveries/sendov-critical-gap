"""Exact zero-float verifier for Sendov quantitative critical-gap certificates."""

# Standard Library
import argparse
from fractions import Fraction
import hashlib
import json
import math
import sys

# First Party
import charter_check as cc
import exact_qi as eq
import m1_certs as mc

PolyQ = list[Fraction]

PLANT_CHOICES = (
    'none',
    'overclaimed-c2',
    'false-miller-lemma4-complex',
    'false-scalar-polar-n6',
    'false-uniform-two-channel',
    'tampered-bernstein-cut',
    'overclaimed-quartic-inv-n',
)


def p_add(p_a: PolyQ, p_b: PolyQ) -> PolyQ:
    """Exact polynomial addition in Q[a]."""
    n_len = max(len(p_a), len(p_b))
    out = [
        (p_a[i] if i < len(p_a) else Fraction(0))
        + (p_b[i] if i < len(p_b) else Fraction(0))
        for i in range(n_len)
    ]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_sub(p_a: PolyQ, p_b: PolyQ) -> PolyQ:
    """Exact polynomial subtraction in Q[a]."""
    return p_add(p_a, [-val for val in p_b])


def p_mul(p_a: PolyQ, p_b: PolyQ) -> PolyQ:
    """Exact polynomial multiplication in Q[a]."""
    out = [Fraction(0)] * (len(p_a) + len(p_b) - 1)
    for i, c_a in enumerate(p_a):
        if c_a == 0:
            continue
        for j, c_b in enumerate(p_b):
            if c_b != 0:
                out[i + j] += c_a * c_b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_pow(poly: PolyQ, exp: int) -> PolyQ:
    """Exact non-negative integer power in Q[a]."""
    out: PolyQ = [Fraction(1)]
    base = poly
    rem = exp
    while rem > 0:
        if rem & 1:
            out = p_mul(out, base)
        base = p_mul(base, base)
        rem >>= 1
    return out


def p_scale(poly: PolyQ, scalar) -> PolyQ:
    """Exact rational scalar multiplication in Q[a]."""
    frac_s = Fraction(scalar)
    if frac_s == 0:
        return [Fraction(0)]
    return [c * frac_s for c in poly]


def p_eval(poly: PolyQ, val: Fraction) -> Fraction:
    """Horner evaluation in Q."""
    acc = Fraction(0)
    for coeff in reversed(poly):
        acc = acc * val + coeff
    return acc


def p_shift_affine(poly: PolyQ, lo: Fraction, hi: Fraction) -> PolyQ:
    """Compose poly(lo + (hi - lo) * u) for u in [0, 1]."""
    lin = [lo, hi - lo]
    acc: PolyQ = [poly[-1]]
    for coeff in reversed(poly[:-1]):
        acc = p_add(p_mul(acc, lin), [coeff])
    return acc


def bernstein_01(poly_u: PolyQ) -> list[Fraction]:
    """Exact Bernstein control coefficients of poly_u on [0, 1]."""
    deg = len(poly_u) - 1
    return [
        sum(
            (
                poly_u[i] * Fraction(math.comb(j, i), math.comb(deg, i))
                for i in range(j + 1)
                if poly_u[i] != 0
            ),
            Fraction(0),
        )
        for j in range(deg + 1)
    ]


def p_div_1_minus_a(poly: PolyQ, order: int = 1) -> PolyQ | None:
    """Exact division of poly(a) by (1 - a)^order; None if not divisible."""
    cur = list(poly)
    for _ in range(order):
        if sum(cur) != 0:
            return None
        quot = [Fraction(0)] * (len(cur) - 1)
        acc = Fraction(0)
        for idx in range(len(cur) - 1, 0, -1):
            acc += cur[idx]
            quot[idx - 1] = -acc
        cur = quot
    while len(cur) > 1 and cur[-1] == 0:
        cur.pop()
    return cur


def certify_pos(
    poly: PolyQ,
    lo: Fraction,
    hi: Fraction,
    strip_at_one: int = 0,
    max_depth: int = 6,
) -> tuple[bool, int, Fraction]:
    """Certify poly(a) > 0 on (lo, hi) via exact Bernstein subdivision."""
    if hi == 1 and strip_at_one > 0:
        stripped = p_div_1_minus_a(poly, strip_at_one)
        if stripped is None:
            return (False, 0, Fraction(0))
        poly = stripped
    stack = [(lo, hi, 0)]
    boxes = 0
    min_b_seen: Fraction | None = None
    while stack:
        cur_l, cur_h, depth = stack.pop()
        if p_eval(poly, cur_l) <= 0 or p_eval(poly, cur_h) <= 0:
            return (False, 0, Fraction(0))
        bern = bernstein_01(p_shift_affine(poly, cur_l, cur_h))
        b_min = min(bern)
        if b_min > 0:
            boxes += 1
            if min_b_seen is None or b_min < min_b_seen:
                min_b_seen = b_min
            continue
        if depth >= max_depth:
            return (False, 0, Fraction(0))
        mid = (cur_l + cur_h) / Fraction(2)
        stack.append((cur_l, mid, depth + 1))
        stack.append((mid, cur_h, depth + 1))
    return (True, boxes, min_b_seen if min_b_seen is not None else Fraction(0))


def build_polar_margin(deg: int, c_val: Fraction, x_poly: PolyQ) -> PolyQ:
    """Cleared-denominator univariate Polar margin polynomial in Q[a]."""
    m_cnt = deg - 1
    a_poly: PolyQ = [Fraction(0), Fraction(1)]
    one: PolyQ = [Fraction(1)]
    one_minus_a2: PolyQ = [Fraction(1), Fraction(0), Fraction(-1)]
    r_poly: PolyQ = [Fraction(1), -c_val, c_val]
    a_r = p_mul(a_poly, r_poly)
    q0 = p_mul(a_r, a_r)
    q1 = p_scale(p_mul(p_mul(a_r, one_minus_a2), x_poly), 2)
    q2 = p_mul(one_minus_a2, one_minus_a2)

    def int_quad_pow(k_pow: int) -> PolyQ:
        acc = [one]
        for _ in range(k_pow):
            nxt = [[Fraction(0)] for _ in range(len(acc) + 2)]
            for idx, p_coeff in enumerate(acc):
                nxt[idx] = p_add(nxt[idx], p_mul(p_coeff, q0))
                nxt[idx + 1] = p_add(nxt[idx + 1], p_mul(p_coeff, q1))
                nxt[idx + 2] = p_add(nxt[idx + 2], p_mul(p_coeff, q2))
            acc = nxt
        tot = [Fraction(0)]
        for deg_t, p_coeff in enumerate(acc):
            tot = p_add(tot, p_scale(p_coeff, Fraction(1, deg_t + 1)))
        return tot

    if m_cnt % 2 == 0:
        k_half = m_cnt // 2
        return p_sub(p_pow(r_poly, 2 * k_half), int_quad_pow(k_half))
    k_half = m_cnt // 2
    return p_sub(
        p_pow(r_poly, 4 * k_half + 2),
        p_mul(int_quad_pow(k_half), int_quad_pow(k_half + 1)),
    )


def build_origin_margin(
    deg: int,
    c_val: Fraction,
    x_poly: PolyQ,
    m_cap: Fraction,
) -> tuple[PolyQ, PolyQ, PolyQ]:
    """Build Origin margin, D(a), and odd-n secant cap polynomials in Q[a]."""
    m_cnt = deg - 1
    a_poly: PolyQ = [Fraction(0), Fraction(1)]
    a2_poly: PolyQ = [Fraction(0), Fraction(0), Fraction(1)]
    one: PolyQ = [Fraction(1)]
    r_poly: PolyQ = [Fraction(1), -c_val, c_val]
    r2_poly = p_mul(r_poly, r_poly)
    one_minus_x = p_sub(one, x_poly)
    big_a: PolyQ = [Fraction(1), Fraction(0), Fraction(m_cnt)]
    rb_poly = p_mul(a_poly, p_sub(p_scale(r2_poly, deg), [Fraction(m_cnt)]))
    d_poly = p_sub(p_mul(r_poly, big_a), rb_poly)
    kr_rd = p_add(
        p_mul(d_poly, d_poly),
        p_mul(p_mul(r_poly, big_a), p_mul(rb_poly, one_minus_x)),
    )
    q0 = r2_poly
    q1 = p_scale(p_mul(p_mul(a_poly, r_poly), x_poly), -2)
    q2 = a2_poly

    def conv_q(k_pow: int) -> list[PolyQ]:
        acc = [one]
        for _ in range(k_pow):
            nxt = [[Fraction(0)] for _ in range(len(acc) + 2)]
            for idx, p_coeff in enumerate(acc):
                nxt[idx] = p_add(nxt[idx], p_mul(p_coeff, q0))
                nxt[idx + 1] = p_add(nxt[idx + 1], p_mul(p_coeff, q1))
                nxt[idx + 2] = p_add(nxt[idx + 2], p_mul(p_coeff, q2))
            acc = nxt
        return acc

    if (deg - 2) % 2 == 0:
        k_half = (deg - 2) // 2
        acc = conv_q(k_half)
        int_rm1 = [Fraction(0)]
        for deg_t, p_coeff in enumerate(acc):
            int_rm1 = p_add(int_rm1, p_scale(p_coeff, Fraction(1, deg_t + 2)))
        cap_poly: PolyQ = [Fraction(1)]
    else:
        k_half = (deg - 3) // 2
        qk1 = conv_q(k_half - 1)
        a3_poly: PolyQ = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
        r3_poly = p_mul(r2_poly, r_poly)
        b0 = r3_poly
        b1 = p_add(
            p_scale(p_mul(r2_poly, a_poly), -3),
            p_scale(
                p_mul(p_mul(r2_poly, a_poly), one_minus_x),
                Fraction(3) + Fraction(2) * m_cap,
            ),
        )
        b2 = p_add(
            p_scale(p_mul(r_poly, a2_poly), 3),
            p_scale(p_mul(p_mul(r_poly, a2_poly), one_minus_x), -3),
        )
        b3 = p_scale(a3_poly, -1)
        poly_part = [[Fraction(0)] for _ in range(len(qk1) + 3)]
        for idx, p_coeff in enumerate(qk1):
            for j, b_j in enumerate((b0, b1, b2, b3)):
                poly_part[idx + j] = p_add(
                    poly_part[idx + j], p_mul(p_coeff, b_j)
                )
        int_rm1 = [Fraction(0)]
        for deg_t, p_coeff in enumerate(poly_part):
            int_rm1 = p_add(int_rm1, p_scale(p_coeff, Fraction(1, deg_t + 2)))
        cap_poly = p_sub(
            p_scale(r_poly, m_cap * m_cap),
            p_scale(p_mul(a_poly, one_minus_x), 2),
        )

    term2_rd = p_scale(p_mul(p_mul(a2_poly, d_poly), int_rm1), deg * m_cnt)
    lhs_rd = p_scale(p_mul(p_pow(r_poly, deg), d_poly), deg)
    return (p_sub(lhs_rd, p_add(kr_rd, term2_rd)), d_poly, cap_poly)


def verify_quartic_scalar_polar() -> dict[str, object]:
    """Theorem 1A: exact polynomial SOS & Bernstein check of c = 1/6 at n=4."""
    c_sixth = Fraction(1, 6)
    r_poly: PolyQ = [Fraction(1), -c_sixth, c_sixth]
    # Exact 4 R^3 (1 - J_3(a; R)):
    # 4 R^3 (1 - a^2) - ((a R + 1 - a^2)^4 - (a R)^4)
    a_poly: PolyQ = [Fraction(0), Fraction(1)]
    one_minus_a2: PolyQ = [Fraction(1), Fraction(0), Fraction(-1)]
    a_r = p_mul(a_poly, r_poly)
    sum_ar = p_add(a_r, one_minus_a2)
    lhs = p_scale(p_mul(p_pow(r_poly, 3), one_minus_a2), 4)
    rhs = p_sub(p_pow(sum_ar, 4), p_pow(a_r, 4))
    raw_num = p_sub(lhs, rhs)
    # Divide out (1 - a^2) = (1 - a)(1 + a): first divide by (1 - a)^4,
    # and compare directly with 4 * (1 - a^2) * (1 - a)^3 * P6(a) / 54!
    p6: PolyQ = [
        Fraction(162),
        Fraction(162),
        Fraction(0),
        Fraction(-73),
        Fraction(45),
        Fraction(-9),
        Fraction(1),
    ]
    expected = p_scale(
        p_mul(one_minus_a2, p_mul(p_pow([Fraction(1), Fraction(-1)], 3), p6)),
        Fraction(1, 54),
    )
    assert raw_num == expected, 'Quartic scalar polar identity mismatch'
    ok, boxes, min_b = certify_pos(p6, Fraction(0), Fraction(1))
    assert ok is True and boxes == 1 and min_b == Fraction(162)
    return {
        'boxes': boxes,
        'c_scalar_polar_sharp': '1/6',
        'identity_exact': True,
        'min_bernstein_p6': eq.frac_str(min_b),
    }


def verify_degree_partition(
    deg: int,
    c_str: str,
    pieces: tuple,
) -> dict[str, object]:
    """Verify 100% exact Fraction Bernstein Positivstellensatz for degree n."""
    c_val = Fraction(c_str)
    assert Fraction(0) < c_val < Fraction(1)
    m_cnt = deg - 1

    # Global side conditions on [0, 1]: n R(a)^2 - m > 0, D(a) > 0, grow(a) > 0
    r_poly: PolyQ = [Fraction(1), -c_val, c_val]
    r2_poly = p_mul(r_poly, r_poly)
    a_poly: PolyQ = [Fraction(0), Fraction(1)]
    big_a: PolyQ = [Fraction(1), Fraction(0), Fraction(m_cnt)]
    nr2_minus_m = p_sub(p_scale(r2_poly, deg), [Fraction(m_cnt)])
    d_global = p_sub(p_mul(r_poly, big_a), p_mul(a_poly, nr2_minus_m))
    grow_global = p_sub(
        p_scale(d_global, m_cnt), p_scale(p_mul(a_poly, r_poly), 2 * deg)
    )
    for tag, g_poly in (
        ('nR2_minus_m', nr2_minus_m),
        ('D_pos', d_global),
        ('grow_pos', grow_global),
    ):
        ok_g, _, _ = certify_pos(g_poly, Fraction(0), Fraction(1), max_depth=3)
        if not ok_g:
            raise ValueError(f'deg {deg} global condition {tag} failed')

    assert pieces, f'empty pieces for deg {deg}'
    cur_edge = Fraction(0)
    total_boxes = 0
    for lo_s, hi_s, mode, x0_s, x1_s, m_cap_s in pieces:
        lo = Fraction(lo_s)
        hi = Fraction(hi_s)
        if lo != cur_edge or not (lo < hi <= Fraction(1)):
            raise ValueError(f'deg {deg} broken partition at [{lo}, {hi}]')
        cur_edge = hi
        x0 = Fraction(x0_s)
        x1 = Fraction(x1_s)
        m_cap = Fraction(m_cap_s)
        if m_cap <= 0:
            raise ValueError(f'deg {deg} non-positive m_cap={m_cap}')
        x_lo = x0 + x1 * lo
        x_hi = x0 + x1 * hi
        if not (Fraction(-1) <= x_lo <= Fraction(1)):
            raise ValueError(f'deg {deg} cut x(lo)={x_lo} out of [-1, 1]')
        if not (Fraction(-1) <= x_hi <= Fraction(1)):
            raise ValueError(f'deg {deg} cut x(hi)={x_hi} out of [-1, 1]')
        x_poly: PolyQ = [x0, x1]

        if mode == 'polar_x1':
            if x0 != 1 or x1 != 0 or hi == 1:
                raise ValueError(f'deg {deg} invalid polar_x1 parameters')
            pm = build_polar_margin(deg, c_val, x_poly)
            ok_p, bp, _ = certify_pos(pm, lo, hi, strip_at_one=0, max_depth=5)
            if not ok_p:
                raise ValueError(f'deg {deg} polar_x1 failed on [{lo}, {hi}]')
            total_boxes += bp
        elif mode in ('interior_affine', 'bdry_affine'):
            at_bdry = hi == Fraction(1)
            if at_bdry and x0 + x1 != Fraction(1):
                raise ValueError(f'deg {deg} boundary cut must satisfy x(1)=1')
            pm = build_polar_margin(deg, c_val, x_poly)
            ok_p, bp, _ = certify_pos(
                pm, lo, hi, strip_at_one=(2 if at_bdry else 0), max_depth=5
            )
            if not ok_p:
                raise ValueError(f'deg {deg} polar failed on [{lo}, {hi}]')
            om, _, cap_poly = build_origin_margin(deg, c_val, x_poly, m_cap)
            if (deg - 2) % 2 == 1:
                ok_c, bc, _ = certify_pos(cap_poly, lo, hi, max_depth=4)
                if not ok_c:
                    raise ValueError(f'deg {deg} m_cap failed on [{lo}, {hi}]')
            else:
                bc = 0
            ok_o, bo, _ = certify_pos(
                om, lo, hi, strip_at_one=(1 if at_bdry else 0), max_depth=5
            )
            if not ok_o:
                raise ValueError(f'deg {deg} origin failed on [{lo}, {hi}]')
            total_boxes += bp + bo + bc
        else:
            raise ValueError(f'deg {deg} unknown mode {mode}')

    if cur_edge != Fraction(1):
        raise ValueError(f'deg {deg} partition ended at {cur_edge} != 1')

    return {
        'bernstein_boxes': total_boxes,
        'c_certified': eq.frac_str(c_val),
        'deg': deg,
        'exceeds_or_equals_inv_n': c_val >= Fraction(1, deg),
        'pieces': len(pieces),
    }


def verify_all_degree_center_window() -> list[dict[str, object]]:
    """Theorem 2B: exact rational check on a in [0, 1/(2n)] across degrees."""
    rows = []
    for deg in (3, 4, 5, 9, 10, 20, 100):
        # On a in [0, 1/(2n)] with R_0 = 1 - 1/(4n):
        # max(a + (1 - a^2)/R_0) <= 1/(2n) + 1/R_0 < 1 + 1/n, and
        # min(n * (1 - a^2) / R_0) >= n * (1 - 1/(4n^2)) / (1 - 1/(4n)).
        r0 = Fraction(4 * deg - 1, 4 * deg)
        upper_pow = (Fraction(1, 2 * deg) + Fraction(1) / r0) ** deg
        lower_den = (
            Fraction(deg) * (Fraction(1) - Fraction(1, 4 * deg * deg)) / r0
        )
        assert upper_pow < Fraction(3) < lower_den
        rows.append({
            'deg': deg,
            'lower_denom': eq.frac_str(lower_den),
            'r0': eq.frac_str(r0),
            'strictly_below_one': upper_pow < lower_den,
            'upper_num': eq.frac_str(upper_pow),
        })
    return rows


def verify_adversarial_and_barriers() -> dict[str, object]:
    """Theorem 3: Q[i] Schur-Cohn upper bounds & n=6 / n=9 moment barriers."""
    circle_rows = []
    for deg, a_s, t_strs, rlo_s in mc.PYTHAGOREAN_CIRCLE_WITNESSES:
        m_cnt = deg - 1
        a_f = Fraction(a_s)
        r_lo = Fraction(rlo_s)
        q_roots = [eq.qi(a_f)]
        for t_s in t_strs:
            z_pt = eq.pythagorean_unit_point(Fraction(t_s))
            q_roots.extend([z_pt, eq.qi_conj(z_pt)])
        if m_cnt % 2 == 1:
            q_roots.append(eq.qi(-1))
        poly = eq.poly_from_roots(q_roots)
        ok_disk, d_info = eq.certify_all_roots_closed_unit_disk(poly)
        assert ok_disk is True and d_info['boundary_deg'] == m_cnt
        out_ok, _ = eq.certify_all_roots_outside_closed_disk(
            eq.poly_deriv(poly), eq.qi(a_f), r_lo
        )
        assert out_ok is True
        c_upper = (Fraction(1) - r_lo) / (a_f * (Fraction(1) - a_f))
        assert c_upper < Fraction(1, 2)
        circle_rows.append({
            'a': eq.frac_str(a_f),
            'boundary_deg': d_info['boundary_deg'],
            'c_upper': eq.frac_str(c_upper),
            'deg': deg,
            'r_lo': eq.frac_str(r_lo),
        })

    interior_rows = []
    for deg, a_s, w1r_s, w1i_s, w0r_s, rlo_s in mc.THREE_CRIT_WITNESSES:
        a_f = Fraction(a_s)
        r_lo = Fraction(rlo_s)
        w1 = eq.qi(Fraction(w1r_s), Fraction(w1i_s))
        w0 = eq.qi(Fraction(w0r_s), Fraction(0))
        deriv = eq.poly_from_roots(
            [w1, eq.qi_conj(w1)] + [w0] * (deg - 3), lead=eq.qi(deg)
        )
        poly = eq.poly_antideriv_from(deriv, eq.qi(a_f))
        open_ok, _ = eq.schur_cohn_open_disk(poly)
        out_ok, _ = eq.certify_all_roots_outside_closed_disk(
            deriv, eq.qi(a_f), r_lo
        )
        assert open_ok is True and out_ok is True
        c_upper = (Fraction(1) - r_lo) / (a_f * (Fraction(1) - a_f))
        assert c_upper < Fraction(2, 5)
        interior_rows.append({
            'a': eq.frac_str(a_f),
            'c_upper': eq.frac_str(c_upper),
            'deg': deg,
            'open_unit_disk': open_ok,
            'r_lo': eq.frac_str(r_lo),
        })

    # Barrier 3A: Scalar polar J_{n-1}(a; 1) < 1 breaks immediately at n = 6!
    a6 = Fraction(9, 10)
    j5_val = ((a6 + 1 - a6 * a6) ** 6 - a6**6) / (
        Fraction(6) * (1 - a6 * a6)
    )
    assert j5_val > Fraction(1)

    # Barrier 3B: Exact rational n = 9 First-Moment Lune relaxation witness!
    n9 = 9
    m8 = 8
    a9 = Fraction(1, 3)
    k_copies = 5
    sum_re_w = k_copies * (a9 - 1) + (m8 - k_copies) * Fraction(-1)
    sigma9 = (Fraction(n9, m8) * sum_re_w - a9) / Fraction(m8)
    mod_prod_base = Fraction(1) + a9 * a9 - 2 * a9 * sigma9
    lhs_origin = Fraction(n9) * ((Fraction(1) - a9) ** k_copies)
    rhs_origin = abs(Fraction(1) + m8 * a9 * sigma9)
    assert abs(sigma9) <= Fraction(1)
    assert mod_prod_base**m8 > Fraction(n9 * n9)
    assert lhs_origin < rhs_origin

    return {
        'first_moment_lune_n9_barrier': {
            'a': eq.frac_str(a9),
            'lhs_origin_prod': eq.frac_str(lhs_origin),
            'mod_prod_exceeds_81': mod_prod_base**m8 > Fraction(81),
            'rhs_origin_cap': eq.frac_str(rhs_origin),
            'sigma': eq.frac_str(sigma9),
        },
        'pythagorean_circle_upper_bounds': circle_rows,
        'scalar_polar_n6_breakdown_j5': eq.frac_str(j5_val),
        'three_crit_interior_upper_bounds': interior_rows,
    }


def c_two_channel_bdry(deg: int) -> Fraction:
    """Exact closed-form boundary threshold c_n^{2ch,bdry} of Theorem 4."""
    num = (deg - 2) * (9 * deg * deg - 28 * deg + 27)
    den = 6 * deg * (deg**3 - 4 * deg * deg + 6 * deg - 5)
    return Fraction(num, den)


def verify_two_channel_barrier_witness(
    deg: int,
    c_val: Fraction,
    eps: Fraction,
) -> tuple[bool, dict[str, str]]:
    """Certify in pure Fraction that (a, x) satisfies both raw channels."""
    if not (Fraction(0) < c_val <= Fraction(1)):
        return (False, {'reason': 'c_outside_unit_domain'})
    m_cnt = deg - 1
    a_val = Fraction(1) - eps
    xi_pol_sup = c_val + Fraction(m_cnt - 4, 6)
    xi_orig_inf = Fraction(2 * m_cnt - 1 - deg * deg * c_val) * Fraction(
        m_cnt * (m_cnt - 2), deg * (3 * m_cnt - 2)
    )
    if xi_orig_inf >= xi_pol_sup or xi_pol_sup <= Fraction(0):
        return (False, {'reason': 'c_not_above_threshold'})
    xi_lo = max(Fraction(0), xi_orig_inf)
    xi = (xi_lo + xi_pol_sup) / Fraction(2)
    x_val = Fraction(1) - xi * eps
    if not (Fraction(-1) < x_val < Fraction(1)):
        return (False, {'reason': 'x_out_of_range'})
    r_val = Fraction(1) - c_val * a_val * (Fraction(1) - a_val)
    if not (a_val < r_val < Fraction(1)):
        return (False, {'reason': 'invalid_radius'})
    s1 = (Fraction(1) - a_val * a_val) / r_val

    # 1. Exact closed-form lower bound on Polar integral via L(t) = a + s1*x*t:
    k1 = s1 * x_val
    polar_lb = ((a_val + k1) ** deg - a_val**deg) / (Fraction(deg) * k1)
    if polar_lb <= Fraction(1):
        return (False, {'reason': 'polar_lb_not_above_one'})

    # 2. Exact closed-form lower bound on Origin integral via Bernoulli:
    at = a_val / r_val
    if deg == 4:
        orig_lb = (
            Fraction(1, 2)
            - Fraction(2, 3) * at * x_val
            + Fraction(1, 4) * at * at
        )
    else:

        def int_t_pow(q_exp: int) -> Fraction:
            om = Fraction(1) - at
            num = Fraction(1) - (om ** (q_exp + 1)) * (
                Fraction(1) + Fraction(q_exp + 1) * at
            )
            den = at * at * Fraction((q_exp + 1) * (q_exp + 2))
            return num / den

        def int_t2_pow(q_exp: int) -> Fraction:
            om = Fraction(1) - at
            poly_at = (
                Fraction(2)
                + Fraction(2 * (q_exp + 1)) * at
                + Fraction((q_exp + 1) * (q_exp + 2)) * at * at
            )
            num = Fraction(2) - (om ** (q_exp + 1)) * poly_at
            den = (
                at
                * at
                * at
                * Fraction((q_exp + 1) * (q_exp + 2) * (q_exp + 3))
            )
            return num / den

        orig_lb = int_t_pow(deg - 2) + (
            Fraction(deg - 2)
            * at
            * (Fraction(1) - x_val)
            * int_t2_pow(deg - 4)
        )

    big_a = Fraction(m_cnt) * a_val * a_val + Fraction(1)
    big_b = a_val * (Fraction(deg) * r_val - Fraction(m_cnt) / r_val)
    w_sq = big_a * big_a - 2 * big_a * big_b * x_val + big_b * big_b
    rem = Fraction(deg) * (r_val**m_cnt) - (
        Fraction(deg * m_cnt)
        * (r_val ** (m_cnt - 2))
        * a_val
        * a_val
        * orig_lb
    )
    if not (rem < 0 or w_sq > rem * rem):
        return (False, {'reason': 'origin_lb_failed'})

    return (
        True,
        {
            'a': eq.frac_str(a_val),
            'c_tested': eq.frac_str(c_val),
            'polar_lb_minus_1_pos': str(polar_lb > Fraction(1)),
            'x': eq.frac_str(x_val),
        },
    )


def verify_two_channel_threshold_and_collapse() -> dict[str, object]:
    """Theorem 4: closed-form c_n^{2ch,bdry} witnesses & interior decay."""
    rows = []
    for deg in (4, 5, 6, 8, 9, 10, 20, 50, 100):
        c_crit = c_two_channel_bdry(deg)
        assert c_crit < Fraction(3, 2 * deg)
        eps = Fraction(1, 10000 * deg * deg)
        c_tight = c_crit + Fraction(1, 100 * deg * deg)
        ok_tight, info_tight = verify_two_channel_barrier_witness(
            deg, c_tight, eps
        )
        ok_3_2n, _ = verify_two_channel_barrier_witness(
            deg, Fraction(3, 2 * deg), eps
        )
        assert ok_tight is True and ok_3_2n is True
        rows.append({
            'c_crit': eq.frac_str(c_crit),
            'c_tight_feasible': ok_tight,
            'c_tight_tested': info_tight['c_tested'],
            'deg': deg,
            'three_over_2n_feasible': ok_3_2n,
        })

    # Interior exponential collapse at a = 1/2, c = 1/10, n = 100:
    # Origin LHS = 100 * (1 - 1/40)^99 < 99 * (1/2)^2 = 99/4!
    lhs_100 = Fraction(100) * (Fraction(39, 40) ** 99)
    rhs_w_floor = Fraction(99, 4)
    assert lhs_100 < rhs_w_floor

    return {
        'boundary_threshold_witnesses': rows,
        'interior_origin_collapse_n100': {
            'a': '1/2',
            'c': '1/10',
            'origin_lhs_lt_ma2': lhs_100 < rhs_w_floor,
        },
    }


def run_planted_false(variant: str) -> int:
    """Execute planted false variants (must exit non-zero)."""
    if variant == 'overclaimed-c2':
        # Falsely claim c_2 = 3/5 > 1/2; refuted by p_2(z) = (z - 9/10)(z + 1).
        a_val = Fraction(9, 10)
        poly2 = eq.poly_from_roots([eq.qi(a_val), eq.qi(-1)])
        claimed_r = Fraction(1) - Fraction(3, 5) * a_val * (1 - a_val)
        in_claimed, _ = eq.has_root_in_closed_disk(
            eq.poly_deriv(poly2), eq.qi(a_val), claimed_r
        )
        if not in_claimed:
            print(
                f'CAUGHT overclaimed-c2: p_2 at a=9/10 has no critical point '
                f'within R={claimed_r}',
                file=sys.stderr,
            )
            return 2
        return 0

    if variant == 'false-miller-lemma4-complex':
        # Falsely assert Miller's real-quartic Lemma 4 holds over C[z].
        poly4, beta = cc.build_miller_quartic()
        deriv4 = eq.poly_deriv(poly4)
        half_c = (Fraction(1) + beta) / Fraction(2)
        beyond, _ = eq.certify_all_roots_outside_closed_disk(
            deriv4, eq.qi(beta), half_c
        )
        norm_sq = eq.qi_norm_sq(eq.poly_eval(deriv4, eq.qi(beta)))
        cap_sq = (Fraction(1) + beta) ** 4
        if beyond and norm_sq > cap_sq:
            print(
                f'CAUGHT false-miller-lemma4-complex: |P\'(beta)|^2={norm_sq} '
                f'> (1+beta)^4={cap_sq}',
                file=sys.stderr,
            )
            return 3
        return 0

    if variant == 'false-scalar-polar-n6':
        # Falsely extrapolate low-degree J_{n-1}(a; 1) < 1 to n = 6.
        a6 = Fraction(9, 10)
        j5 = ((a6 + 1 - a6 * a6) ** 6 - a6**6) / (
            Fraction(6) * (1 - a6 * a6)
        )
        if j5 > Fraction(1):
            print(
                f'CAUGHT false-scalar-polar-n6: J_5(9/10; 1)={j5} > 1',
                file=sys.stderr,
            )
            return 4
        return 0

    if variant == 'false-uniform-two-channel':
        # Falsely claim c = 1/10 is provable at n = 20 from two-channel system.
        ok_feas, info = verify_two_channel_barrier_witness(
            20, Fraction(1, 10), Fraction(1, 4000000)
        )
        if ok_feas:
            print(
                f'CAUGHT false-uniform-two-channel: two-channel witness '
                f'feasible at n=20, c=1/10 (a={info["a"]})',
                file=sys.stderr,
            )
            return 5
        return 0

    if variant == 'tampered-bernstein-cut':
        # Tamper with n = 9 certificate by forcing x = 1 across [0, 9/10].
        bad_pieces = (
            ('0', '9/10', 'polar_x1', '1', '0', '1'),
            ('9/10', '1', 'bdry_affine', '7/30', '23/30', '1/5'),
        )
        try:
            verify_degree_partition(9, '1/9', bad_pieces)
        except ValueError as exc:
            print(f'CAUGHT tampered-bernstein-cut: {exc}', file=sys.stderr)
            return 6
        return 0

    if variant == 'overclaimed-quartic-inv-n':
        # Falsely claim our CS-relaxed Sendov certificate proves c_4 >= 1/4.
        c4_str, p4 = mc.CERT_PARTITIONS_4_20[4]
        res4 = verify_degree_partition(4, c4_str, p4)
        # Also verify c = 1/4 > 163/684 fails CS-relaxed two-channel at a -> 1.
        cut4 = [Fraction(6, 7), Fraction(1, 7)]
        pm4 = p_div_1_minus_a(
            build_polar_margin(4, Fraction(1, 4), cut4),
            2,
        )
        om4, _, _ = build_origin_margin(
            4, Fraction(1, 4), cut4, Fraction(1)
        )
        om4_s = p_div_1_minus_a(om4, 1)
        comb = Fraction(6) * sum(om4_s) + Fraction(28) * sum(pm4)
        if res4['exceeds_or_equals_inv_n'] is False and comb < 0:
            print(
                f'CAUGHT overclaimed-quartic-inv-n: tested constant c = '
                f'{res4["c_certified"]} < 1/4 (CS boundary cap 163/684, '
                f'comb={comb} < 0)',
                file=sys.stderr,
            )
            return 7
        return 0

    raise ValueError(f'unknown planted variant: {variant}')


def build_parser() -> argparse.ArgumentParser:
    """Build CLI parser where every option has a single-letter short alias."""
    parser = argparse.ArgumentParser(
        description='Exact zero-float verifier for Sendov critical-gap certificates.'
    )
    parser.add_argument(
        '-p',
        '--plant',
        choices=PLANT_CHOICES,
        default='none',
        help='Execute a planted false variant (must exit non-zero).',
    )
    parser.add_argument(
        '-o',
        '--output',
        default='',
        help='Optional path to write canonical JSON receipt with SHA-256.',
    )
    parser.add_argument(
        '-q',
        '--quiet',
        action='store_true',
        help='Suppress human-readable stdout summary.',
    )
    return parser


def run_all_verifications() -> dict[str, object]:
    """Run all exact rational certificate verifications."""
    t1_quartic = verify_quartic_scalar_polar()
    deg_rows = []
    for deg in sorted(mc.CERT_PARTITIONS_4_20):
        c_str, pieces = mc.CERT_PARTITIONS_4_20[deg]
        deg_rows.append(verify_degree_partition(deg, c_str, pieces))
    center_rows = verify_all_degree_center_window()
    adversarial = verify_adversarial_and_barriers()
    threshold = verify_two_channel_threshold_and_collapse()
    return {
        'adversarial_and_barriers': adversarial,
        'all_degree_center_window': center_rows,
        'certified_degrees_4_to_20': deg_rows,
        'problem': 'sendov-critical-gap',
        'quartic_scalar_polar_sos': t1_quartic,
        'two_channel_threshold': threshold,
    }


def main(argv=None) -> int:
    """CLI entry point."""
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.plant != 'none':
        return run_planted_false(args.plant)

    payload = cc.stringify_keys(run_all_verifications())
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    digest = hashlib.sha256(canonical.encode('utf-8')).hexdigest()
    payload['sha256'] = digest

    if args.output:
        with open(args.output, 'w', encoding='utf-8') as handle:
            json.dump(payload, handle, sort_keys=True, indent=2)
            handle.write('\n')

    if not args.quiet:
        degs = payload['certified_degrees_4_to_20']
        tot_boxes = sum(row['bernstein_boxes'] for row in degs)
        tot_pieces = sum(row['pieces'] for row in degs)
        inv_degs = [
            row['deg'] for row in degs if row['exceeds_or_equals_inv_n']
        ]
        non_inv = [
            f"c_{row['deg']} >= {row['c_certified']}"
            for row in degs
            if not row['exceeds_or_equals_inv_n']
        ]
        print(
            f'Theorem 1 (n=4 complex): scalar_polar c=1/6 SOS+Bernstein ok, '
            f'two-channel upgraded c_4>={degs[0]["c_certified"]}'
        )
        print(
            f'Theorem 2 (n=4..20 all complex + all-n center window): '
            f'{len(degs)}/17 degrees certified (pieces={tot_pieces}, '
            f'boxes={tot_boxes}, {", ".join(non_inv)}, '
            f'c_n >= 1/n on n={inv_degs[0]}..{inv_degs[-1]})'
        )
        p2 = payload['adversarial_and_barriers']
        print(
            f'Theorem 3 (Gaussian-rational upper bounds & barriers): '
            f'circle_witnesses={len(p2["pythagorean_circle_upper_bounds"])} '
            f'interior_3crit={len(p2["three_crit_interior_upper_bounds"])} '
            f'n=9_lune_barrier=True'
        )
        p3 = payload['two_channel_threshold']
        print(
            f'Theorem 4 (Two-channel boundary threshold c_n^2ch ~ 3/(2n)): '
            f'{len(p3["boundary_threshold_witnesses"])}/9 exact Fraction '
            f'witness pairs certified'
        )
        print(f'sha256={digest}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
