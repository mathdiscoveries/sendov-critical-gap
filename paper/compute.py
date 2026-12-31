"""Exact certificate calculations and selected counts for the Sendov critical gap.

The script reads the local files under `data/`, `trust-boundary.json` and
`certificate/m1_receipt.json`, and re-derives each certificate in
`fractions.Fraction` arithmetic:

* the ten-line Concept-in-Action box (run verbatim inside
  `concept_in_action`);
* the cubic identity and sharpness family (Theorem 1.1);
* the quartic scalar identity and P_6 (Theorem 1.2);
* all twelve pieces of the c_4 >= 31/100 partition, with every Bernstein
  check, and the two-channel defeat witness (calculation group 2);
* all eleven Q[i] witnesses: exact antiderivative, Schur-Cohn open-disk
  recursion, critical radius and upper bound (calculation group 3);
* the two-channel ceilings for 3 <= n <= 100, Gauss-Lucas identities, Cohn
  SC2 sign flips, the Borcea cap family and the centre windows (calculation
  groups 4 and 5);
* the tallies of the companion Python certificates and of the Lean
  receipts (the full Proposition 3.2 positivity replay is
  `certificate/m1_verify.py`).

Emitter records the quantities computed here. Section 1.3 reports the 90
sanity theorems and 20 selected hypothesis witnesses directly from Sanity.lean
and trust-boundary.json, respectively.

The 18 hashes in data/lean_inventory.json describe the archived snapshot in
data/lean_receipt.json (sources_sha256 below). For the verification closure
of this edition see trust-boundary.json.

    669b4d1c29113d45075196ef9ec042e2190f42fa790dea9773eb5926749a3c69
"""

# Standard Library
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

# First Party
from ouropen_emit import Emitter

DATA = HERE / 'data'
ONE_THIRD = Fraction(1, 3)
THREE_TENTHS = Fraction(3, 10)

# ---------------------------------------------------------------------------
# Input files
# ---------------------------------------------------------------------------


def load_json(name):
    return json.loads((DATA / name).read_text(encoding='utf-8'))


def frac(text):
    return Fraction(text)


# ---------------------------------------------------------------------------
# Formatting helpers (computed strings only)
# ---------------------------------------------------------------------------


def dec6(value):
    """Round a positive Fraction to six decimals (half up)."""
    scaled = value * 10**6
    q = math.floor(scaled + Fraction(1, 2))
    return f'{q // 10**6}.{q % 10**6:06d}'


def dec_ceil(value, digits=6):
    """Round a non-negative Fraction upward, leaving exact values at this precision unchanged."""
    scale = 10**digits
    scaled = Fraction(value) * scale
    q = math.floor(scaled) + (0 if scaled.denominator == 1 else 1)
    if Fraction(q, scale) < value:
        raise AssertionError('dec_ceil failed')
    return f'{q // scale}.{q % scale:0{digits}d}'


def dec_floor(value, digits=6):
    """Round a non-negative Fraction downward, leaving exact values at this precision unchanged."""
    scale = 10**digits
    q = math.floor(Fraction(value) * scale)
    if Fraction(q, scale) > value:
        raise AssertionError('dec_floor failed')
    return f'{q // scale}.{q % scale:0{digits}d}'


def sci4_floor(value):
    """Four-significant-digit scientific notation rounded downward."""
    if value <= 0:
        raise ValueError('sci4_floor expects a positive value')
    orig = Fraction(value)
    v = orig
    exp = 0
    while v >= 10:
        v /= 10
        exp += 1
    while v < 1:
        v *= 10
        exp -= 1
    digits = math.floor(v * 1000)
    if Fraction(digits, 1000) * (Fraction(10)**exp) > orig:
        raise AssertionError('sci4_floor exceeded original value')
    mant = f'{digits // 1000}.{digits % 1000:03d}'
    if exp == 0:
        return mant
    return rf'{mant}\times 10^{{{exp}}}'


def sci4(value):
    """Four-significant-digit scientific notation in TeX."""
    if value <= 0:
        raise ValueError('sci4 expects a positive value')
    exp = 0
    while value >= 10:
        value /= 10
        exp += 1
    while value < 1:
        value *= 10
        exp -= 1
    digits = math.floor(value * 1000 + Fraction(1, 2))
    if digits >= 10000:
        digits //= 10
        exp += 1
    mant = f'{digits // 1000}.{digits % 1000:03d}'
    if exp == 0:
        return mant
    return rf'{mant}\times 10^{{{exp}}}'


def tex_frac(value):
    value = Fraction(value)
    if value.denominator == 1:
        return str(value.numerator)
    return f'{value.numerator}/{value.denominator}'


def tex_poly(coeffs, var='a'):
    """Render a low-to-high integer polynomial in descending powers."""
    out = ''
    for k in range(len(coeffs) - 1, -1, -1):
        c = coeffs[k]
        if c == 0:
            continue
        if c.denominator != 1:
            raise ValueError('tex_poly expects integer coefficients')
        mag = abs(c.numerator)
        sign = '-' if c < 0 else '+'
        if k == 0:
            term = str(mag)
        else:
            mono = var if k == 1 else f'{var}^{k}'
            term = mono if mag == 1 else f'{mag}{mono}'
        if not out:
            out = term if sign == '+' else '-' + term
        else:
            out += sign + term
    return out


def tex_set(values):
    return r'\{' + ','.join(str(v) for v in values) + r'\}'


def tex_gauss(re_part, im_part):
    sign = '-' if im_part < 0 else '+'
    return f'{tex_frac(re_part)}{sign}({tex_frac(abs(im_part))})i'


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic over Q (coefficient lists, low to high)
# ---------------------------------------------------------------------------


def ptrim(p):
    out = [Fraction(v) for v in p]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def padd(p, q):
    out = [Fraction(0)] * max(len(p), len(q))
    for i, v in enumerate(p):
        out[i] += v
    for i, v in enumerate(q):
        out[i] += v
    return ptrim(out)


def pneg(p):
    return [-v for v in p]


def psub(p, q):
    return padd(p, pneg(q))


def pscale(p, s):
    return ptrim([v * Fraction(s) for v in p])


def pmul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, vi in enumerate(p):
        if vi:
            for j, vj in enumerate(q):
                if vj:
                    out[i + j] += vi * vj
    return ptrim(out)


def ppow(p, e):
    out = [Fraction(1)]
    for _ in range(e):
        out = pmul(out, p)
    return out


def peval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def pcompose_affine(p, c0, c1):
    """Return p(c0 + c1 * u) as a polynomial in u."""
    base = [Fraction(c0), Fraction(c1)]
    acc = [Fraction(0)]
    for c in reversed(p):
        acc = padd(pmul(acc, base), [c])
    return acc


def pdiv_one_minus(p, power=1):
    """Exact division of p(a) by (1 - a)^power; fails on a remainder."""
    cur = ptrim(p)
    for _ in range(power):
        if peval(cur, Fraction(1)) != 0:
            raise ValueError('nonzero remainder at a = 1')
        quot, run = [], Fraction(0)
        for k in range(len(cur) - 1):
            run += cur[k]
            quot.append(run)
        cur = ptrim(quot) if quot else [Fraction(0)]
    return cur


def pdiv_exact(p, d):
    """Exact long division p / d; fails unless the remainder is zero."""
    rem, d = ptrim(p), ptrim(d)
    if len(rem) < len(d):
        raise ValueError('divisor degree exceeds dividend degree')
    quot = [Fraction(0)] * (len(rem) - len(d) + 1)
    for shift in range(len(quot) - 1, -1, -1):
        coef = rem[shift + len(d) - 1] / d[-1] if len(rem) > shift + len(
            d) - 1 else Fraction(0)
        quot[shift] = coef
        if coef:
            rem = psub(rem, [Fraction(0)] * shift + pscale(d, coef))
    if any(rem):
        raise ValueError('nonzero remainder in exact division')
    return ptrim(quot)


def bernstein_01(p):
    p = ptrim(p)
    deg = len(p) - 1
    if deg == 0:
        return [p[0]]
    return [
        sum(p[k] * Fraction(math.comb(j, k), math.comb(deg, k))
            for k in range(j + 1))
        for j in range(deg + 1)
    ]


def bern_min(p, lo, hi):
    """Minimum Bernstein coefficient of p on [lo, hi]."""
    return min(bernstein_01(pcompose_affine(p, lo, hi - lo)))


A_VAR = [Fraction(0), Fraction(1)]
ONE_MINUS_A = [Fraction(1), Fraction(-1)]
ONE_MINUS_A2 = [Fraction(1), Fraction(0), Fraction(-1)]


def radius_poly(c):
    """R(a) = 1 - c a (1 - a) as a polynomial in a."""
    return psub([Fraction(1)], pscale(pmul(A_VAR, ONE_MINUS_A), c))


def isqrt_floor(value, digits):
    """Largest k / 10^digits with (k / 10^digits)^2 <= value."""
    scale = 10**digits
    k = math.isqrt(math.floor(value * scale * scale))
    while Fraction(k + 1, scale)**2 <= value:
        k += 1
    while Fraction(k, scale)**2 > value:
        k -= 1
    return Fraction(k, scale)


def gap_upper(a, r_lo):
    """Upper bound (1 - r_lo) / (a (1 - a)) from a witness at basepoint a."""
    return (1 - r_lo) / (a * (1 - a))


# ---------------------------------------------------------------------------
# Concept in Action (the ten lines of the box, verbatim and in order)
# ---------------------------------------------------------------------------


def concept_in_action():
    from fractions import Fraction as F
    assert F(2*(9*16 - 28*4 + 27), 24*19) == F(59, 228)
    assert F(7600,26477) < F(27086,92391) < F(3,10) < F(31,100)
    a, xt, c = F(99999, 100000), F(999999, 1000000), F(31, 100)
    R = 1 - c * a * (1 - a)
    A, B, s1 = 3*a*a + 1, a*(4*R - 3/R), (1 - a*a) / R
    q = F(1, 2) - F(2, 3)*(a/R)*xt + F(1, 4)*(a/R)**2
    rem, w2 = 4*R**3 - 12*R*a*a*q, A*A - 2*A*B*xt + B*B
    assert (a + s1 * xt) ** 4 - a ** 4 > 4 * s1 * xt
    assert rem * rem < w2
    return {'a': a, 'xt': xt, 'c': c, 'rem': rem, 'w2': w2}


# ---------------------------------------------------------------------------
# Theorem 1.1: complex cubics
# ---------------------------------------------------------------------------


def cubic_section(em):
    c3 = ONE_THIRD
    R = radius_poly(c3)
    aR = pmul(A_VAR, R)
    lhs = pscale(
        psub(pscale(pmul(ppow(R, 2), ONE_MINUS_A2), 3),
             psub(ppow(padd(aR, ONE_MINUS_A2), 3), ppow(aR, 3))), 12)
    core = padd(ppow([Fraction(-3), Fraction(2)], 2), [Fraction(15)])
    rhs = pmul(pmul(ppow(ONE_MINUS_A2, 2), ppow(ONE_MINUS_A, 2)), core)
    em.check('cubic_polar_identity', lhs == rhs,
             '12(3R^2(1-a^2) - ((aR+1-a^2)^3-(aR)^3)) factorization')
    bern = bernstein_01(core)
    em.check('cubic_core_bernstein', min(bern) > 0, str(bern))
    em.emit('cubic_bern', 'polygon',
            tex='[' + ','.join(tex_frac(b) for b in bern) + ']',
            note='Bernstein polygon of (2a-3)^2+15 on [0,1]')
    em.emit('cubic_bern_min', min(bern))

    # Sharpness family p_a(z) = (z - a)(z^2 - 2u z + 1), u = (a^2 - 3)/4.
    u = pscale([Fraction(-3), Fraction(0), Fraction(1)], Fraction(1, 4))
    em.check('cubic_family_unit_circle',
             bern_min(padd([Fraction(1)], u), 0, 1) > 0
             and bern_min(psub([Fraction(1)], u), 0, 1) > 0,
             '|u(a)| < 1 on [0, 1]')
    disc_q = psub(
        padd(psub(ppow(A_VAR, 2), pscale(pmul(A_VAR, u), 2)),
             pscale(ppow(u, 2), 4)), [Fraction(3)])
    disc_expected = pscale(
        pmul(ppow(ONE_MINUS_A, 2), [Fraction(3), Fraction(0),
                                    Fraction(-1)]), Fraction(-1, 4))
    em.check('cubic_family_discriminant', disc_q == disc_expected,
             'quarter discriminant -(1-a)^2(3-a^2)/4')
    d2 = pscale(padd(psub(ppow(A_VAR, 2), pscale(pmul(A_VAR, u), 2)),
                     [Fraction(1)]), ONE_THIRD)
    d2_expected = pscale(
        [Fraction(2), Fraction(3), Fraction(2), Fraction(-1)], Fraction(1, 6))
    em.check('cubic_family_distance', d2 == d2_expected,
             'd(p_a, a)^2 = (2 + 3a + 2a^2 - a^3)/6')
    one_minus_d2 = psub([Fraction(1)], d2_expected)
    em.check('cubic_family_distance_factor',
             one_minus_d2 == pscale(
                 pmul(ONE_MINUS_A, [Fraction(4), Fraction(1), Fraction(-1)]),
                 Fraction(1, 6)), '1 - d^2 = (1-a)(4+a-a^2)/6')

    a = Fraction(999, 1000)
    d2_val = peval(d2, a)
    r_lo = isqrt_floor(d2_val, 8)
    c_up = gap_upper(a, r_lo)
    em.check('cubic_sharpness_upper', ONE_THIRD < c_up < Fraction(334, 1000),
             str(c_up))
    em.emit('cubic_a', a)
    em.emit('cubic_d2', d2_val)
    em.emit('cubic_rlo', r_lo)
    em.emit('cubic_cup', c_up)
    em.emit('cubic_cup_dec', dec_ceil(c_up))
    # Limit of (4 + a - a^2) / (6 a (1 + d)) at a = 1 equals 1/3.
    lim = Fraction(4 + 1 - 1, 6 * 1 * (1 + 1))
    em.check('cubic_family_limit', lim == ONE_THIRD, str(lim))


# ---------------------------------------------------------------------------
# Theorem 1.2: the quartic scalar identity and P_6
# ---------------------------------------------------------------------------


def quartic_scalar_section(em):
    c = Fraction(1, 6)
    R = radius_poly(c)
    aR = pmul(A_VAR, R)
    gap = psub(pscale(pmul(ppow(R, 3), ONE_MINUS_A2), 4),
               psub(ppow(padd(aR, ONE_MINUS_A2), 4), ppow(aR, 4)))
    # 216 * gap = 4 (1 - a^2)(1 - a)^3 P_6(a); recover P_6 by division.
    denom = pscale(pmul(ONE_MINUS_A2, ppow(ONE_MINUS_A, 3)), 4)
    p6 = pdiv_exact(pscale(gap, 216), denom)
    em.check('p6_integer_coefficients',
             all(v.denominator == 1 for v in p6), str(p6))
    em.check('p6_leading', p6[-1] == 1 and len(p6) == 7, str(p6))
    em.emit('p6_poly', 'P_6', tex=tex_poly(p6),
            note='P_6 recovered by exact division of the scalar identity')
    bern = bernstein_01(p6)
    em.emit('p6_bern_min', min(bern))
    # P_6 = a^6 + 9a^4(5 - a) + 73(1 - a^3) + 162 a + floor.
    nine = -p6[5]
    seventy3 = -p6[3]
    lin = p6[1]
    rewrite = padd(
        padd(ppow(A_VAR, 6),
             pscale(pmul(ppow(A_VAR, 4), [Fraction(5), Fraction(-1)]), nine)),
        padd(pscale(psub([Fraction(1)], ppow(A_VAR, 3)), seventy3),
             pscale(A_VAR, lin)))
    floor = psub(p6, rewrite)
    em.check('p6_rewrite', len(floor) == 1 and 5 * nine == p6[4],
             f'remainder {floor}')
    em.emit('p6_floor', floor[0])
    em.emit('p6_rewrite', 'P_6 rewrite',
            tex=(f'a^6+{nine}a^4(5-a)+{seventy3}(1-a^3)'
                 f'+{lin}a+{floor[0]}'),
            note='nonnegative decomposition of P_6 on [0,1]')
    em.check('p6_positive', floor[0] > 0 and min(bern) > 0, str(min(bern)))

    # Scalar polar sharpness: with a = 1 - e and R = 1 - c a e, the
    # numerator of 1 - J_3 is (1/2 - 3c) * 8 e^3 + O(e^4) for every c.
    for c_test in (Fraction(1, 6), Fraction(1, 5), Fraction(31, 100)):
        a_e = [Fraction(1), Fraction(-1)]
        e_poly = [Fraction(0), Fraction(1)]
        R_e = psub([Fraction(1)], pscale(pmul(a_e, e_poly), c_test))
        omd = pmul(e_poly, [Fraction(2), Fraction(-1)])
        aR_e = pmul(a_e, R_e)
        num = psub(pscale(pmul(ppow(R_e, 3), omd), 4),
                   psub(ppow(padd(aR_e, omd), 4), ppow(aR_e, 4)))
        coeffs = num + [Fraction(0)] * 4
        ok = (coeffs[0] == 0 and coeffs[1] == 0 and coeffs[2] == 0
              and coeffs[3] == 8 * (Fraction(1, 2) - 3 * c_test))
        em.check(f'j3_expansion_{c_test.numerator}_{c_test.denominator}', ok,
                 str(coeffs[:4]))


# ---------------------------------------------------------------------------
# Calculation group 2: the twelve-piece certificate for c_4 >= 31/100
# ---------------------------------------------------------------------------


def polar_secant_margin(c, lo, hi, x0, x1):
    R = radius_poly(c)
    xt = [x0, x1]
    for end in (lo, hi):
        if not -1 <= peval(xt, end) <= 1:
            raise ValueError('affine cut leaves [-1, 1]')
    d = psub([Fraction(1)], xt)
    a2, a3 = ppow(A_VAR, 2), ppow(A_VAR, 3)
    lhs = pscale(pmul(ppow(R, 3), psub([Fraction(1)], a3)), 12)
    t1 = pscale(pmul(pmul(a2, ppow(R, 2)), pmul(ONE_MINUS_A2, xt)), 18)
    fac = padd(xt, pscale(ppow(d, 2), Fraction(2, 3)))
    t2 = pscale(pmul(pmul(A_VAR, R), pmul(ppow(ONE_MINUS_A2, 2), fac)), 12)
    t3 = pscale(ppow(ONE_MINUS_A2, 3), 3)
    margin = psub(lhs, padd(t1, padd(t2, t3)))
    if hi == 1:
        margin = pdiv_one_minus(margin, 2)
    return bern_min(margin, lo, hi)


def origin_margin(c, lo, hi, x0, x1):
    R = radius_poly(c)
    xt = [x0, x1]
    d = psub([Fraction(1)], xt)
    A = [Fraction(1), Fraction(0), Fraction(3)]
    BR = pmul(A_VAR, psub(pscale(ppow(R, 2), 4), [Fraction(3)]))
    Dp = psub(pmul(A, R), BR)
    cj = psub(pscale(Dp, 3), pscale(pmul(A_VAR, R), 8))
    side = (bern_min(BR, lo, hi), bern_min(Dp, lo, hi), bern_min(cj, lo, hi))
    if side[0] < 0 or side[1] <= 0 or side[2] <= 0:
        raise ValueError('origin side conditions fail')
    KR = padd(ppow(Dp, 2), pmul(pmul(pmul(A, BR), R), d))
    RI = padd(
        psub(pscale(pmul(ppow(R, 2), ppow(A_VAR, 2)), 6),
             pscale(pmul(pmul(R, ppow(A_VAR, 3)), xt), 8)),
        pscale(ppow(A_VAR, 4), 3))
    margin = psub(pscale(pmul(Dp, ppow(R, 4)), 4), padd(KR, pmul(Dp, RI)))
    if hi == 1:
        margin = pdiv_one_minus(margin, 1)
    m = bern_min(margin, lo, hi)
    return m, [side[0], side[1], side[2], m]


def _lin_mul(la, lb):
    return (pmul(la[0], lb[0]),
            padd(pmul(la[0], lb[1]), pmul(la[1], lb[0])), pmul(la[1], lb[1]))


def _quad_add(qa, qb):
    return tuple(padd(qa[k], qb[k]) for k in range(3))


def _quad_sub(qa, qb):
    return tuple(psub(qa[k], qb[k]) for k in range(3))


def golden_margins(c, lo, hi, x0, x1, eta, m6, m2):
    """All Golden-Quartic checks on one piece.

    Returns (case2, case1, mins), where mins lists (minimum, strict) for
    every Bernstein check in order; strict is False for the checks that the
    Lean certificate tests with nonnegOn rather than posOn.
    """
    R = radius_poly(c)
    xt = [x0, x1]
    d = psub([Fraction(1)], xt)
    if peval(d, lo) < 0 or peval(d, hi) < 0:
        raise ValueError('d negative on a golden piece')
    mins = []

    def need(poly, strict=True, divide=0):
        if divide:
            poly = pdiv_one_minus(poly, divide)
        m = bern_min(poly, lo, hi)
        mins.append((m, strict))
        if m < 0 or (strict and m == 0):
            raise ValueError(f'golden check failed at check {len(mins)}: {m}')
        return m

    for cap, mult in ((m6, 6), (m2, 2)):
        need(psub([cap * cap], pscale(d, mult)), strict=False)

    a2, a3 = ppow(A_VAR, 2), ppow(A_VAR, 3)
    R2, R3 = ppow(R, 2), ppow(R, 3)
    C0 = psub(padd(pscale(R3, 4), pscale(pmul(a2, R), 4)),
              padd(pscale(pmul(A_VAR, R2), 6), a3))
    C1 = padd(psub(pscale(pmul(A_VAR, R2), 2),
                   pscale(pmul(a2, R), Fraction(8, 3))), a3)
    C2 = psub(pscale(pmul(a2, R), Fraction(4, 3)), a3)
    D0 = padd(psub(pscale(R2, 6), pscale(pmul(A_VAR, R), 8)), pscale(a2, 3))
    D1 = psub(pscale(pmul(A_VAR, R), Fraction(16, 3)),
              padd(pscale(R2, 2), pscale(a2, 3)))
    D2 = psub(pscale(a2, 3), pscale(pmul(A_VAR, R), Fraction(8, 3)))
    H0 = psub(pscale(A_VAR, 3), pscale(R, 4))
    H1 = psub(pscale(R, Fraction(8, 3)), pscale(A_VAR, 3))
    H2 = psub(pscale(A_VAR, 3), pscale(R, Fraction(4, 3)))
    for pol in (C0, C1, C2, D0, D1, D2, pneg(H0), pneg(H1), H2):
        need(pol)

    u3 = pscale(d, 2 * m2)
    yt_cap = pscale(ONE_MINUS_A, eta)
    s_cap = ppow(yt_cap, 2)
    im_v2 = padd(pscale(pmul(d, yt_cap), 9), pscale(d, 3 * m6))
    need(padd(psub([Fraction(1)], ppow(C2, 2)), padd(D2, pmul(H2, C2))))

    zero = [Fraction(0)]
    u3_l = (zero, u3)
    im_pi_l = (pscale(yt_cap, 3), padd(im_v2, u3))
    rv_lo_l = (pscale(s_cap, -3), zero)
    rv_hi_l = (zero, pmul(padd([Fraction(3)], pscale(d, 3)), d))

    case2 = []
    for rv in (rv_lo_l, rv_hi_l):
        p0 = (padd([Fraction(1)], rv[0]), psub(rv[1], pscale(d, 3)))
        j0 = (padd(C0, pmul(C2, rv[0])),
              padd(pscale(pmul(C1, d), 3), pmul(C2, rv[1])))
        jm = (j0[0], psub(j0[1], pmul(a3, u3)))
        e2 = (padd(D0, pmul(D2, rv[0])),
              padd(pscale(pmul(D1, d), 3), pmul(D2, rv[1])))
        ce = (padd(H0, pmul(H2, rv[0])),
              padd(pscale(pmul(H1, d), 3), pmul(H2, rv[1])))
        neg_ce = (pneg(ce[0]), pneg(ce[1]))
        for lf in (p0, jm, e2, neg_ce):
            for end in (lf[0], padd(lf[0], lf[1])):
                need(end)
        p0_u3 = (p0[0], padd(p0[1], u3))
        rhs_re = _quad_sub(_lin_mul(p0_u3, p0_u3), _lin_mul(jm, jm))
        rhs_im = _lin_mul(im_pi_l, im_pi_l)
        re_main = _quad_add(_lin_mul(p0, e2), _lin_mul(ce, j0))
        af0 = padd(padd(e2[0], pscale(pmul(a2, p0[0]), 3)),
                   padd(pscale(pmul(A_VAR, j0[0]), 3), pmul(a3, neg_ce[0])))
        af1 = padd(padd(e2[1], pscale(pmul(a2, p0[1]), 3)),
                   padd(pscale(pmul(A_VAR, j0[1]), 3), pmul(a3, neg_ce[1])))
        af_plus = (af0, padd(af1, pscale(u3, 6)))
        re_u3 = _lin_mul(u3_l, af_plus)
        im_e2 = (pscale(pmul(D1, yt_cap), 3),
                 padd(pmul(D2, im_v2), pscale(pmul(a2, u3), 3)))
        im_ce = (pscale(pmul(pneg(H1), yt_cap), 3),
                 padd(pmul(H2, im_v2), pscale(pmul(A_VAR, u3), 3)))
        im_j = (pscale(pmul(C1, yt_cap), 3),
                padd(pmul(C2, im_v2), pmul(a3, u3)))
        im_err = _quad_add(_lin_mul(im_pi_l, im_e2), _lin_mul(im_ce, im_j))
        tot = _quad_add(_quad_add(rhs_re, rhs_im),
                        _quad_add(re_main, _quad_add(re_u3, im_err)))
        half = Fraction(1, 2)
        for bp in (pneg(tot[0]),
                   pneg(padd(tot[0], pscale(tot[1], half))),
                   pneg(padd(tot[0], padd(tot[1], tot[2])))):
            case2.append(need(bp, divide=1 if hi == 1 else 0))

    u_max = m2
    need(psub(pscale(C1, 3), pscale(a3, 2 * m2)))
    need(psub(C0, pscale(C2, 3 * u_max * u_max)))
    iv0 = pscale(d, 3 * m6)
    d3 = padd(pscale(d, 3), pscale(ppow(d, 2), 3))
    pr_l = ([Fraction(1)], pscale(d, -3))
    pu_l = ([Fraction(3)], pscale(d, -9))
    pr_lo, pu_lo = padd(*pr_l), padd(*pu_l)
    pr_hi, pu_hi = pr_l[0], pu_l[0]
    dpr0, dpr2, dpi0 = padd(d3, u3), [Fraction(3)], padd(iv0, u3)
    er_l = (D0, pscale(pmul(D1, d), 3))
    eu_l = (pscale(D1, 3), pscale(pmul(D2, d), 9))
    er_hi, eu_hi = padd(*er_l), padd(*eu_l)
    der0 = padd(pmul(D2, d3), pscale(pmul(a2, u3), 3))
    der2 = pscale(D2, 3)
    dei0 = padd(pmul(D2, iv0), pscale(pmul(a2, u3), 3))
    hr_l = (H0, pscale(pmul(H1, d), 3))
    hu_l = (pscale(H1, -3), pscale(pmul(H2, d), -9))
    hr_lo = padd(*hr_l)
    hu_abs = padd(pscale(H1, -3), pscale(pmul(H2, d), 9))
    dhr0 = padd(pmul(H2, d3), pscale(pmul(A_VAR, u3), 3))
    dhr2 = pscale(H2, 3)
    dhi0 = padd(pmul(H2, iv0), pscale(pmul(A_VAR, u3), 3))
    jr_l = (C0, pscale(pmul(C1, d), 3))
    ju_l = (pscale(C1, 3), pscale(pmul(C2, d), 9))
    jr_hi, ju_hi = padd(*jr_l), padd(*ju_l)
    djr0 = padd(pmul(C2, d3), pmul(a3, u3))
    djr2 = pscale(C2, 3)
    dji0 = padd(pmul(C2, iv0), pmul(a3, u3))
    for sp in (pr_lo, pu_lo, pneg(hr_lo), hu_abs):
        need(sp)
    slope_q = _quad_add(
        _quad_add(_lin_mul(pr_l, eu_l), _lin_mul(pu_l, er_l)),
        _quad_add(_lin_mul(hr_l, ju_l), _lin_mul(hu_l, jr_l)))
    for k in (1, 2):
        need(pneg(slope_q[k]), strict=False)
    slope_u = padd(slope_q[0], padd(slope_q[1], slope_q[2]))
    neg_hr_hi = pneg(hr_lo)
    Q0 = padd(
        padd(pmul(pr_hi, dei0),
             padd(pmul(dpi0, er_hi),
                  padd(pmul(dpr0, dei0), pmul(dpi0, der0)))),
        padd(pmul(neg_hr_hi, dji0),
             padd(pmul(dhi0, jr_hi),
                  padd(pmul(dhr0, dji0), pmul(dhi0, djr0)))))
    Q1 = padd(padd(pmul(dpr0, eu_hi), pmul(pu_hi, der0)),
              padd(pmul(dhr0, ju_hi), pmul(hu_abs, djr0)))
    u3_coeff = padd(padd(pmul(dpr2, eu_hi), pmul(pu_hi, der2)),
                    padd(pmul(dhr2, ju_hi), pmul(hu_abs, djr2)))
    Q2 = padd(padd(pmul(dpr2, dei0), pmul(dpi0, der2)),
              padd(padd(pmul(dhr2, dji0), pmul(dhi0, djr2)),
                   pscale(u3_coeff, u_max)))
    P0 = padd(psub([Fraction(1)], ppow(C0, 2)), Q0)
    P1 = psub(slope_u, Q1)
    P2 = padd(pscale(pmul(C0, C2), 6), Q2)
    need(P2)
    case1 = []
    for idx, u_end in enumerate((yt_cap, [u_max])):
        neg_m = psub(pmul(P1, u_end), padd(P0, pmul(P2, ppow(u_end, 2))))
        divide = 1 if (hi == 1 and idx == 0) else 0
        case1.append(need(neg_m, divide=divide))
    return case2, case1, mins


def two_channel_feasible_q4(c, a, xt):
    """Both raw n = 4 two-channel inequalities hold at (a, xt)."""
    R = 1 - c * a * (1 - a)
    s1 = (1 - a * a) / R
    pol = ((a + s1 * xt)**4 - a**4) / (4 * s1 * xt)
    A = 3 * a * a + 1
    B = a * (4 * R - 3 / R)
    w_sq = A * A - 2 * A * B * xt + B * B
    at = a / R
    orig = 12 * R * a * a * (Fraction(1, 2) - Fraction(2, 3) * at * xt
                             + Fraction(1, 4) * at * at)
    rem = 4 * R**3 - orig
    return pol > 1 and (rem <= 0 or rem * rem < w_sq)


def quartic_section(em, certs, witness_c4_up):
    c = Fraction(31, 100)
    pieces = certs['quartic_pieces_c_31_100']
    eta = THREE_TENTHS
    cuts = [(frac(p['a_lo']), frac(p['a_hi'])) for p in pieces]
    em.check('q4_partition_covers', cuts[0][0] == 0 and cuts[-1][1] == 1
             and all(cuts[i][1] == cuts[i + 1][0]
                     for i in range(len(cuts) - 1)), 'gapless partition')
    rows, total = [], 0
    kinds = {'polar_only': 0, 'polar_origin': 0, 'polar_golden': 0}
    per_kind = {}
    mins = {}
    every = []  # (piece, minimum, strict) for every Bernstein check
    for idx, p in enumerate(pieces, start=1):
        lo, hi = frac(p['a_lo']), frac(p['a_hi'])
        x0, x1 = frac(p['x0']), frac(p['x1'])
        kind = p['kind']
        kinds[kind] += 1
        mp = polar_secant_margin(c, lo, hi, x0, x1)
        em.check(f'q4_piece{idx}_polar', mp > 0, str(mp))
        every.append((idx, mp, True))
        checks, orig_min, c1_min, c2_min, caps = 1, None, None, None, '---'
        if kind == 'polar_only':
            em.check('q4_polar_only_cut', (x0, x1) == (1, 0), 'cut xt = 1')
        elif kind == 'polar_origin':
            orig_min, o_mins = origin_margin(c, lo, hi, x0, x1)
            em.check(f'q4_piece{idx}_origin', orig_min > 0, str(orig_min))
            checks += len(o_mins)
            # The B R >= 0 side condition is the only nonstrict one.
            every.extend((idx, m, k > 0) for k, m in enumerate(o_mins))
        else:
            m6, m2 = frac(p['m6_cap']), frac(p['m2_cap'])
            c2, c1, g_mins = golden_margins(c, lo, hi, x0, x1, eta, m6, m2)
            c2_min, c1_min = min(c2), min(c1)
            checks += len(g_mins)
            every.extend((idx, m, strict) for m, strict in g_mins)
            caps = f'$({tex_frac(m6)},\\,{tex_frac(m2)})$'
        per_kind.setdefault(kind, set()).add(checks)
        total += checks
        mins[idx] = (mp, orig_min, c1_min, c2_min)
        if kind == 'polar_only':
            cut = '$1$'
        else:
            sign = '-' if x1 < 0 else '+'
            cut = (f'${tex_frac(x0)}{sign}({tex_frac(abs(x1))})a$')
        mid = orig_min if orig_min is not None else c1_min
        rows.append(' & '.join([
            f'${idx}$',
            f'$[{tex_frac(lo)},\\,{tex_frac(hi)}]$',
            r'\texttt{' + kind.replace('_', r'\_') + '}',
            cut,
            caps,
            f'${sci4_floor(mp)}$',
            f'${sci4_floor(mid)}$' if mid is not None else '---',
            f'${sci4_floor(c2_min)}$' if c2_min is not None else '---',
        ]) + r' \\')
    em.emit_table('quartic_pieces', '\n'.join(rows))
    em.check('q4_uniform_checks', all(len(v) == 1 for v in per_kind.values()),
             str(per_kind))
    n_origin = per_kind['polar_origin'].pop()
    n_golden = per_kind['polar_golden'].pop()
    em.check('q4_check_total',
             total == kinds['polar_only'] + kinds['polar_origin'] * n_origin
             + kinds['polar_golden'] * n_golden, str(total))
    em.emit('q4_pieces', len(pieces))
    em.emit('q4_polar_only', kinds['polar_only'])
    em.emit('q4_polar_origin', kinds['polar_origin'])
    em.emit('q4_polar_golden', kinds['polar_golden'])
    em.emit('q4_checks', total)
    zeros = [(i, strict) for i, m, strict in every if m == 0]
    em.check('q4_every_check_listed', len(every) == total, str(len(every)))
    em.check('q4_minima_nonnegative', all(m >= 0 for _, m, _ in every),
             'no negative Bernstein minimum')
    em.check('q4_zero_minima_nonstrict', all(not st for _, st in zeros),
             'every zero minimum is a nonnegOn check')
    em.check('q4_zero_minima_last_piece',
             all(i == len(pieces) for i, _ in zeros), str(zeros))
    em.emit('q4_checks_pos', sum(1 for _, m, _ in every if m > 0))
    em.emit('q4_checks_zero', len(zeros))
    em.emit('q4_checks_origin', n_origin)
    em.emit('q4_checks_golden', n_golden)
    first_origin = next(i for i, p in enumerate(pieces)
                        if p['kind'] == 'polar_origin')
    first_golden = next(i for i, p in enumerate(pieces)
                        if p['kind'] == 'polar_golden')
    em.emit('q4_first_cut', cuts[first_origin][0])
    em.emit('q4_golden_cut', cuts[first_golden][0])
    em.emit('q4_first_cut_dec', f'{float(cuts[first_origin][0]):.3f}')
    em.emit('q4_golden_cut_dec', f'{float(cuts[first_golden][0]):.2f}')
    last = len(pieces)
    em.emit('q4_last_polar_min', mins[last][0])
    em.emit('q4_last_case2_min', mins[last][3])
    em.emit('q4_first_polar_min', sci4_floor(mins[1][0]),
            tex=sci4_floor(mins[1][0]))

    # Two-channel defeat witness on the boundary layer.
    eps = Fraction(1, 100000)
    xi = Fraction(1, 10)
    a_w, xt_w = 1 - eps, 1 - xi * eps
    for c_test in (THREE_TENTHS, c):
        em.check(f'q4_defeat_{c_test.numerator}', two_channel_feasible_q4(
            c_test, a_w, xt_w), f'(a, xt) = ({a_w}, {xt_w})')
    snippet = concept_in_action()
    em.check('snippet_matches_witness',
             snippet['a'] == a_w and snippet['xt'] == xt_w
             and snippet['c'] == c, 'box values = defeat witness')
    em.emit('defeat_a', a_w)
    em.emit('defeat_xt', xt_w)
    em.emit('defeat_eps', eps)
    em.emit('defeat_xi', xi)
    em.emit('xi_orig4', xi_orig(4, c))
    em.emit('xi_pol4', xi_pol(4, c))
    em.check('defeat_xi_in_window', xi_orig(4, c) < xi < xi_pol(4, c),
             'xi between the boundary slopes')

    em.emit('c4_lo', c)
    thr4 = two_channel_threshold(4)
    em.emit('c4_twoch', thr4)
    em.emit('c4_twoch_dec', dec6(thr4))
    em.emit('c4_borcea', Fraction(1, 4))
    # Miller's 2004 constant, as pinned in refute_miller_2004_three_tenths.
    em.emit('miller_c', THREE_TENTHS)
    em.check('quartic_sandwich', Fraction(1, 4) < thr4 < THREE_TENTHS < c
             <= witness_c4_up, 'sandwich chain')
    em.emit('c4_gap_to_third', dec6(ONE_THIRD - c)[:6],
            tex=dec6(ONE_THIRD - c)[:6])


# ---------------------------------------------------------------------------
# Calculation group 3: exact Q[i] witnesses and the Schur-Cohn recursion
# ---------------------------------------------------------------------------


def qmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qpoly_eval(p, z):
    acc = (Fraction(0), Fraction(0))
    for c in reversed(p):
        acc = qadd(qmul(acc, z), c)
    return acc


def qpoly_deriv(p):
    return [(p[k][0] * k, p[k][1] * k) for k in range(1, len(p))]


def qpoly_shift_scale(p, center, radius):
    """p(center + radius * w) as a polynomial in w."""
    rad = (Fraction(radius), Fraction(0))
    acc = [(Fraction(0), Fraction(0))]
    for c in reversed(p):
        nxt = [(Fraction(0), Fraction(0))] * (len(acc) + 1)
        for i, v in enumerate(acc):
            nxt[i] = qadd(nxt[i], qmul(v, center))
            nxt[i + 1] = qadd(nxt[i + 1], qmul(v, rad))
        nxt[0] = qadd(nxt[0], c)
        acc = nxt
    while len(acc) > 1 and acc[-1] == (0, 0):
        acc.pop()
    return acc


def gaussian_primitive(p):
    """Clear denominators and content: Q[i][z] -> primitive Z[i][z]."""
    den = 1
    for re_v, im_v in p:
        den = math.lcm(den, re_v.denominator, im_v.denominator)
    out = [(int(r * den), int(i * den)) for r, i in p]
    g = 0
    for r, i in out:
        g = math.gcd(g, abs(r), abs(i))
    if g > 1:
        out = [(r // g, i // g) for r, i in out]
    return out


def schur_cohn_open_disk(p):
    """Every root of p in Q[i][z] lies in |z| < 1 (sufficient test)."""
    p = gaussian_primitive(p)
    deg = len(p) - 1
    if deg < 1 or p[-1] == (0, 0):
        return False, 0
    steps = 0
    for m in range(deg, 0, -1):
        am, a0 = p[m], p[0]
        if am[0]**2 + am[1]**2 <= a0[0]**2 + a0[1]**2:
            return False, steps
        cam = (am[0], -am[1])
        nxt, g = [], 0
        for k in range(1, m + 1):
            pk = p[k]
            cpmk = (p[m - k][0], -p[m - k][1])
            nr = (cam[0] * pk[0] - cam[1] * pk[1]
                  - (a0[0] * cpmk[0] - a0[1] * cpmk[1]))
            ni = (cam[0] * pk[1] + cam[1] * pk[0]
                  - (a0[0] * cpmk[1] + a0[1] * cpmk[0]))
            nxt.append((nr, ni))
            g = math.gcd(g, abs(nr), abs(ni))
        if g > 1:
            nxt = [(r // g, i // g) for r, i in nxt]
        p = nxt
        steps += 1
    return True, steps


def no_roots_in_open_disk(p):
    if p[0] == (0, 0):
        return False
    recip = [(r, -i) for r, i in reversed(p)]
    return schur_cohn_open_disk(recip)[0]


def antiderivative(a, crit):
    """p(z) = integral from a to z of n * prod (w - w_r)^{m_r} dw."""
    monic = [(Fraction(1), Fraction(0))]
    for (w, mult) in crit:
        neg = (-w[0], -w[1])
        for _ in range(mult):
            nxt = [(Fraction(0), Fraction(0))] * (len(monic) + 1)
            for i, c in enumerate(monic):
                nxt[i] = qadd(nxt[i], qmul(c, neg))
                nxt[i + 1] = qadd(nxt[i + 1], c)
            monic = nxt
    n = len(monic)
    p = [(Fraction(0), Fraction(0))] * (n + 1)
    a_q = (Fraction(a), Fraction(0))
    a_pow = (Fraction(1), Fraction(0))
    val = (Fraction(0), Fraction(0))
    for k in range(n):
        s = Fraction(n, k + 1)
        ck = (monic[k][0] * s, monic[k][1] * s)
        p[k + 1] = ck
        a_pow = qmul(a_pow, a_q)
        val = qadd(val, qmul(ck, a_pow))
    p[0] = (-val[0], -val[1])
    if qpoly_deriv(p) != [(c[0] * n, c[1] * n) for c in monic]:
        raise ValueError('antiderivative derivative mismatch')
    if qpoly_eval(p, a_q) != (0, 0):
        raise ValueError('antiderivative does not vanish at a')
    return p


def certify_witness(em, w, tag):
    n = w['n']
    a = frac(w['a'])
    r_lo = frac(w['R_lower'])
    crit = [((frac(c['re']), frac(c['im'])), c['mult'])
            for c in w['critical_points']]
    em.check(f'{tag}_basepoint', 0 < a < 1, str(a))
    em.check(f'{tag}_multiplicities', sum(m for _, m in crit) == n - 1,
             'critical multiplicities sum to n - 1')
    p = antiderivative(a, crit)
    ok, steps = schur_cohn_open_disk(p)
    em.check(f'{tag}_open_disk', ok and steps == n, f'steps {steps}')
    min_d2 = min((x - a)**2 + y**2 for (x, y), _ in crit)
    em.check(f'{tag}_radius', r_lo * r_lo <= min_d2, f'{r_lo}^2 vs {min_d2}')
    if r_lo * r_lo < min_d2:
        shifted = qpoly_shift_scale(qpoly_deriv(p), (a, Fraction(0)), r_lo)
        em.check(f'{tag}_critical_exclusion', no_roots_in_open_disk(shifted),
                 'no critical point in |z - a| < R_lower')
    nonreal = any(im for _, im in p)
    return {
        'n': n, 'family': w['family'], 'a': a, 'r_lo': r_lo,
        'c_up': gap_upper(a, r_lo), 'nonreal': nonreal,
        'mults': [m for _, m in crit], 'crit': crit,
    }


def witness_section(em, certs, m1):
    recs = [certify_witness(em, w, f'wit_n{w["n"]}')
            for w in certs['qi_witnesses']]
    nc = certify_witness(em, certs['nonconjugate_qi_witness_n12'], 'wit_qi')
    em.check('wit_real_coefficients', not any(r['nonreal'] for r in recs),
             'conjugate-closed witnesses have real coefficients')
    em.check('wit_qi_nonreal', nc['nonreal'], 'n = 12 witness is nonreal')
    by_n = {r['n']: r for r in recs}
    below_third = [r['n'] for r in recs if r['c_up'] < ONE_THIRD]
    below_310 = [r['n'] for r in recs if r['c_up'] < THREE_TENTHS]
    c25, c30 = by_n[25]['c_up'], by_n[30]['c_up']
    c4_lo = Fraction(31, 100)
    em.check('separation_chain', c30 < c25 < THREE_TENTHS < c4_lo,
             f'{c30} < {c25} < 3/10 < 31/100')
    em.check('nc_bound_not_below_third', nc['c_up'] > ONE_THIRD,
             str(nc['c_up']))

    em.emit('wit_count', len(recs) + 1)
    em.emit('wit_real_count', len(recs))
    em.emit('wit_degrees', 'degree set',
            tex=tex_set(sorted(by_n)), note='degrees with real witnesses')
    em.emit('wit_below_third', 'degree set', tex=tex_set(below_third),
            note='degrees whose certified bound is below 1/3')
    em.emit('wit_below_third_count', len(below_third))
    em.emit('wit_below_310', 'degree set', tex=tex_set(below_310),
            note='degrees whose certified bound is below 3/10')
    for n in sorted(by_n):
        r = by_n[n]
        em.emit(f'c{n}_up', r['c_up'])
        em.emit(f'c{n}_up_dec', dec_ceil(r['c_up']))
        em.emit(f'n{n}_a', r['a'])
        em.emit(f'n{n}_rlo', r['r_lo'])
    em.emit('c12qi_up', nc['c_up'])
    em.emit('c12qi_up_dec', dec_ceil(nc['c_up']))
    em.emit('n12qi_a', nc['a'])
    em.emit('n12qi_rlo', nc['r_lo'])
    (w1, m1_mult), (w2, m2_mult) = nc['crit']
    em.emit('n12qi_w1', 'critical point', tex=tex_gauss(*w1))
    em.emit('n12qi_w2', 'critical point', tex=tex_gauss(*w2))
    em.emit('n12qi_m2', m2_mult)
    em.check('n12qi_mults', m1_mult == 1, 'first critical point simple')
    c30 = by_n[30]['crit']
    em.check('n30_crit_shape', len(c30) == 5
             and c30[0][0][0] == c30[1][0][0]
             and c30[0][0][1] == -c30[1][0][1]
             and c30[2][0][0] == c30[3][0][0]
             and c30[2][0][1] == -c30[3][0][1]
             and c30[4][0][1] == 0, '5crit conjugate layout')
    em.emit('n30_w1_re', c30[0][0][0])
    em.emit('n30_w1_im', abs(c30[0][0][1]))
    em.emit('n30_w2_re', c30[2][0][0])
    em.emit('n30_w2_im', abs(c30[2][0][1]))
    em.emit('n30_w2_mult', c30[2][1])
    em.emit('n30_w3', c30[4][0][0])

    rows = []
    for r in recs[:6] + [nc] + recs[6:]:
        is_qi = r is nc
        n_cell = f'${r["n"]}' + (r'_{\mathbb{Q}[i]}$' if is_qi else '$')
        mults = ','.join(str(m) for m in r['mults'])
        k = len(r['mults'])
        fam = (r'\texttt{' + r['family'] + '}' + f' (${k}$ pts; ${mults}$)')
        third = r['c_up'] < ONE_THIRD
        tenth = r['c_up'] < THREE_TENTHS
        bold = third and not is_qi
        cup = f'${tex_frac(r["c_up"])}$'
        dec = f'${dec_ceil(r["c_up"])}$'
        if bold:
            cup = r'$\mathbf{' + tex_frac(r['c_up']) + '}$'
            dec = r'$\mathbf{' + dec_ceil(r['c_up']) + '}$'
            n_cell = r'$\mathbf{' + str(r['n']) + '}$'
        cells = [
            n_cell, fam, f'${tex_frac(r["a"])}$', f'${tex_frac(r["r_lo"])}$',
            cup, dec,
            r'\textbf{yes}' if third else 'no',
            r'\textbf{yes}' if tenth else 'no',
        ]
        rows.append(' & '.join(cells) + r' \\')
    em.emit_table('witnesses', '\n'.join(rows))

    # Earlier companion bound at n = 11, superseded by the Lean witness.
    old11 = next(r for r in m1['adversarial_and_barriers']
                 ['three_crit_interior_upper_bounds'] if r['deg'] == 11)
    old = gap_upper(frac(old11['a']), frac(old11['r_lo']))
    em.check('n11_companion_bound', old == frac(old11['c_upper'])
             and by_n[11]['c_up'] < old, str(old))
    em.emit('c11_old', old)
    em.emit('c11_old_dec', dec_ceil(old), tex=dec_ceil(old))
    return by_n


# ---------------------------------------------------------------------------
# Calculation group 4: barriers
# ---------------------------------------------------------------------------


def two_channel_threshold(n):
    return Fraction((n - 2) * (9 * n * n - 28 * n + 27),
                    6 * n * (n**3 - 4 * n * n + 6 * n - 5))


def xi_pol(n, c):
    return c + Fraction(n - 5, 6)


def xi_orig(n, c):
    return Fraction((2 * n - 3 - n * n * c) * (n - 1) * (n - 3),
                    n * (3 * n - 5))


def three_channel_feasible(n, c, a, xt):
    """Gauss-Lucas half-plane, Polar and Origin all hold at (a, xt)."""
    m = n - 1
    R = 1 - c * a * (1 - a)
    if xt < (R * R + a * a - 1) / (2 * a * R) or xt <= 0:
        return False
    s1 = (1 - a * a) / R
    if ((a + s1 * xt)**n - a**n) / (n * s1 * xt) <= 1:
        return False
    at = a / R
    base = [Fraction(1), -at]
    integrand = pmul([Fraction(0), Fraction(1)], ppow(base, n - 2))
    if n >= 4:
        integrand = padd(integrand, pmul(
            [Fraction(0), Fraction(0), (n - 2) * at * (1 - xt)],
            ppow(base, n - 4)))
    integral = sum(c_k / (k + 1) for k, c_k in enumerate(integrand))
    orig = n * m * R**(m - 2) * a * a * integral
    A = m * a * a + 1
    B = a * (n * R - Fraction(m) / R)
    w_sq = A * A - 2 * A * B * xt + B * B
    rem = n * R**m - orig
    return rem <= 0 or w_sq > rem * rem


def sc2_margin(n, c, a):
    """Cohn SC2 margin on (z + R - a)^n - R^n divided by (z - a)."""
    m = n - 1
    R = 1 - c * a * (1 - a)
    alpha = R - a
    q0 = -(alpha**n - R**n) / a
    qp0 = (q0 - n * alpha**(n - 1)) / a
    em_ = (-1)**m * q0
    emm1 = (-1)**(m - 1) * qp0
    e1 = -a - n * alpha
    return (1 - em_ * em_) - abs(emm1 - e1 * em_)


def barrier_section(em):
    degrees = list(range(3, 101))
    for n in degrees:
        thr = two_channel_threshold(n)
        if not thr < Fraction(3, 2 * n):
            raise AssertionError(f'ceiling fails at n = {n}')
        for c in (thr - Fraction(1, 1000), thr + Fraction(1, 1000)):
            if (xi_orig(n, c) < xi_pol(n, c)) != (thr < c):
                raise AssertionError(f'slope equivalence fails at n = {n}')
    em.check('twoch_ceiling_n3_100', True, 'thr(n) < 3/(2n), 3 <= n <= 100')
    em.emit('twoch_n_checked', len(degrees))
    em.emit('twoch_n3', two_channel_threshold(3))
    # 3 * 6n(n^3-4n^2+6n-5) - 2n(n-2)(9n^2-28n+27) = 2n * g(n - 3).
    n_poly = [Fraction(0), Fraction(1)]
    cubic = [Fraction(-5), Fraction(6), Fraction(-4), Fraction(1)]
    quad = [Fraction(27), Fraction(-28), Fraction(9)]
    lhs = psub(pscale(pmul(n_poly, cubic), 18),
               pscale(pmul(pmul(n_poly, [Fraction(-2), Fraction(1)]), quad),
                      2))
    g_n = pdiv_exact(lhs, pscale(n_poly, 2))
    g_t = pcompose_affine(g_n, 3, 1)
    em.check('twoch_gap_positive', all(v > 0 for v in g_t), str(g_t))
    em.emit('twoch_gap_poly', 'gap polynomial', tex=tex_poly(g_t, 't'),
            note='quotient polynomial in t = n - 3')
    # Asymptotics: n * thr(n) -> 3/2 and n^2 (3/(2n) - thr(n)) -> 5/3.
    big = 10**6
    sec = big * big * (Fraction(3, 2 * big) - two_channel_threshold(big))
    em.check('twoch_second_order', abs(sec - Fraction(5, 3)) < Fraction(
        1, 10**4), str(float(sec)))

    table_n = (4, 5, 6, 8, 9, 10, 20, 50, 100)
    rows = []
    for n in table_n:
        thr = two_channel_threshold(n)
        test_c = thr + Fraction(1, 100 * n * n)
        xi_mid = (max(Fraction(0), xi_orig(n, test_c)) + xi_pol(n, test_c)) / 2
        eps = Fraction(1, 20000 * n * n)
        a_n, xt_n = 1 - eps, 1 - xi_mid * eps
        em.check(f'twoch_feasible_n{n}',
                 three_channel_feasible(n, test_c, a_n, xt_n),
                 f'c = thr + 1/(100 n^2) at n = {n}')
        a_sc = 1 - Fraction(1, 2000 * n * n)
        lo = sc2_margin(n, THREE_TENTHS, a_sc)
        hi = sc2_margin(n, Fraction(9, 25), a_sc)
        em.check(f'sc2_flip_n{n}', lo < 0 < hi, f'n = {n}')
        rows.append(' & '.join([
            f'${n}$', f'${tex_frac(thr)}$', f'${dec_ceil(thr)}$',
            f'${dec_ceil(Fraction(3, 2 * n))}$', '$<0$', '$>0$']) + r' \\')
    em.emit_table('barriers', '\n'.join(rows))
    em.emit('sc2_lo', THREE_TENTHS)
    em.emit('sc2_hi', Fraction(9, 25))

    # SC2 slope: margin / (n eps) -> 3c - 1 for c < 1/2.
    for n in (4, 9, 30):
        for c in (Fraction(1, 5), THREE_TENTHS, Fraction(9, 25)):
            eps = Fraction(1, 10**7)
            slope = sc2_margin(n, c, 1 - eps) / (n * eps)
            em.check(f'sc2_slope_n{n}_{c.numerator}_{c.denominator}',
                     abs(slope - (3 * c - 1)) < Fraction(1, 1000),
                     str(float(slope)))

    # Interior collapse at a = 1/2, c = 1/10, n = 100: with mu_1 = 1 and
    # |J| = 1 (so xt = 1), B < a gives |W_R| = A - B > (n-1)a^2 + 1 - a,
    # which beats the origin left side n R^(n-1), and the polar integral at
    # xt = 1 is ((a + s1)^n - a^n)/(n s1) > 1.
    a_i, c_i, n_i = Fraction(1, 2), Fraction(1, 10), 100
    R_i = 1 - c_i * a_i * (1 - a_i)
    A_i = (n_i - 1) * a_i * a_i + 1
    B_i = a_i * (n_i * R_i - (n_i - 1) / R_i)
    s1_i = (1 - a_i * a_i) / R_i
    floor_i = (n_i - 1) * a_i * a_i + 1 - a_i
    pol_i = ((a_i + s1_i)**n_i - a_i**n_i) / (n_i * s1_i)
    em.check('origin_collapse_B_lt_a', B_i < a_i, f'B = {B_i}')
    em.check('origin_collapse', n_i * R_i**(n_i - 1) < floor_i < A_i - B_i,
             f'R = {R_i}')
    # The largest power of ten below the polar integral (it is 10^8).
    pol_floor = 10**(len(str(pol_i.numerator // pol_i.denominator)) - 1)
    em.check('polar_collapse', 1 < pol_floor < pol_i, f'{float(pol_i):.4g}')
    em.emit('collapse_R', R_i)
    em.emit('collapse_c', c_i)
    em.emit('collapse_rhs', floor_i)
    em.emit('collapse_polar_lb', pol_floor)

    # Gauss-Lucas: 2 a xt_GL = R - s1 and P_R(t, xt_GL) identity.
    for a, c in ((Fraction(9, 10), Fraction(31, 100)),
                 (Fraction(3, 5), Fraction(1, 10)),
                 (Fraction(4, 5), Fraction(1, 20)),
                 (Fraction(23, 25), Fraction(1, 50))):
        R = 1 - c * a * (1 - a)
        s1 = (1 - a * a) / R
        xgl = (R * R + a * a - 1) / (2 * a * R)
        em.check(f'gl_identity_{a.numerator}', 2 * a * xgl == R - s1,
                 '2 a xt_GL = R - s1')
        lhs_t = [a * a, 2 * a * s1 * xgl, s1 * s1]
        rhs_t = psub([a * a, 1 - a * a], pscale(
            [Fraction(0), Fraction(1), Fraction(-1)], s1 * s1))
        em.check(f'gl_polar_{a.numerator}', ptrim(lhs_t) == rhs_t,
                 'P_R(t, xt_GL) = 1 - (1-a^2)(1-t) - s1^2 t(1-t)')

    # Borcea: identity and the explicit unit-circle family.
    for n in range(2, 51):
        nn = Fraction(n)
        lhs_p = psub(ppow(psub([Fraction(1)], pscale(
            pmul(A_VAR, ONE_MINUS_A), 1 / nn)), 2),
                     psub([Fraction(1)], pscale(ONE_MINUS_A2, 1 / nn)))
        rhs_p = pscale(pmul(ppow(ONE_MINUS_A, 2), [nn, Fraction(0),
                                                   Fraction(1)]), 1 / nn**2)
        if lhs_p != rhs_p:
            raise AssertionError(f'Borcea identity fails at n = {n}')
    em.check('borcea_identity', True, '2 <= n <= 50')
    for n in (3, 4, 5, 8, 10, 20, 50):
        a_b = 1 - Fraction(1, 1000 * n)
        if n % 2:
            lin_sum, disc, extra = -a_b, a_b * a_b - 4, Fraction(0)
        else:
            lin_sum, disc, extra = 1 - a_b, (1 - a_b)**2 - 4, Fraction(-1)
        em.check(f'borcea_cap_n{n}', disc < 0 and a_b + extra + lin_sum == 0,
                 'unit-circle pair and zero centroid')
        var = 1 - (1 - a_b * a_b) / n
        s_lo = isqrt_floor(var, 12)
        cap = gap_upper(a_b, s_lo)
        em.check(f'borcea_cap_value_n{n}',
                 cap < Fraction(1, n) + Fraction(1, 1000 * n * n), str(cap))


# ---------------------------------------------------------------------------
# Calculation group 5: centre windows
# ---------------------------------------------------------------------------


def j_scalar(n, a, R):
    """J_{n-1}(a; R) = ((a + s1)^n - a^n) / (n s1), s1 = (1 - a^2)/R."""
    s1 = (1 - a * a) / R
    return ((a + s1)**n - a**n) / (n * s1)


def window_section(em, m1):
    half = Fraction(1, 2)
    R_half = radius_poly(half)
    lows = {}
    for n in (3, 4):
        aR = pmul(A_VAR, R_half)
        num = psub(ppow(padd(aR, ONE_MINUS_A2), n), ppow(aR, n))
        den = pscale(pmul(ppow(R_half, n - 1), ONE_MINUS_A2), n)
        lows[n] = bern_min(psub(den, num), Fraction(0), Fraction(1, n))
        em.check(f'window_n{n}', lows[n] > 0, str(lows[n]))
    em.emit('win3_min', lows[3])
    em.emit('win4_min', lows[4])
    lhs5 = (1 + Fraction(3, 9))**5
    rhs5 = 5 - Fraction(1, 5)
    em.check('window_n5', lhs5 < rhs5, f'{lhs5} < {rhs5}')
    em.emit('win5_base', 1 + Fraction(3, 9))
    em.emit('win5_lhs', lhs5)
    em.emit('win5_rhs', rhs5)
    x = Fraction(5, 3)
    series = sum(x**j / math.factorial(j) for j in range(4))
    series += x**4 / 24 / (1 - x / 5)
    rhs6 = 6 - Fraction(1, 6)
    em.check('window_n6', series < rhs6, f'{series} < {rhs6}')
    em.emit('win_series', series)
    em.emit('win_series_rhs', rhs6)
    for n in range(6, 2001):
        if not Fraction(3, 2 * n - 1) < Fraction(5, 3 * n):
            raise AssertionError(f'3/(2n-1) < 5/(3n) fails at n = {n}')
    em.check('window_ratio_bound', True, '6 <= n <= 2000')

    rows, last = [], None
    for k in range(1, 6):
        n = 2 * 3**k
        k_n, p = 0, 1
        while 2 * p * 3 <= n:
            p *= 3
            k_n += 1
        em.check(f'log_window_k_n{n}', k_n == k, f'k_n = {k_n}')
        a_end = Fraction(k, 2 * n)
        R_end = 1 - half * a_end * (1 - a_end)
        J = j_scalar(n, a_end, R_end)
        em.check(f'log_window_J_n{n}', J < Fraction(18, 35), dec_ceil(J))
        rows.append(' & '.join([f'${n}$', f'${k}$', f'${tex_frac(a_end)}$',
                                f'${dec_ceil(J)}$']) + r' \\')
        last = (n, k, a_end, J)
    em.emit_table('log_windows', '\n'.join(rows))
    em.emit('win_J_bound', Fraction(18, 35))
    em.emit('win_last_end', last[2])
    em.emit('win_last_k', last[1])
    em.emit('win_last_J', dec_ceil(last[3]))
    for k in range(1, 40):
        if not k <= 3**(k - 1):
            raise AssertionError('k <= 3^(k-1) fails')
    em.check('log_window_k_le_pow', True, '1 <= k < 40')

    # r_n(a) <= 1 - 1/(3n) < 1 - 1/(4n) on [0, 1/(2n)]: at R1 = 1 - 1/(3n)
    # we have a + s1 < 1 + 1/n and n s1 > 3, so J_{n-1}(a; R1) < 1.
    q3 = 3 * (1 - Fraction(1, 36)) / (1 - Fraction(1, 9))
    q4 = 4 - Fraction(1, 16)
    em.emit('quarter_n3', q3)
    em.emit('quarter_n4', q4)
    em.check('quarter_bounds', q3 > 3 and q4 > 3, 'both exceed 3')
    for n in range(3, 101):
        r1 = 1 - Fraction(1, 3 * n)
        a = Fraction(1, 2 * n)
        s1 = (1 - a * a) / r1
        ok = (a + s1 < 1 + Fraction(1, n)
              and (a + s1)**n < n * s1
              and ((a + s1)**n - a**n) / (n * s1) < 1)
        if not ok:
            raise AssertionError(f'quarter window fails at n = {n}')
    em.check('quarter_r1_rows', True, 'J_{n-1}(1/(2n); 1 - 1/(3n)) < 1, '
             '3 <= n <= 100')
    em.check('quarter_endpoint', all(
        (3 * n)**(n - 1) < n * (3 * n - 1)**(n - 1) for n in range(3, 101)),
        '(3n)^(n-1) < n (3n-1)^(n-1), so n^(-1/(n-1)) < 1 - 1/(3n), '
        '3 <= n <= 100')
    for row in m1['all_degree_center_window']:
        n = row['deg']
        r0 = 1 - Fraction(1, 4 * n)
        a = Fraction(1, 2 * n)
        em.check(f'quarter_row_n{n}', frac(row['r0']) == r0
                 and frac(row['upper_num']) == (a + 1 / r0)**n
                 and frac(row['lower_denom']) == n * (1 - a * a) / r0
                 and (a + 1 / r0)**n < n * (1 - a * a) / r0,
                 f'n = {n}')


# ---------------------------------------------------------------------------
# Companion Python certificates (tallied from the replayed receipt)
# ---------------------------------------------------------------------------


def qpoly_from_roots(roots):
    """Exact monic product prod_k (z - r_k) in Q[i][z]."""
    p = [(Fraction(1), Fraction(0))]
    for r in roots:
        neg = (-r[0], -r[1])
        nxt = [(Fraction(0), Fraction(0))] * (len(p) + 1)
        for i, c in enumerate(p):
            nxt[i] = qadd(nxt[i], qmul(c, neg))
            nxt[i + 1] = qadd(nxt[i + 1], c)
        p = nxt
    return p


def m1_build_polar_margin(deg, c_val, x_poly):
    """Exact univariate Polar margin polynomial matching m1_verify.py."""
    m_cnt = deg - 1
    r_poly = radius_poly(c_val)
    a_r = pmul(A_VAR, r_poly)
    q0 = pmul(a_r, a_r)
    q1 = pscale(pmul(pmul(a_r, ONE_MINUS_A2), x_poly), 2)
    q2 = pmul(ONE_MINUS_A2, ONE_MINUS_A2)

    def int_quad_pow(k_pow):
        acc = [[Fraction(1)]]
        for _ in range(k_pow):
            nxt = [[Fraction(0)] for _ in range(len(acc) + 2)]
            for idx, pc in enumerate(acc):
                nxt[idx] = padd(nxt[idx], pmul(pc, q0))
                nxt[idx + 1] = padd(nxt[idx + 1], pmul(pc, q1))
                nxt[idx + 2] = padd(nxt[idx + 2], pmul(pc, q2))
            acc = nxt
        tot = [Fraction(0)]
        for dt, pc in enumerate(acc):
            tot = padd(tot, pscale(pc, Fraction(1, dt + 1)))
        return tot

    if m_cnt % 2 == 0:
        k_half = m_cnt // 2
        return psub(ppow(r_poly, 2 * k_half), int_quad_pow(k_half))
    k_half = m_cnt // 2
    return psub(ppow(r_poly, 4 * k_half + 2),
                pmul(int_quad_pow(k_half), int_quad_pow(k_half + 1)))


def m1_build_origin_margin(deg, c_val, x_poly, m_cap):
    """Exact univariate Origin margin, D(a), and cap polynomial matching m1_verify.py."""
    m_cnt = deg - 1
    a2 = ppow(A_VAR, 2)
    a3 = ppow(A_VAR, 3)
    one = [Fraction(1)]
    r_poly = radius_poly(c_val)
    r2_poly = pmul(r_poly, r_poly)
    one_minus_x = psub(one, x_poly)
    big_a = [Fraction(1), Fraction(0), Fraction(m_cnt)]
    rb_poly = pmul(A_VAR, psub(pscale(r2_poly, deg), [Fraction(m_cnt)]))
    d_poly = psub(pmul(r_poly, big_a), rb_poly)
    kr_rd = padd(ppow(d_poly, 2),
                 pmul(pmul(r_poly, big_a), pmul(rb_poly, one_minus_x)))
    q0 = r2_poly
    q1 = pscale(pmul(pmul(A_VAR, r_poly), x_poly), -2)
    q2 = a2

    def conv_q(k_pow):
        acc = [one]
        for _ in range(k_pow):
            nxt = [[Fraction(0)] for _ in range(len(acc) + 2)]
            for idx, pc in enumerate(acc):
                nxt[idx] = padd(nxt[idx], pmul(pc, q0))
                nxt[idx + 1] = padd(nxt[idx + 1], pmul(pc, q1))
                nxt[idx + 2] = padd(nxt[idx + 2], pmul(pc, q2))
            acc = nxt
        return acc

    if (deg - 2) % 2 == 0:
        k_half = (deg - 2) // 2
        acc = conv_q(k_half)
        int_rm1 = [Fraction(0)]
        for dt, pc in enumerate(acc):
            int_rm1 = padd(int_rm1, pscale(pc, Fraction(1, dt + 2)))
        cap_poly = one
    else:
        k_half = (deg - 3) // 2
        qk1 = conv_q(k_half - 1)
        r3_poly = pmul(r2_poly, r_poly)
        b0 = r3_poly
        b1 = padd(pscale(pmul(r2_poly, A_VAR), -3),
                  pscale(pmul(pmul(r2_poly, A_VAR), one_minus_x),
                         Fraction(3) + 2 * m_cap))
        b2 = padd(pscale(pmul(r_poly, a2), 3),
                  pscale(pmul(pmul(r_poly, a2), one_minus_x), -3))
        b3 = pscale(a3, -1)
        poly_part = [[Fraction(0)] for _ in range(len(qk1) + 3)]
        for idx, pc in enumerate(qk1):
            for j, bj in enumerate((b0, b1, b2, b3)):
                poly_part[idx + j] = padd(poly_part[idx + j], pmul(pc, bj))
        int_rm1 = [Fraction(0)]
        for dt, pc in enumerate(poly_part):
            int_rm1 = padd(int_rm1, pscale(pc, Fraction(1, dt + 2)))
        cap_poly = psub(pscale(r_poly, m_cap * m_cap),
                        pscale(pmul(A_VAR, one_minus_x), 2))

    term2_rd = pscale(pmul(pmul(a2, d_poly), int_rm1), deg * m_cnt)
    lhs_rd = pscale(pmul(ppow(r_poly, deg), d_poly), deg)
    return psub(lhs_rd, padd(kr_rd, term2_rd)), d_poly, cap_poly


def companion_section(em, m1, aux, m1_certs):
    degs = m1['certified_degrees_4_to_20']
    pieces = sum(r['pieces'] for r in degs)
    boxes = sum(r['bernstein_boxes'] for r in degs)
    deg5_pieces = sum(r['pieces'] for r in degs[1:])
    deg5_boxes = sum(r['bernstein_boxes'] for r in degs[1:])
    em.check('m1_degrees', [r['deg'] for r in degs] == list(range(4, 21)),
             'degrees 4..20')
    em.check('m1_inv_n', all(frac(r['c_certified']) == Fraction(1, r['deg'])
                             for r in degs[1:]), 'c_n >= 1/n for 5..20')
    em.emit('m1_degrees', len(degs))
    em.emit('m1_pieces', pieces)
    em.emit('m1_boxes', boxes)
    em.emit('m1_deg5_pieces', deg5_pieces)
    em.emit('m1_deg5_boxes', deg5_boxes)
    em.emit('m1_c4', frac(degs[0]['c_certified']))
    em.emit('m1_c4_boxes', degs[0]['bernstein_boxes'])

    # Replay exact cut-margin polynomial construction across all 140 cuts of
    # degrees 4 <= n <= 20 from the archived m1_certs partition table.
    cert_degs = m1_certs['degrees']
    em.check('m1_cert_rows_match',
             [(r['deg'], frac(r['c']), len(r['pieces'])) for r in cert_degs]
             == [(r['deg'], frac(r['c_certified']), r['pieces']) for r in degs],
             '140 cuts across 4 <= n <= 20')
    max_pol_deg = 0
    max_pol_bdry_deg = 0
    max_orig_deg = 0
    for row in cert_degs:
        n_d = row['deg']
        c_d = frac(row['c'])
        cur = Fraction(0)
        for cut in row['pieces']:
            lo_c, hi_c = frac(cut['lo']), frac(cut['hi'])
            x_poly = [frac(cut['x0']), frac(cut['x1'])]
            m_cap = frac(cut['m_cap'])
            mode = cut['mode']
            if lo_c != cur or not (lo_c < hi_c <= 1):
                raise AssertionError(f'broken partition at deg {n_d}')
            cur = hi_c
            pm = ptrim(m1_build_polar_margin(n_d, c_d, x_poly))
            max_pol_deg = max(max_pol_deg, len(pm) - 1)
            if mode != 'polar_x1':
                at_bdry = (hi_c == 1)
                pm_chk = ptrim(pdiv_one_minus(pm, 2)) if at_bdry else pm
                if at_bdry and n_d == degs[-1]['deg']:
                    max_pol_bdry_deg = max(max_pol_bdry_deg, len(pm_chk) - 1)
                om_raw, _, _ = m1_build_origin_margin(n_d, c_d, x_poly, m_cap)
                om = ptrim(om_raw)
                max_orig_deg = max(max_orig_deg, len(om) - 1)
                _ = ptrim(pdiv_one_minus(om, 1)) if at_bdry else om
        if cur != 1:
            raise AssertionError(f'incomplete partition at deg {n_d}')
    em.emit('m1_max_pol_deg', max_pol_deg)
    em.emit('m1_max_pol_strip_deg', max_pol_bdry_deg)
    em.emit('m1_max_orig_deg', max_orig_deg)
    p2 = m1['adversarial_and_barriers']

    three_by_n = {w['deg']: w for w in aux['three_crit_witnesses']}
    for row in p2['three_crit_interior_upper_bounds']:
        n = row['deg']
        w = three_by_n[n]
        a = frac(w['a'])
        r_lo = frac(w['r_lo'])
        crit = [
            ((frac(w['w1_re']), frac(w['w1_im'])), 1),
            ((frac(w['w1_re']), -frac(w['w1_im'])), 1),
            ((frac(w['w0_re']), Fraction(0)), n - 3),
        ]
        p = antiderivative(a, crit)
        ok, steps = schur_cohn_open_disk(p)
        min_d2 = min((x - a)**2 + y**2 for (x, y), _ in crit)
        shifted = qpoly_shift_scale(qpoly_deriv(p), (a, Fraction(0)), r_lo)
        up = gap_upper(a, r_lo)
        em.check(
            f'aux_n{n}',
            a == frac(row['a']) and r_lo == frac(row['r_lo'])
            and ok and steps == n and r_lo * r_lo <= min_d2
            and no_roots_in_open_disk(shifted)
            and up == frac(row['c_upper']),
            f'{up} (Schur-Cohn + antiderivative)',
        )
        if n in (7, 9, 10):
            em.emit(f'aux_c{n}', up)
    em.emit('aux_count', sum(1 for r in p2['three_crit_interior_upper_bounds']
                             if r['deg'] in (7, 9, 10)))

    pyth_by_n = {w['deg']: w for w in aux['pythagorean_circle_witnesses']}
    for row in p2['pythagorean_circle_upper_bounds']:
        n = row['deg']
        w = pyth_by_n[n]
        a = frac(w['a'])
        r_lo = frac(w['r_lo'])
        roots = [(a, Fraction(0))]
        for ts in w['t_params']:
            t = frac(ts)
            den = 1 + t * t
            u = ((1 - t * t) / den, (2 * t) / den)
            em.check(f'pyth_n{n}_unit_{t}', u[0]**2 + u[1]**2 == 1, '|u|=1')
            roots.extend([u, (u[0], -u[1])])
        if (n - 1) % 2 == 1:
            roots.append((Fraction(-1), Fraction(0)))
        p = qpoly_from_roots(roots)
        em.check(f'pyth_n{n}_deg_root',
                 len(p) == n + 1 and qpoly_eval(p, (a, Fraction(0))) == (0, 0)
                 and not any(im for _, im in p), 'exact degree, root a, real')
        shifted = qpoly_shift_scale(qpoly_deriv(p), (a, Fraction(0)), r_lo)
        up = gap_upper(a, r_lo)
        em.check(
            f'pyth_n{n}',
            0 < a < 1 and a == frac(row['a']) and r_lo == frac(row['r_lo'])
            and no_roots_in_open_disk(shifted)
            and up == frac(row['c_upper']),
            f'{up} (Pythagorean unit-circle + Schur-Cohn)',
        )
        em.emit(f'pyth_c{n}', up)

    j5 = j_scalar(6, Fraction(9, 10), Fraction(1))
    em.check('j5_breakdown', j5 == frac(p2['scalar_polar_n6_breakdown_j5'])
             and j5 > 1, str(j5))
    em.emit('j5_value', j5)
    lune = p2['first_moment_lune_n9_barrier']
    n9, m8 = 9, 8
    a9 = frac(lune['a'])
    k_copies = 5
    sum_re_w = k_copies * (a9 - 1) + (m8 - k_copies) * Fraction(-1)
    sigma9 = (Fraction(n9, m8) * sum_re_w - a9) / Fraction(m8)
    base = 1 + a9 * a9 - 2 * a9 * sigma9
    lhs_origin = Fraction(n9) * ((1 - a9)**k_copies)
    rhs_origin = abs(1 + m8 * a9 * sigma9)
    em.check('lune_checks',
             abs(sigma9) <= 1 and base**m8 > n9 * n9 and lhs_origin < rhs_origin
             and sigma9 == frac(lune['sigma'])
             and lhs_origin == frac(lune['lhs_origin_prod'])
             and rhs_origin == frac(lune['rhs_origin_cap']),
             'lune relaxation fails at n = 9')
    em.emit('lune_sigma', sigma9)
    em.emit('lune_a', a9)
    em.emit('lune_lhs', lhs_origin)
    em.emit('lune_rhs', rhs_origin)


# ---------------------------------------------------------------------------
# Lean receipt and claim counts
# ---------------------------------------------------------------------------


def lean_section(em):
    receipt = load_json('lean_receipt.json')
    inventory = load_json('lean_inventory.json')
    comparator = load_json('comparator.json')
    ax_bytes = (DATA / 'axioms.out').read_bytes()
    em.check('lean_receipt_pass', receipt['status'] == 'PASS'
             and receipt['allow_native_decide'] is False, 'receipt PASS')
    em.check('axioms_sha', hashlib.sha256(ax_bytes).hexdigest()
             == receipt['axioms_stdout_sha256'], 'axioms.out digest')
    text = ax_bytes.decode('utf-8')
    deps = re.findall(r"^'(SendovGap\.[^']+)' (depends on axioms: \[[^\]]*\]"
                      r"|does not depend on any axioms)", text, re.M)
    axiom_free = [d for d in deps if d[1].startswith('does not')]
    std = {'propext', 'Classical.choice', 'Quot.sound'}
    for name, dep in deps:
        if dep.startswith('depends'):
            used = {s_.strip() for s_ in dep.split('[', 1)[1].rstrip(']')
                    .split(',')}
            if not used <= std:
                raise AssertionError(f'nonstandard axiom in {name}')
    files = inventory['files']
    lines = sum(f['lines'] for f in files)
    decls = sum(f['public_decls'] for f in files)
    em.check('lean_decl_count', decls == len(deps)
             == receipt['declarations_verified'], f'{decls}')
    em.check('lean_file_count', len(files) == receipt['source_files'],
             str(len(files)))
    em.emit('lean_files', len(files))
    em.emit('lean_verify_files',
            sum(1 for f in files if f['path'] != 'SendovGap/Sanity.lean'))
    em.emit('lean_lines', lines)
    em.emit('lean_decls', decls)
    em.emit_ratio('lean_decls_ratio', decls, decls, sep='/')
    em.emit('lean_axfree', len(axiom_free))
    em.emit('lean_std', len(deps) - len(axiom_free))
    names = comparator['theorem_names']
    em.emit('cmp_theorems', len(names))
    em.emit('cmp_axioms', len(comparator['permitted_axioms']))
    rows = []
    for f in files:
        short = f['path'].split('/')[-1]
        cell = r'\texttt{' + short + '}'
        dcell = f'${f["public_decls"]}$' if f['public_decls'] else '---'
        rows.append(f'{cell} & ${f["lines"]}$ & {dcell} \\\\')
    em.emit_table('lean_files', '\n'.join(rows))

    trust = json.loads(
        (HERE / 'trust-boundary.json').read_text(encoding='utf-8')
    )
    claims = trust.get('claims') or []
    main = [c for c in claims if c.get('in_main')]
    main_lean = [c for c in main if c.get('tier') == 'lean_kernel']
    compared = set(names)
    main_cmp = [c for c in main_lean if c.get('lean_decl') in compared]
    support = [c for c in claims if not c.get('in_main')]
    sup_lean = [c for c in support if c.get('tier') == 'lean_kernel']
    sup_written = [c for c in support if c.get('tier') == 'written']
    sup_cert = [c for c in support if c.get('tier') == 'cert_only']
    em.check('claim_nonempty', len(main) > 0, f'{len(main)} main claims')
    em.check('claim_main_all_lean', len(main_lean) == len(main),
             'every main claim is lean_kernel')
    em.emit_ratio('claim_main_lean', len(main_lean), len(main))
    em.emit('claim_main', len(main))
    em.emit('claim_main_cmp', len(main_cmp))
    em.emit('claim_main_uncmp', len(main) - len(main_cmp))
    em.emit_ratio('claim_main_cmp_ratio', len(main_cmp), len(main))
    abs_claims = [c for c in claims if c.get('in_abstract')]
    # A cited abstract claim (written, with outside evidence) is Miller's;
    # every other abstract claim is proved here and compared.
    abs_cited = [c for c in abs_claims if c.get('tier') == 'written'
                 and c.get('evidence_summary')]
    abs_proved = [c for c in abs_claims if c not in abs_cited]
    abs_cmp = [c for c in abs_proved if c.get('lean_decl') in compared]
    em.check('claim_abs_all_cmp', len(abs_cmp) == len(abs_proved),
             f'{len(abs_cmp)}/{len(abs_proved)} proved abstract claims '
             'compared')
    em.check('claim_abs_cited', [c['id'] for c in abs_cited] == ['C30'],
             f'cited abstract claims {[c["id"] for c in abs_cited]}')
    em.emit_ratio('claim_abs_cmp', len(abs_cmp), len(abs_proved))
    em.emit('claim_support', len(support))
    em.emit_ratio('claim_support_lean', len(sup_lean), len(support))
    # In full: Lean with no external hypothesis (C28 takes Borcea's
    # 2-variance bound as a parameter).
    sup_full = [c for c in sup_lean
                if not c.get('external_hypothesis')]
    full = [c for c in claims if c.get('tier') == 'lean_kernel'
            and not c.get('external_hypothesis')]
    em.emit_ratio('claim_support_full', len(sup_full), len(support))
    em.emit('claim_full', len(full))
    em.emit('claim_support_written', len(sup_written))
    em.emit('claim_support_cert', len(sup_cert))
    em.emit('claim_total', len(claims))


# ---------------------------------------------------------------------------
# Proposition 3.2 certificate copy (certificate/)
# ---------------------------------------------------------------------------


def certificate_section(em):
    """Verify certificate/m1_receipt.json matches data/m1_receipt.json byte-for-byte.

    Proposition 3.2 (C24) is proved in pure-kernel Lean 4; the packaged
    certificate/ directory provides an independent exact-rational Python
    cross-check and reproduces the unnumbered Section 3.2 auxiliary bounds.
    """
    em.check('certificate_receipt_copy',
             (HERE / 'certificate' / 'm1_receipt.json').read_bytes()
             == (DATA / 'm1_receipt.json').read_bytes(),
             'certificate/m1_receipt.json equals data/m1_receipt.json')


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------


def main():
    em = Emitter(out_path=HERE / 'numbers.json')
    certs = load_json('certificates.json')
    m1 = load_json('m1_receipt.json')
    aux = load_json('m1_aux_witnesses.json')
    m1_certs = load_json('m1_certs_4_20.json')
    qrec = load_json('quartic_verifier_receipt.json')
    snippet = concept_in_action()
    em.check('snippet_runs', snippet['rem'] * snippet['rem'] < snippet['w2'],
             'Concept-in-Action box executes')
    cubic_section(em)
    quartic_scalar_section(em)
    by_n = witness_section(em, certs, m1)
    quartic_section(em, certs, by_n[4]['c_up'])
    barrier_section(em)
    window_section(em, m1)
    companion_section(em, m1, aux, m1_certs)
    lean_section(em)
    certificate_section(em)

    # Cross-check against the archived quartic verifier receipt, including
    # upward rounding on every *_dec6 upper-bound field.
    eps_dec6 = Fraction(1, 10**6)
    t1 = qrec['theorem_1_cubic']
    for i, w in enumerate(t1['sharpness_witnesses']):
        ex = frac(w['c3_upper'])
        dec = frac(w['c3_upper_dec6'])
        em.check(f'quartic_receipt_cubic_dec6_{i}',
                 ex <= dec < ex + eps_dec6,
                 f'{w["c3_upper"]} <= {w["c3_upper_dec6"]}')
    t2 = qrec['theorem_2_quartic']
    em.check('quartic_receipt_checks', str(t2['total_bernstein_checks'])
             == em.values['q4_checks']['raw'],
             'quartic check total matches the archived receipt')
    em.check('quartic_receipt_c4_dec6',
             frac(t2['c4_certified_dec6']) == frac(t2['c4_certified']),
             t2['c4_certified_dec6'])
    t3 = qrec['theorem_3_qi_upper_bounds']
    min_ex = frac(t3['min_c_upper_exact'])
    min_dec = frac(t3['min_c_upper_dec6'])
    em.check('quartic_receipt_min_dec6',
             min_ex <= min_dec < min_ex + eps_dec6,
             f'{t3["min_c_upper_exact"]} <= {t3["min_c_upper_dec6"]}')
    nc_q = t3['nonconjugate_qi_witness']
    nc_ex = frac(nc_q['c_upper'])
    nc_dec = frac(nc_q['c_upper_dec6'])
    em.check('quartic_receipt_nc_n12_dec6',
             nc_ex <= nc_dec < nc_ex + eps_dec6,
             f'{nc_q["c_upper"]} <= {nc_q["c_upper_dec6"]}')
    for w in t3['witnesses']:
        ex = frac(w['c_upper'])
        dec = frac(w['c_upper_dec6'])
        em.check(f'quartic_receipt_n{w["n"]}',
                 ex == by_n[w['n']]['c_up'], w['c_upper'])
        em.check(f'quartic_receipt_n{w["n"]}_dec6',
                 ex <= dec < ex + eps_dec6,
                 f'{w["c_upper"]} <= {w["c_upper_dec6"]}')
    t4 = qrec['theorem_4_all_n_multi_channel']
    for row in t4['logarithmic_center_windows']:
        rn = row['n']
        ra = frac(row['window_right_endpoint'])
        rR = 1 - Fraction(1, 2) * ra * (1 - ra)
        rJ = j_scalar(rn, ra, rR)
        rdec = frac(row['J_at_endpoint_dec6'])
        em.check(f'quartic_receipt_logwin_n{rn}_dec6',
                 rJ <= rdec < rJ + eps_dec6, row['J_at_endpoint_dec6'])
    em.save()


if __name__ == '__main__':
    main()
