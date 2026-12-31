"""Exact zero-float Q[i] polynomial and Schur-Cohn disk-root arithmetic."""

# Standard Library
from fractions import Fraction
import math

GaussRat = tuple[Fraction, Fraction]
PolyQi = tuple[GaussRat, ...]

QI_ZERO: GaussRat = (Fraction(0), Fraction(0))
QI_ONE: GaussRat = (Fraction(1), Fraction(0))
QI_I: GaussRat = (Fraction(0), Fraction(1))


def qi(re_val=0, im_val=0) -> GaussRat:
    """Construct an exact Gaussian rational (Fraction, Fraction)."""
    if isinstance(re_val, tuple):
        return (Fraction(re_val[0]), Fraction(re_val[1]))
    return (Fraction(re_val), Fraction(im_val))


def qi_is_zero(z: GaussRat) -> bool:
    """Return True iff z == 0 in Q[i]."""
    return z[0] == 0 and z[1] == 0


def qi_add(z: GaussRat, w: GaussRat) -> GaussRat:
    """Exact addition in Q[i]."""
    return (z[0] + w[0], z[1] + w[1])


def qi_sub(z: GaussRat, w: GaussRat) -> GaussRat:
    """Exact subtraction in Q[i]."""
    return (z[0] - w[0], z[1] - w[1])


def qi_neg(z: GaussRat) -> GaussRat:
    """Exact negation in Q[i]."""
    return (-z[0], -z[1])


def qi_conj(z: GaussRat) -> GaussRat:
    """Exact complex conjugation in Q[i]."""
    return (z[0], -z[1])


def qi_mul(z: GaussRat, w: GaussRat) -> GaussRat:
    """Exact multiplication in Q[i]."""
    return (
        z[0] * w[0] - z[1] * w[1],
        z[0] * w[1] + z[1] * w[0],
    )


def qi_norm_sq(z: GaussRat) -> Fraction:
    """Exact squared modulus |z|^2 = re^2 + im^2 in Q."""
    return z[0] * z[0] + z[1] * z[1]


def qi_inv(z: GaussRat) -> GaussRat:
    """Exact multiplicative inverse in Q[i]."""
    nsq = qi_norm_sq(z)
    if nsq == 0:
        raise ZeroDivisionError('qi_inv of zero')
    return (z[0] / nsq, -z[1] / nsq)


def qi_div(z: GaussRat, w: GaussRat) -> GaussRat:
    """Exact division z / w in Q[i]."""
    return qi_mul(z, qi_inv(w))


def qi_pow(z: GaussRat, exp: int) -> GaussRat:
    """Exact non-negative integer power in Q[i]."""
    if exp < 0:
        return qi_pow(qi_inv(z), -exp)
    out = QI_ONE
    base = z
    rem = exp
    while rem > 0:
        if rem & 1:
            out = qi_mul(out, base)
        base = qi_mul(base, base)
        rem >>= 1
    return out


def pythagorean_unit_point(t_param: Fraction) -> GaussRat:
    """Exact point (1 - t^2 + 2 i t) / (1 + t^2) on |z| = 1 for t in Q."""
    t_sq = t_param * t_param
    denom = Fraction(1) + t_sq
    return ((Fraction(1) - t_sq) / denom, (Fraction(2) * t_param) / denom)


def frac_str(val: Fraction) -> str:
    """Canonical string representation of an exact Fraction."""
    if val.denominator == 1:
        return str(val.numerator)
    return f'{val.numerator}/{val.denominator}'


def qi_to_dict(z: GaussRat) -> dict[str, str]:
    """Serialize a Gaussian rational as exact rational strings."""
    return {'im': frac_str(z[1]), 're': frac_str(z[0])}


def poly_trim(coeffs: list[GaussRat] | PolyQi) -> PolyQi:
    """Strip trailing zero coefficients from a low-to-high polynomial."""
    items = list(coeffs)
    while items and qi_is_zero(items[-1]):
        items.pop()
    return tuple(items)


def poly_deg(poly: PolyQi) -> int:
    """Return polynomial degree (-1 for the zero polynomial)."""
    trimmed = poly_trim(poly)
    return len(trimmed) - 1


def poly_eval(poly: PolyQi, z: GaussRat) -> GaussRat:
    """Horner evaluation of poly at z in Q[i]."""
    acc = QI_ZERO
    for coeff in reversed(poly):
        acc = qi_add(qi_mul(acc, z), coeff)
    return acc


def poly_add(p_a: PolyQi, p_b: PolyQi) -> PolyQi:
    """Exact addition in Q[i][z]."""
    n_max = max(len(p_a), len(p_b))
    out = []
    for idx in range(n_max):
        c_a = p_a[idx] if idx < len(p_a) else QI_ZERO
        c_b = p_b[idx] if idx < len(p_b) else QI_ZERO
        out.append(qi_add(c_a, c_b))
    return poly_trim(out)


def poly_sub(p_a: PolyQi, p_b: PolyQi) -> PolyQi:
    """Exact subtraction in Q[i][z]."""
    n_max = max(len(p_a), len(p_b))
    out = []
    for idx in range(n_max):
        c_a = p_a[idx] if idx < len(p_a) else QI_ZERO
        c_b = p_b[idx] if idx < len(p_b) else QI_ZERO
        out.append(qi_sub(c_a, c_b))
    return poly_trim(out)


def poly_scale(poly: PolyQi, scalar: GaussRat) -> PolyQi:
    """Multiply polynomial by a scalar in Q[i]."""
    if qi_is_zero(scalar):
        return ()
    return poly_trim([qi_mul(c, scalar) for c in poly])


def poly_mul(p_a: PolyQi, p_b: PolyQi) -> PolyQi:
    """Exact polynomial multiplication in Q[i][z]."""
    p_a = poly_trim(p_a)
    p_b = poly_trim(p_b)
    if not p_a or not p_b:
        return ()
    out = [QI_ZERO] * (len(p_a) + len(p_b) - 1)
    for i, c_a in enumerate(p_a):
        if qi_is_zero(c_a):
            continue
        for j, c_b in enumerate(p_b):
            if qi_is_zero(c_b):
                continue
            out[i + j] = qi_add(out[i + j], qi_mul(c_a, c_b))
    return poly_trim(out)


def poly_monic(poly: PolyQi) -> PolyQi:
    """Normalize a non-zero polynomial to leading coefficient 1."""
    poly = poly_trim(poly)
    if not poly:
        return ()
    return poly_scale(poly, qi_inv(poly[-1]))


def poly_positive_primitive(poly: PolyQi) -> PolyQi:
    """Scale by a positive rational so coefficients lie in Z[i] coprimely."""
    poly = poly_trim(poly)
    if not poly:
        return ()
    lcm_den = 1
    for re_c, im_c in poly:
        lcm_den = math.lcm(lcm_den, re_c.denominator, im_c.denominator)
    ints = []
    for re_c, im_c in poly:
        n_re = int(re_c * lcm_den)
        n_im = int(im_c * lcm_den)
        ints.append((n_re, n_im))
    gcd_num = 0
    for n_re, n_im in ints:
        gcd_num = math.gcd(gcd_num, abs(n_re), abs(n_im))
    if gcd_num == 0:
        return ()
    return tuple(
        (Fraction(n_re // gcd_num), Fraction(n_im // gcd_num))
        for n_re, n_im in ints
    )


def poly_divmod(num: PolyQi, den: PolyQi) -> tuple[PolyQi, PolyQi]:
    """Exact Euclidean division with remainder in Q[i][z]."""
    num = poly_trim(num)
    den = poly_trim(den)
    if not den:
        raise ZeroDivisionError('poly_divmod by zero polynomial')
    deg_d = len(den) - 1
    if len(num) - 1 < deg_d:
        return ((), num)
    rem = list(num)
    quot = [QI_ZERO] * (len(num) - deg_d)
    inv_lead = qi_inv(den[-1])
    for shift in range(len(num) - deg_d - 1, -1, -1):
        lead = rem[shift + deg_d]
        if qi_is_zero(lead):
            continue
        factor = qi_mul(lead, inv_lead)
        quot[shift] = factor
        for idx, d_coeff in enumerate(den):
            rem[shift + idx] = qi_sub(
                rem[shift + idx], qi_mul(factor, d_coeff)
            )
    return (poly_trim(quot), poly_trim(rem))


def poly_gcd(p_a: PolyQi, p_b: PolyQi) -> PolyQi:
    """Monic greatest common divisor in Q[i][z]."""
    cur_a = poly_monic(p_a)
    cur_b = poly_monic(p_b)
    while cur_b:
        _, rem = poly_divmod(cur_a, cur_b)
        cur_a, cur_b = cur_b, poly_monic(rem)
    return cur_a


def poly_deriv(poly: PolyQi) -> PolyQi:
    """Formal derivative p'(z) in Q[i][z]."""
    poly = poly_trim(poly)
    if len(poly) <= 1:
        return ()
    return poly_trim(
        [qi_mul(c, qi(idx)) for idx, c in enumerate(poly) if idx >= 1]
    )


def poly_antideriv_from(poly: PolyQi, base_z: GaussRat) -> PolyQi:
    """Exact integral int_{base_z}^z poly(w) dw vanishing at base_z."""
    poly = poly_trim(poly)
    raw = [QI_ZERO] + [
        qi_div(c, qi(idx + 1)) for idx, c in enumerate(poly)
    ]
    val_at_base = poly_eval(tuple(raw), base_z)
    raw[0] = qi_neg(val_at_base)
    return poly_trim(raw)


def poly_shift(poly: PolyQi, center: GaussRat) -> PolyQi:
    """Exact Taylor shift q(w) = poly(center + w) via Horner steps."""
    poly = poly_trim(poly)
    if not poly:
        return ()
    acc: PolyQi = (poly[-1],)
    for coeff in reversed(poly[:-1]):
        # Multiply acc(w) by (w + center) and add coeff.
        shifted = (QI_ZERO,) + acc
        scaled = poly_scale(acc, center)
        acc = poly_add(poly_add(shifted, scaled), (coeff,))
    return acc


def poly_scale_var(poly: PolyQi, factor: GaussRat) -> PolyQi:
    """Exact variable scaling r(w) = poly(factor * w)."""
    poly = poly_trim(poly)
    if not poly:
        return ()
    out = []
    cur_pow = QI_ONE
    for coeff in poly:
        out.append(qi_mul(coeff, cur_pow))
        cur_pow = qi_mul(cur_pow, factor)
    return poly_trim(out)


def poly_recip_conj(poly: PolyQi) -> PolyQi:
    """Conjugate-reciprocal polynomial p^*(w) = w^d conj(p(1/conj(w)))."""
    poly = poly_trim(poly)
    if not poly:
        return ()
    return poly_trim([qi_conj(c) for c in reversed(poly)])


def poly_from_roots(roots: list[GaussRat], lead: GaussRat = QI_ONE) -> PolyQi:
    """Build lead * prod_{r in roots} (z - r) in Q[i][z]."""
    acc: PolyQi = (lead,)
    for root in roots:
        acc = poly_mul(acc, (qi_neg(root), QI_ONE))
    return acc


def schur_cohn_open_disk(poly: PolyQi) -> tuple[bool, list[dict[str, str]]]:
    """For nonzero poly, the first return value is True iff all roots lie
    in |w| < 1. The zero polynomial gives False and a zero_polynomial trace.

    Uses the exact Marden-Schur-Cohn reduction:
      h^{(m)} has all m roots in |w| < 1
      iff |a_m|^2 > |a_0|^2 and
          h^{(m-1)}(w) = (conj(a_m) h^{(m)}(w) - a_0 (h^{(m)})^*(w)) / w
          has all m - 1 roots in |w| < 1,
    rescaled at each step by a positive rational to primitive Z[i] form.
    """
    cur = poly_trim(poly)
    if not cur:
        return (False, [{'reason': 'zero_polynomial'}])
    trace: list[dict[str, str]] = []
    while len(cur) - 1 >= 1:
        cur = poly_positive_primitive(cur)
        deg = len(cur) - 1
        a_lead = cur[-1]
        a_const = cur[0]
        lead_sq = qi_norm_sq(a_lead)
        const_sq = qi_norm_sq(a_const)
        margin = lead_sq - const_sq
        trace.append({
            'const_norm_sq': frac_str(const_sq),
            'deg': str(deg),
            'lead_norm_sq': frac_str(lead_sq),
            'margin': frac_str(margin),
        })
        if margin <= 0:
            return (False, trace)
        # Build F(w) = conj(a_lead) * cur(w) - a_const * cur^*(w).
        # Its constant term vanishes identically; divide by w to get deg - 1.
        recip = [qi_conj(c) for c in reversed(cur)]
        comb = [
            qi_sub(
                qi_mul(qi_conj(a_lead), cur[idx]),
                qi_mul(a_const, recip[idx]),
            )
            for idx in range(deg + 1)
        ]
        if not qi_is_zero(comb[0]):
            raise AssertionError('Schur-Cohn constant cancellation failed')
        nxt = comb[1:]
        if len(nxt) != deg or qi_is_zero(nxt[-1]):
            return (False, trace)
        cur = tuple(nxt)
    return (True, trace)


def is_self_inversive(poly: PolyQi) -> bool:
    """Return True iff poly is nonzero and poly^* == omega * poly
    for some omega with |omega|^2 == 1.
    """
    poly = poly_trim(poly)
    if not poly or qi_is_zero(poly[0]):
        return False
    lead = poly[-1]
    const = poly[0]
    if qi_norm_sq(lead) != qi_norm_sq(const):
        return False
    # Check poly^*(z) * lead == conj(const) * poly(z).
    recip = poly_recip_conj(poly)
    lhs = poly_scale(recip, lead)
    rhs = poly_scale(poly, qi_conj(const))
    return lhs == rhs


def certify_all_roots_closed_unit_disk(
    poly: PolyQi,
) -> tuple[bool, dict[str, object]]:
    """Certify zero-float that deg(poly) >= 1 and all roots obey |z| <= 1.

    Decomposes square-free radical p_sf = g * p_int where
    g = gcd(p_sf, p_sf^*):
      1. p_int has all roots strictly inside |z| < 1 (Schur-Cohn), and
      2. g is self-inversive with all roots of g' strictly inside |z| < 1
         (Cohn's 1922 unit-circle theorem + Gauss-Lucas).
    """
    poly = poly_trim(poly)
    deg = poly_deg(poly)
    if deg < 1:
        return (False, {'reason': 'degree_below_one'})
    deriv = poly_deriv(poly)
    rad_gcd = poly_gcd(poly, deriv)
    p_sf, rem_sf = poly_divmod(poly, rad_gcd)
    if rem_sf:
        raise AssertionError('square-free division left remainder')
    p_sf = poly_monic(p_sf)

    # Extract exact power z^r dividing p_sf (roots at 0 lie strictly in D).
    zero_mult = 0
    while zero_mult < len(p_sf) and qi_is_zero(p_sf[zero_mult]):
        zero_mult += 1
    p_nz = p_sf[zero_mult:]
    if len(p_nz) == 1:
        return (
            True,
            {
                'boundary_deg': 0,
                'interior_deg': zero_mult,
                'sf_deg': poly_deg(p_sf),
            },
        )

    g_unit = poly_gcd(p_nz, poly_recip_conj(p_nz))
    p_int, rem_int = poly_divmod(p_nz, g_unit)
    if rem_int:
        raise AssertionError('unit-factor division left remainder')

    int_ok, int_trace = schur_cohn_open_disk(p_int)
    if not int_ok:
        return (
            False,
            {'int_trace': int_trace, 'reason': 'exterior_non_inversive_root'},
        )

    b_deg = poly_deg(g_unit)
    if b_deg >= 1:
        if not is_self_inversive(g_unit):
            return (False, {'reason': 'gcd_not_self_inversive'})
        g_deriv = poly_deriv(g_unit)
        b_ok, b_trace = schur_cohn_open_disk(g_deriv)
        if not b_ok:
            return (
                False,
                {
                    'boundary_deriv_trace': b_trace,
                    'reason': 'self_inversive_annulus_pair',
                },
            )
    else:
        b_trace = []

    return (
        True,
        {
            'boundary_deg': b_deg,
            'boundary_deriv_steps': len(b_trace),
            'interior_deg': poly_deg(p_int) + zero_mult,
            'interior_steps': len(int_trace),
            'sf_deg': poly_deg(p_sf),
        },
    )


def certify_all_roots_outside_closed_disk(
    poly: PolyQi,
    center: GaussRat,
    radius: Fraction,
) -> tuple[bool, list[dict[str, str]]]:
    """For nonzero poly and radius R > 0, the first return value is True
    iff every root zeta satisfies |zeta - center| > R. A zero polynomial
    or nonpositive radius gives False and an invalid_input trace.
    """
    poly = poly_trim(poly)
    if poly_deg(poly) < 0 or radius <= 0:
        return (False, [{'reason': 'invalid_input'}])
    if poly_deg(poly) == 0:
        return (True, [])
    shifted = poly_scale_var(poly_shift(poly, center), qi(radius))
    if qi_is_zero(shifted[0]):
        return (False, [{'reason': 'root_at_center'}])
    recip = poly_recip_conj(shifted)
    if poly_deg(recip) != poly_deg(poly):
        return (False, [{'reason': 'degree_drop_root_at_center'}])
    return schur_cohn_open_disk(recip)


def has_root_in_closed_disk(
    poly: PolyQi,
    center: GaussRat,
    radius: Fraction,
) -> tuple[bool, list[dict[str, str]]]:
    """For nonzero poly and radius R > 0, the first return value is True
    iff some root zeta satisfies |zeta - center| <= R. A zero polynomial
    or nonpositive radius gives True by negation of the exterior test.
    The invalid_input trace indicates that this certifies no root location.
    """
    outside_all, trace = certify_all_roots_outside_closed_disk(
        poly, center, radius
    )
    return (not outside_all, trace)


def certify_all_roots_outside_open_disk(
    poly: PolyQi,
    center: GaussRat,
    radius: Fraction,
) -> tuple[bool, dict[str, object]]:
    """For nonzero poly and radius R > 0, the first return value is True
    iff every root zeta satisfies |zeta - center| >= R. A zero polynomial
    or nonpositive radius gives False and an invalid_input diagnostic.
    """
    poly = poly_trim(poly)
    if poly_deg(poly) < 0 or radius <= 0:
        return (False, {'reason': 'invalid_input'})
    if poly_deg(poly) == 0:
        return (True, {'boundary_deg': 0, 'exterior_deg': 0})
    shifted = poly_scale_var(poly_shift(poly, center), qi(radius))
    if qi_is_zero(shifted[0]):
        return (False, {'reason': 'root_at_center'})
    recip = poly_recip_conj(shifted)
    if poly_deg(recip) != poly_deg(poly):
        return (False, {'reason': 'degree_drop_root_at_center'})
    return certify_all_roots_closed_unit_disk(recip)


def has_root_in_open_disk(
    poly: PolyQi,
    center: GaussRat,
    radius: Fraction,
) -> tuple[bool, dict[str, object]]:
    """For nonzero poly and radius R > 0, the first return value is True
    iff some root zeta satisfies |zeta - center| < R. A zero polynomial
    or nonpositive radius gives True by negation of the exterior test.
    The invalid_input diagnostic means this certifies no root location.
    """
    outside_open, info = certify_all_roots_outside_open_disk(
        poly, center, radius
    )
    return (not outside_open, info)
