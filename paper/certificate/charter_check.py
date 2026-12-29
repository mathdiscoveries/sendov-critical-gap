"""Exact zero-float Q[i] Schur-Cohn verification of Sendov hand cases."""

# Standard Library
import argparse
from fractions import Fraction
import hashlib
import json
import sys

# First Party
import exact_qi as eq

PLANT_CHOICES = (
    'none',
    'outside-unit-disk-root',
    'broken-schur-cohn',
    'self-inversive-annulus-trap',
    'non-root-basepoint',
    'false-open-disk-boundary',
)


def stringify_keys(obj):
    """Recursively convert dictionary keys to strings for canonical JSON."""
    if isinstance(obj, dict):
        return {str(k): stringify_keys(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [stringify_keys(v) for v in obj]
    return obj


def build_zn_minus_1(deg: int) -> eq.PolyQi:
    """Build extremal boundary polynomial p(z) = z^n - 1."""
    return tuple([eq.qi(-1)] + [eq.QI_ZERO] * (deg - 1) + [eq.QI_ONE])


def build_zn_minus_z(deg: int) -> eq.PolyQi:
    """Build extremal center polynomial p(z) = z^n - z."""
    return tuple(
        [eq.QI_ZERO, eq.qi(-1)] + [eq.QI_ZERO] * (deg - 2) + [eq.QI_ONE]
    )


def build_miller_quartic() -> tuple[eq.PolyQi, Fraction]:
    """Exact Q[i][z] form of Miller's (arXiv:2506.12951v2) nonreal quartic."""
    beta = Fraction(337, 500)
    w_simple = eq.qi(Fraction(-6, 25), Fraction(19, 50))
    w_double = eq.qi(Fraction(-13, 100), Fraction(-1, 4))
    deriv = eq.poly_from_roots([w_simple, w_double, w_double], lead=eq.qi(4))
    poly = eq.poly_antideriv_from(deriv, eq.qi(beta))
    return (poly, beta)


def build_pythagorean_n9() -> tuple[eq.PolyQi, Fraction]:
    """Degree-9 Q[i][z] witness with a = 4/5 and 8 Pythagorean circle roots."""
    a_val = Fraction(4, 5)
    t_params = [
        Fraction(-3),
        Fraction(-2),
        Fraction(-1),
        Fraction(-1, 2),
        Fraction(1, 2),
        Fraction(1),
        Fraction(2),
        Fraction(3),
    ]
    roots = [eq.qi(a_val)] + [eq.pythagorean_unit_point(t) for t in t_params]
    return (eq.poly_from_roots(roots), a_val)


def verify_sendov_instance(
    poly: eq.PolyQi,
    base_a: eq.GaussRat,
    radius: Fraction,
) -> dict[str, object]:
    """Certify unit-disk containment, p(a) == 0, and critical-disk status."""
    deg = eq.poly_deg(poly)
    if deg < 2:
        raise ValueError(f'Sendov requires degree >= 2, got {deg}')
    if not eq.qi_is_zero(eq.poly_eval(poly, base_a)):
        raise ValueError('basepoint a is not a root of poly')
    disk_ok, disk_info = eq.certify_all_roots_closed_unit_disk(poly)
    if not disk_ok:
        raise ValueError(f'polynomial has root outside unit disk: {disk_info}')
    deriv = eq.poly_deriv(poly)
    in_closed, closed_trace = eq.has_root_in_closed_disk(
        deriv, base_a, radius
    )
    in_open, open_info = eq.has_root_in_open_disk(deriv, base_a, radius)
    return {
        'a': eq.qi_to_dict(base_a),
        'closed_disk_hit': in_closed,
        'closed_trace_steps': len(closed_trace),
        'deg': deg,
        'disk_certificate': disk_info,
        'open_disk_hit': in_open,
        'open_disk_info': open_info,
        'radius': eq.frac_str(radius),
    }


def check_hand_cases() -> dict[str, object]:
    """Run all four exact Q[i] hand-case families."""
    degs = (2, 3, 4, 8, 9, 10)
    boundary_rows = []
    for deg in degs:
        poly = build_zn_minus_1(deg)
        res = verify_sendov_instance(poly, eq.QI_ONE, Fraction(1))
        assert res['closed_disk_hit'] is True
        assert res['open_disk_hit'] is False
        assert res['disk_certificate']['boundary_deg'] == deg
        boundary_rows.append({
            'boundary_deg': res['disk_certificate']['boundary_deg'],
            'closed_disk_hit': res['closed_disk_hit'],
            'deg': deg,
            'open_disk_hit': res['open_disk_hit'],
        })

    # Exact rational brackets R_lo < n^{-1/(n-1)} < R_hi at a = 0.
    center_brackets = {
        2: (Fraction(2, 5), Fraction(3, 5)),
        3: (Fraction(4, 7), Fraction(3, 5)),
        4: (Fraction(3, 5), Fraction(7, 10)),
        8: (Fraction(7, 10), Fraction(4, 5)),
        9: (Fraction(3, 4), Fraction(4, 5)),
        10: (Fraction(3, 4), Fraction(17, 20)),
    }
    center_rows = []
    for deg in degs:
        poly = build_zn_minus_z(deg)
        res = verify_sendov_instance(poly, eq.QI_ZERO, Fraction(1))
        assert res['closed_disk_hit'] is True
        assert res['open_disk_hit'] is True
        r_lo, r_hi = center_brackets[deg]
        deriv = eq.poly_deriv(poly)
        out_lo, _ = eq.certify_all_roots_outside_closed_disk(
            deriv, eq.QI_ZERO, r_lo
        )
        in_hi, _ = eq.has_root_in_open_disk(deriv, eq.QI_ZERO, r_hi)
        assert out_lo is True and in_hi is True
        center_rows.append({
            'deg': deg,
            'outside_r_lo': out_lo,
            'r_hi': eq.frac_str(r_hi),
            'r_lo': eq.frac_str(r_lo),
            'strictly_inside_r_hi': in_hi,
            'strictly_inside_unit': res['open_disk_hit'],
        })

    miller_poly, beta = build_miller_quartic()
    open_ok, open_trace = eq.schur_cohn_open_disk(miller_poly)
    assert open_ok is True and len(open_trace) == 4
    half_chord = (Fraction(1) + beta) / Fraction(2)
    quad_bound = Fraction(1) - Fraction(1, 6) * beta * (Fraction(1) - beta)
    miller_deriv = eq.poly_deriv(miller_poly)
    beyond_half, _ = eq.certify_all_roots_outside_closed_disk(
        miller_deriv, eq.qi(beta), half_chord
    )
    within_quad, _ = eq.has_root_in_open_disk(
        miller_deriv, eq.qi(beta), quad_bound
    )
    dp_beta_sq = eq.qi_norm_sq(eq.poly_eval(miller_deriv, eq.qi(beta)))
    lemma4_cap_sq = (Fraction(1) + beta) ** 4
    assert beyond_half is True
    assert dp_beta_sq > lemma4_cap_sq
    assert within_quad is True
    miller_summary = {
        'all_roots_in_open_unit_disk': open_ok,
        'beta': eq.frac_str(beta),
        'deriv_at_beta_norm_sq': eq.frac_str(dp_beta_sq),
        'exceeds_half_chord': beyond_half,
        'half_chord': eq.frac_str(half_chord),
        'lemma4_cap_sq': eq.frac_str(lemma4_cap_sq),
        'obeys_complex_quartic_c_1_6': within_quad,
        'quad_bound_c_1_6': eq.frac_str(quad_bound),
        'schur_cohn_steps': open_trace,
        'violates_miller_real_lemma4': dp_beta_sq > lemma4_cap_sq,
    }

    p9_poly, a9 = build_pythagorean_n9()
    r9 = Fraction(1) - Fraction(1, 9) * a9 * (Fraction(1) - a9)
    res9 = verify_sendov_instance(p9_poly, eq.qi(a9), r9)
    assert res9['closed_disk_hit'] is True
    assert res9['open_disk_hit'] is True
    assert res9['disk_certificate']['boundary_deg'] == 8

    return {
        'boundary_zn_minus_1': boundary_rows,
        'center_zn_minus_z': center_rows,
        'miller_nonreal_quartic': miller_summary,
        'pythagorean_n9': {
            'a': eq.frac_str(a9),
            'boundary_deg': res9['disk_certificate']['boundary_deg'],
            'deg': 9,
            'open_disk_hit_at_r9': res9['open_disk_hit'],
            'r9': eq.frac_str(r9),
        },
    }


def broken_top_only_schur(poly: eq.PolyQi) -> bool:
    """Sabotaged Schur check inspecting only top-level |a_d|^2 > |a_0|^2."""
    poly = eq.poly_trim(poly)
    return len(poly) >= 2 and eq.qi_norm_sq(poly[-1]) > eq.qi_norm_sq(poly[0])


def run_planted_false(variant: str) -> int:
    """Execute a pre-registered planted false variant (must exit non-zero)."""
    if variant == 'outside-unit-disk-root':
        # p(z) = (z - 1)(z + 3)^2 has critical points -3 and -1/3 (> 1 from 1).
        bad_poly = eq.poly_from_roots([eq.qi(1), eq.qi(-3), eq.qi(-3)])
        try:
            verify_sendov_instance(bad_poly, eq.QI_ONE, Fraction(1))
        except ValueError as exc:
            print(f'CAUGHT outside-unit-disk-root: {exc}', file=sys.stderr)
            return 2
        return 0

    if variant == 'broken-schur-cohn':
        # Trap h(w) = (w - 2)(w - 1/4) = w^2 - 9/4 w + 1/2:
        # |a_2|^2 = 1 > 1/4 = |a_0|^2 fools top-only check despite root w = 2.
        trap = eq.poly_from_roots([eq.qi(2), eq.qi(Fraction(1, 4))])
        sabotaged = broken_top_only_schur(trap)
        exact_ok, trace = eq.schur_cohn_open_disk(trap)
        if sabotaged and not exact_ok:
            print(
                f'CAUGHT broken-schur-cohn: top-only={sabotaged} but step m=1 '
                f'margin={trace[-1]["margin"]} <= 0',
                file=sys.stderr,
            )
            return 3
        return 0

    if variant == 'self-inversive-annulus-trap':
        # p(z) = (z - 1)(z^2 - 5/2 z + 1) is self-inversive with |a_3| == |a_0|
        # yet has reciprocal roots z = 2 and z = 1/2 outside |z| = 1.
        annulus = eq.poly_from_roots(
            [eq.qi(1), eq.qi(2), eq.qi(Fraction(1, 2))]
        )
        try:
            verify_sendov_instance(annulus, eq.QI_ONE, Fraction(1))
        except ValueError as exc:
            print(
                f'CAUGHT self-inversive-annulus-trap: {exc}', file=sys.stderr
            )
            return 4
        return 0

    if variant == 'non-root-basepoint':
        # p(z) = (z + 1)^9 evaluated at non-root basepoint a = 1/2.
        non_root = eq.poly_from_roots([eq.qi(-1)] * 9)
        try:
            verify_sendov_instance(
                non_root, eq.qi(Fraction(1, 2)), Fraction(1)
            )
        except ValueError as exc:
            print(f'CAUGHT non-root-basepoint: {exc}', file=sys.stderr)
            return 5
        return 0

    if variant == 'false-open-disk-boundary':
        # False claim that p(z) = z^9 - 1 at a = 1 has a critical point
        # strictly inside the open disk |zeta - 1| < 1.
        res = verify_sendov_instance(
            build_zn_minus_1(9), eq.QI_ONE, Fraction(1)
        )
        if res['open_disk_hit'] is True:
            return 0
        print(
            'CAUGHT false-open-disk-boundary: z^9 - 1 at a = 1 has '
            'open_disk_hit=False (Rubinstein boundary equality)',
            file=sys.stderr,
        )
        return 6

    raise ValueError(f'unknown planted variant: {variant}')


def build_parser() -> argparse.ArgumentParser:
    """Build CLI parser with single-letter short aliases on all options."""
    parser = argparse.ArgumentParser(
        description='Exact Q[i] Schur-Cohn verification of Sendov hand cases.'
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


def main(argv=None) -> int:
    """CLI entry point."""
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.plant != 'none':
        return run_planted_false(args.plant)

    payload = stringify_keys({
        'hand_cases': check_hand_cases(),
        'problem': 'sendov-critical-gap',
        'scope': 'hand_cases',
    })
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    digest = hashlib.sha256(canonical.encode('utf-8')).hexdigest()
    payload['sha256'] = digest

    if args.output:
        with open(args.output, 'w', encoding='utf-8') as handle:
            json.dump(payload, handle, sort_keys=True, indent=2)
            handle.write('\n')

    if not args.quiet:
        hc = payload['hand_cases']
        m4 = hc['miller_nonreal_quartic']
        p9 = hc['pythagorean_n9']
        print(
            f"boundary z^n-1 verified degrees="
            f"{[row['deg'] for row in hc['boundary_zn_minus_1']]} "
            f"(all closed=True, open=False)"
        )
        print(
            f"center z^n-z verified degrees="
            f"{[row['deg'] for row in hc['center_zn_minus_z']]} "
            f"(exact Schur-Cohn brackets around n^(-1/(n-1)))"
        )
        print(
            f"Miller Q[i] quartic (beta={m4['beta']}): "
            f"violates_real_lemma4={m4['violates_miller_real_lemma4']} "
            f"obeys_c_1_6={m4['obeys_complex_quartic_c_1_6']}"
        )
        print(
            f"Pythagorean n=9 (a={p9['a']}, r9={p9['r9']}): "
            f"boundary_deg={p9['boundary_deg']} "
            f"open_disk_hit={p9['open_disk_hit_at_r9']}"
        )
        print(f'sha256={digest}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
