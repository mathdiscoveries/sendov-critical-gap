# Quantitative Sendov Critical-Gap Bounds: Complex Quartic Lower Bound 31/100, Certified Refutation of the 3/10 Conjecture, and All-Degree Structural Barriers

Lean 4 + Mathlib formalization (`SendovGap`, 429 audited public declarations, zero `sorry`, zero `native_decide`, standard axioms only) packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/sendov-critical-gap
- **Repository:** https://github.com/mathdiscoveries/sendov-critical-gap
- **License:** Apache-2.0
- **Coverage:** All 13 of 13 main results, all 8 of 8 abstract claims, and 15 of 16 supporting statements (28 of 29 total claims) of the companion paper are kernel-checked in `SendovGap` and restated among the 45 theorems in `Challenge.lean` / `comparator.json`. Only the external multi-degree Bernstein companion table (`C24`, 290 rational boxes across `4 <= n <= 20` in `m1_verify.py`) remains outside Lean (documented in `SendovGap/BARRIERS.md`), and `C28` (`borcea_two_variance_implies_inv_n`) takes Borcea's 2-variance inequality as an explicit parameter with zero custom axioms.

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Verified via `SendovGap/Verify.lean` (429/429 public declarations, zero `sorry`, zero `native_decide`, standard axioms only) and `SendovGap/Sanity.lean`; Palomar submission and independent mechanical Lean checking are pending for this commit.
