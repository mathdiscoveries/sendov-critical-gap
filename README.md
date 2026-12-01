# Quantitative Sendov Critical-Gap Bounds: Complex Quartic Lower Bound 31/100, Certified Refutation of the 3/10 Conjecture, and All-Degree Structural Barriers

Lean 4 + Mathlib formalization (`SendovGap`, 417 audited public declarations, zero `sorry`, zero `native_decide`, standard axioms only) packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/sendov-critical-gap
- **Repository:** https://github.com/mathdiscoveries/sendov-critical-gap
- **License:** Apache-2.0
- **Coverage:** All 13 of 13 main results and all 8 of 8 abstract claims of the companion paper are kernel-checked in `SendovGap` and restated among the 31 theorems in `Challenge.lean` / `comparator.json`. Among the 16 supporting statements, 1 (`sc2_single_cluster_eliminates_below_one_third`, claim C27) is named in this comparator, while the other 15 consist of 10 companion-library Lean proofs outside the comparator, 4 written proofs, and 1 companion Python certificate.

## Build and Check

```bash
lake build
```

## Provenance and Review Status

AI systems generated and checked this formalization. No human mathematician has yet refereed the proof. Local verification passes via `SendovGap/Verify.lean` (417/417 public declarations, zero `sorry`, zero `native_decide`, standard axioms only); Palomar submission and independent mechanical Lean checking are pending for this commit.
