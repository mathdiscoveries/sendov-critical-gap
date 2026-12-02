# Formalization Barriers and Explicit Hypotheses (`SendovGap`)

This note documents the exact scope boundary of the pure-kernel Lean 4 formalization `SendovGap` against all 29 numbered claims of the companion paper (`papers/sendov-critical-gap/draft3/trust-boundary.json`).

## Summary of Claim Coverage

- **Main results:** **13 of 13** (`100%`) proved in pure-kernel Lean 4 and restated in `Challenge.lean` / `comparator.json`.
- **Abstract claims:** **8 of 8** (`100%`) proved in pure-kernel Lean 4 and restated in `Challenge.lean` / `comparator.json`.
- **Supporting claims:** **15 of 16** (`93.8%`) proved in pure-kernel Lean 4 and restated in `Challenge.lean` / `comparator.json` (14 unconditional; 1 conditional on an explicit external theorem hypothesis with zero custom axioms).
- **Total claims formalized and compared:** **28 of 29** across **45** Comparator-checked theorems (`0 sorry`, `0 native_decide`, standard axioms `{propext, Quot.sound, Classical.choice}` only).

## 1. Unformalized Supporting Claim: `C24` (`prop:companion`, `outside_lean_class: external_compute_scale`)

- **Claim:** Companion multi-degree Bernstein table establishing `c_4 ≥ 11/50` and `c_n ≥ 1/n` for `5 ≤ n ≤ 20` via the Two-Channel (`Polar + Origin`) relaxation.
- **Independent verification:** Exact zero-float rational arithmetic verifier `evidence/pod/theoretician/m1_verify.py` checking `evidence/pod/theoretician/m1_certs.py` (2,126 lines encoding 140 piecewise-affine cuts and 290 exact rational Bernstein boxes across 17 degrees `4 ≤ n ≤ 20`).
- **Concrete Lean barrier (`external_compute_scale`):** Certifying all 290 two-channel Bernstein boxes across 17 degrees up to degree 20 inside the pure Lean 4 kernel without `native_decide` requires evaluating high-degree rational Bernstein expansions (degree scaling up to `4n + 8 ≈ 88` per box across 290 boxes, orders of magnitude beyond the 12 degree-4 pieces in `SendovGap/QuarticCert.lean` whose kernel reduction already constitutes the dominant build cost of `SendovGap`).
- **Mathematical status:** Strictly superseded inside `SendovGap` at `n = 4` by the stronger unconditional bound `quartic_sendov_gap_31_100` (`c_4 ≥ 31/100 > 11/50`), and conditionally superseded for all `n ≥ 2` by `borcea_two_variance_implies_inv_n` (`c_n ≥ 1/n`). No main theorem or abstract claim depends on `C24`.

## 2. Explicit External Hypothesis on `C28` (`borcea_two_variance_implies_inv_n`)

- **Claim:** Conditional deduction of `IsValidSendovGapConst n (1 / n)` (`c_n ≥ 1 / n`) for every `n ≥ 2` from Borcea's 2-variance inequality `∃ ζ, p'(ζ) = 0 ∧ ‖ζ - a‖^2 ≤ rootTwoVarianceSq z`.
- **Lean status:** Fully proved and Comparator-checked in `SendovGap/Basic.lean` (`borcea_two_variance_implies_inv_n`) with the Borcea 2-variance inequality passed as an **explicit theorem parameter** `hBorcea` (zero custom axioms). Non-vacuity of `hBorcea` is constructively witnessed inside the kernel at `n = 2` in `SendovGap/Sanity.lean` (`borcea_two_variance_implies_inv_n_nonvacuous`) via the quadratic midpoint / parallelogram identity.
- **Why `hBorcea` itself is external (`external_literature_not_in_mathlib`):** Borcea's 2-variance theorem for general degree `n ≥ 2` is external prior work proved via large-scale directed-integer interval arithmetic by Bouthat & Fallat (`arXiv:2610.12499`, Theorem 1.1) and Zhang (`arXiv:2610.02035`, Theorem 1.2) using `33,671`–`178,274` interval boxes (`532`–`12,604` boxes at `n = 4`), not present in Mathlib `v4.35.0`. Furthermore, `borcea_two_variance_cannot_exceed_inv_n` (`SendovGap/BoundaryAndWindows.lean`) proves unconditionally that the Borcea 2-variance method cannot exceed `1 / n` for any `n ≥ 3`, witnessed by the explicit closed-disk root family `borceaCapRoots n a`.

---

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
