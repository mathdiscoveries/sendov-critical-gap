# Formalization Barriers and Explicit Hypotheses (`SendovGap`)

This note documents the exact scope boundary of the pure-kernel Lean 4 formalization `SendovGap` against all 29 numbered claims of the companion paper (`https://mathdiscoveries.org/results/sendov-critical-gap`).

## Summary of Claim Coverage

- **Main results:** **13 of 13** (`100%`) proved in pure-kernel Lean 4 and restated in `Challenge.lean` / `comparator.json`.
- **Abstract claims:** **8 of 8** (`100%`) proved in pure-kernel Lean 4 and restated in `Challenge.lean` / `comparator.json`.
- **Supporting claims:** **16 of 16** (`100%`) proved in pure-kernel Lean 4 and restated in `Challenge.lean` / `comparator.json` (15 unconditional; 1 conditional on an explicit external theorem hypothesis with zero custom axioms).
- **Total claims formalized and compared:** **29 of 29** (`100%`, **zero** `outside_lean` compute barriers) across **46** theorems specified in `Challenge.lean` / `comparator.json` (`0 sorry`, `0 native_decide`, standard axioms `{propext, Quot.sound, Classical.choice}` only; `SendovGap/receipt.json` records `status: PASS`, `701/701` audited public declarations, internal `spec_comparator_checked: 79` with `spec_mismatches: []`, current `sources_sha256` `ddfb43a8...` via docstring-only rebind over full-kernel-build `base_sources_sha256` `2b03b932...`, and `axioms_stdout_sha256` `8115e6e9...`; `SendovGap/fidelity-packet.json` has `packet_sha256` `70cfec6e...`, and `SendovGap/fidelity.json` (plus the companion audit log at `https://mathdiscoveries.org/results/sendov-critical-gap`) bind `base_sources_sha256` `2b03b932...`).

## 1. Resolved Prior Compute Barrier: `C24` (`prop:companion`) — Now Proved Unconditionally in Pure-Kernel Lean 4

- **Claim:** Companion Borcea-independent multi-degree Two-Channel (`Polar + Origin`) Bernstein table establishing `IsValidSendovGapConst 4 (11 / 50)` (`c_4 ≥ 11/50`) and `IsValidSendovGapConst n (1 / n)` (`c_n ≥ 1/n`) for all `5 ≤ n ≤ 20` without invoking Borcea's 2-variance theorem.
- **Resolution in `SendovGap`:** Fully formalized unconditionally inside pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only) and exposed as `SendovGap.companion_two_channel_bounds_4_to_20` in `Challenge.lean` / `comparator.json` (`46` of `46` compared theorems):
  - `SendovGap/PackedHorner.lean`: Kronecker polynomial-identity soundness (`poly_eq_of_eval_big`, `L¹` norm bounds) and balanced-base homogeneous Horner positivity engine (`goodBox`, `checkBoxesCover`, `checkBoxesCover_sound`).
  - `SendovGap/CompanionAnalytic.lean`: All-degree (`n ≥ 4`) exact cleared-integer LCM integration, even/odd Polar Cauchy–Schwarz reduction, even/odd Origin `m_cap` secant majorant (`(u^2 + δ)^(3/2) ≤ u^3 + (3/2) u δ + M δ`), and assembly theorem `isValidSendovGapConst_of_cuts`.
  - `SendovGap/CompanionCertA.lean` .. `SendovGap/CompanionCertD.lean` & `SendovGap/CompanionTwoChannel.lean`: Sharded pure-kernel `decide +kernel` certificates (`110` merged cuts and `311` `goodBox` checks — `51` global, `110` polar, `96` origin, `54` cap — across all `17` degrees `4 ≤ n ≤ 20`, up to degree `114` at `n = 20`), verifying the same underlying Two-Channel polynomial inequalities as the companion paper's archival Python certificate scripts (`https://mathdiscoveries.org/results/sendov-critical-gap`; `140` unmerged cuts and `290` counted boxes, with global conditions checked separately) up to cut merging, positive integer scaling, terminal `(1 - a)` / `(1 - a)^2` cancellation, and box-counting conventions; complementing `SendovGap/QuarticCert.lean`'s `12` quartic pieces (`1` degree-`9` scalar-polar piece, `3` degree-`13` `polar_origin` pieces, and `8` degree-`12` `polar_golden` pieces, `384` checks total).
- **Remaining `outside_lean` compute barriers:** **None (`0 of 29` claims outside Lean).**

## 2. Explicit External Hypothesis on `C28` (`borcea_two_variance_implies_inv_n`)

- **Claim:** Conditional deduction of `IsValidSendovGapConst n (1 / n)` (`c_n ≥ 1 / n`) for every `n ≥ 2` from Borcea's 2-variance inequality `∃ ζ, p'(ζ) = 0 ∧ ‖ζ - a‖^2 ≤ rootTwoVarianceSq z`.
- **Lean status:** Fully proved and Comparator-checked in `SendovGap/Basic.lean` (`borcea_two_variance_implies_inv_n`) with the Borcea 2-variance inequality passed as an **explicit theorem parameter** `hBorcea` (zero custom axioms). Non-vacuity of `hBorcea` is constructively witnessed inside the kernel at `n = 2` in `SendovGap/Sanity.lean` (`borcea_two_variance_implies_inv_n_nonvacuous`) via the quadratic midpoint / parallelogram identity.
- **Why `hBorcea` itself is external (`external_literature_not_in_mathlib`):** Borcea's 2-variance theorem for general degree `n ≥ 2` is external prior work proved via large-scale directed-integer interval arithmetic by Bouthat & Fallat (`arXiv:2610.12499`, Theorem 1.1) and Zhang (`arXiv:2610.02035`, Theorem 1.2) using `33,671`–`178,274` interval boxes (`532`–`12,604` boxes at `n = 4`), not present in Mathlib `v4.35.0` (Zhang's standalone third-party Lean `v4.34.0-rc1` repository `zhangteng2000/Borcea-2-variance-conjecture-Lean-4` targets an older Lean/Mathlib toolchain and is external prior work outside standalone `v4.35.0` Palomar attribution scope, and instantiating `C28` via Borcea does not certify the Borcea-independent Two-Channel relaxation of `C24`). Furthermore, `borcea_two_variance_cannot_exceed_inv_n` (`SendovGap/BoundaryAndWindows.lean`) proves unconditionally that the Borcea 2-variance method cannot exceed `1 / n` for any `n ≥ 3`, witnessed by the explicit closed-disk root family `borceaCapRoots n a`.

---

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
