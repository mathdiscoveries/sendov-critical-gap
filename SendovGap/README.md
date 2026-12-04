# `SendovGap` — Pure-Kernel Lean 4 Formalization of Quantitative Sendov Critical-Gap Bounds

**Provenance:** Generated and checked by AI systems.  
**Review Status:** No human mathematician has yet refereed the proof.  
**Toolchain:** Lean `v4.35.0` + Mathlib (`v4.35.0`), strictly pure kernel (`allow_native_decide: false`).  
**Canonical Claim Ledger & Barriers:** `lean/sources/claims.md` and `lean/SendovGap/BARRIERS.md`.

---

## Prior-Work Attribution Fence

- **Classical Sendov & Qualitative Milestones (no claim made here):** Sendov's conjecture was posed in 1958, with foundational low-degree, boundary, and asymptotic milestones by Rubinstein (1968), Goodman–Rahman–Ratti (1969), Schmeisser (1969), Borcea (1996), and Tao (2022, sufficiently large $n$). Qualitative Sendov's conjecture ($r_n(a) \le 1$) and the qualitative Phelps–Rodriguez conjecture ($r_n(a) < 1$ on $a \in [0, 1)$, equality at $a = 1$ iff $p(z) = \lambda(z^n - 1)$) were proved in August 2026 by Lech Mazur (ProofAtlas) and digested and formalized in Lean 4 by Terence Tao (`teorth/sendov`, Aug–Oct 2026). This library builds strictly on the quantitative critical-gap problem $c_n$ rather than qualitative Sendov.
- **Borcea 2-Variance Theorem (Oct 2026):** Bouthat & Fallat (`arXiv:2610.12499v1`, Theorem 1.1) and Zhang (`arXiv:2610.02035v1`, Theorem 1.2) proved Borcea's 2-variance inequality $d(p, a) \le \sigma_2(p)$ for all $n \ge 2$ (`33,671`–`178,274` directed-integer boxes; `532`–`12,604` boxes at $n = 4$). Here `borcea_two_variance_implies_inv_n` formalizes the 3-line deduction of $c_n \ge 1/n$ from that inequality taken as an **explicit parameter** `hBorcea` (zero custom axioms; constructively witnessed at $n = 2$ in `SendovGap/Sanity.lean`), while `borcea_two_variance_cannot_exceed_inv_n` proves that the Borcea 2-variance bound cannot exceed $1/n$ for any $n \ge 3$, witnessed by the explicit closed-disk root family `borceaCapRoots n a`.
- **Michael J. Miller's Quantitative Program (2004, 2005, 2025) & Rahman (1972):** Miller (`arXiv:math/0312130v2`, 2004) conjectured $c_n \ge 3/10$ for all $n \ge 2$; Miller (2005, *Trans. Amer. Math. Soc.*) proved an asymptotic $a \to 1^-$ bound; Miller (`arXiv:2506.12951v2`, Sept 2025) posed Conjecture 1 ($\inf_{n \ge 2} c_n > 0$), proved $c_2 = 1/2$, $c_3 = 1/3$ (citing Rahman 1972), and real-quartic $c = 1/3$, and reported floating-point searches (`Tables 1–10`) without certified finite-degree disproofs. Here `cubic_sendov_gap_exact` proves complex $c_3 = 1/3$ directly from the Polar channel without citing Rahman (1972), and `refute_miller_2004_three_tenths` disproves Miller's 2004 conjecture $c_n \ge 3/10$ unconditionally inside the Lean 4 kernel.

---

## Coverage Summary (Claim Counts with Denominators)

- **Companion paper numbered claims (`29` total in `trust-boundary.json`):** **29 of 29 (`100%`)** formalized and restated across **46** Palomar Comparator theorems in `Challenge.lean` / `comparator.json` (**zero** `outside_lean` compute barriers):
  - **Main results:** **13 of 13** (`100%`) proved unconditionally in pure-kernel Lean 4 and compared.
  - **Abstract claims:** **8 of 8** (`100%`) proved unconditionally in pure-kernel Lean 4 and compared.
  - **Supporting statements:** **16 of 16** (`100%`) proved in pure-kernel Lean 4 and compared (`15` unconditional, including `C14` admissible-constant `EReal` characterization, `C22` degree-4 scalar polar sharpness at `1/6`, `C24` Borcea-independent multi-degree Two-Channel bounds `c_4 ≥ 11/50` and `c_n ≥ 1/n` for `5 ≤ n ≤ 20` in `CompanionTwoChannel.lean`, `C26` all-degree two-channel boundary feasibility, and `C29` quarter-window bound `1 - 1/(3n)` in `SendovGap/Supporting.lean`; `1` conditional on explicit external parameter `hBorcea` in `C28` `borcea_two_variance_implies_inv_n` with zero custom axioms, documented in `SendovGap/BARRIERS.md`).
- **Open conjectures (not proved):** Exact complex quartic value $c_4 = 1/3$ (currently placed in $[31/100, 3077500/8630697]$ in Lean, and $[31/100, 1/3]$ with Miller 2005's asymptotic expansion) and Miller's uniform Conjecture 1 ($\inf_{n \ge 2} c_n > 0$) remain open.

---

## Verification Receipt & Kernel Audit

The **`46`-theorem / `701`-declaration (`29 of 29` claims = `100%`)** pure-kernel package is recorded in `SendovGap/receipt.json` (`status: PASS`, `mode: comment_only_certified`, `allow_native_decide: false`, `declarations_verified: 701`, internal `kernel_audit.spec_comparator_checked: 79` with `spec_mismatches: []`, `kernel_fidelity.ok: true`, current `sources_sha256` `ddfb43a8c3d93bddce97d7bb2e64da6c649ff16ca1280805ca8c2d4f801fbe57` via docstring-only rebind over full-kernel-build `base_sources_sha256` `2b03b932d5e07106b261335e6c5ffe386485585fc925abd2faef6a3152c89a73`, `axioms_stdout_sha256` `8115e6e99012fc1ef60e077e1bcedc028adb8ec7a334a5e8e61d7a4669251df0`, and `per_file_sha256` covering `18` receipt-tracked `.lean` files; `SendovGap/fidelity-packet.json` has canonical `packet_sha256` `70cfec6ea723c71dcdd3dd63e3d060953d7d04d3aed6eac45e796de9328b6d6a`; `SendovGap/fidelity.json` (and the companion audit log at `https://mathdiscoveries.org/results/sendov-critical-gap`) bind the carried-forward full-kernel-build `base_sources_sha256` `2b03b932...`), including the Borcea-independent `C24` pure-kernel engine and certificates (`110` merged cuts, `311` `goodBox` checks across all `17` degrees `4 ≤ n ≤ 20`):

- **Compiler trust:** `"allow_native_decide": false` (zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`)
- **Forbidden constructs:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `unsafe`, `0` `opaque`, `0` `implemented_by`, `0` `extern`
- **Public declarations audited in `SendovGap/Verify.lean`:** `701` of `701` public declarations across `15` implementation modules (`18` receipt-hashed `.lean` files / `20` total `.lean` files)
- **Sanity suite (`SendovGap/Sanity.lean`):** `90` public Sanity theorems (`26` affirmative + `26` negative definition tests covering all `26` `Challenge.lean` definitions, plus `38` kernel-bound non-vacuity witnesses covering all `38` binder-bearing compared theorems; `8` compared theorems are 0-binder)
- **Palomar Comparator Interface (`Challenge.lean` / `Solution.lean` / `comparator.json`):** specifies `46` compared theorems and `26` definitions (internal kernel signature comparison in `SendovGap/receipt.json`: `spec_comparator_checked: 79`, `spec_mismatches: []`; no separate standalone `lake comparator` transcript is shipped in this repository)

---

## Module Structure & Verified Theorems (`20` `.lean` files, `26,815` lines total; `18` library files, `26,249` lines)

| File | Lines | Public Decls | Contents & Headline Declarations |
|---|---:|---:|---|
| `lean/SendovGap.lean` | `73` | — | Root module re-exporting all 15 implementation submodules. |
| `lean/SendovGap/Defs.lean` | `174` | `26` | All 26 self-contained specification definitions matching `Challenge.lean` identically (`HasUnitDiskRoots`, `SatisfiesSendovGap`, `IsValidSendovGapConst`, `polarQuad`, `originQuad`, `originA`, `originB`, `nearestCritDist`, `sendovRadius`, `sendovGapConst`, `quarticScalarPolarJ3`, `polyRev`, `rootCentroid`, `rootTwoVarianceSq`, `twoChannelBdryThreshold`, `xiPol`, `xiOrig`, `xtGL`, `singleClusterPoly`, `sc2SingleCluster*`, `borceaOddOmega`, `borceaEvenOmega`, `borceaCapRoots`). |
| `lean/SendovGap/Basic.lean` | `1,969` | `64` | `gauss_lucas_unit_disk`, `exists_roots_and_crit_tuples`, `satisfiesSendovGap_zero`, `satisfiesSendovGap_one`, universal Cohn `SC2` (`cohn_SC2_general`), Polar channel (`polar_channel_P_R`, `polar_channel_scalar_bound`), all-$m$ Origin channel (`origin_channel_exact`, `origin_channel_tangent_elim`), `borcea_two_variance_implies_inv_n`, and rational / zero-GCD integer Bernstein engines. |
| `lean/SendovGap/QuarticCert.lean` | `490` | `84` | Zero-GCD scaled-integer polynomial engine `SPoly`, `checkPolarSecantQ4`, `checkPolarOriginPiece`, `checkPolarGoldenPiece`, and all `12` pure-kernel `decide` certificates (`1` degree-`9` scalar-polar piece, `3` degree-`13` `polar_origin` pieces, and `8` degree-`12` `polar_golden` pieces; `384` Bernstein checks total) for `c_4 ≥ 31 / 100`. |
| `lean/SendovGap/CubicAndQuartic.lean` | `3,009` | `72` | `cubic_polar_sos_identity`, `cubic_sendov_gap_one_third`, `cubic_sendov_gap_le_one_third`, `cubic_sendov_gap_exact`, `quartic_scalar_polar_sos_identity`, `quartic_P6_ge_89`, `quartic_sendov_gap_one_sixth`, `quartic_golden_identity`, `rpow_three_halves_secant_le`, `quartic_polar_secant_majorant`, `quartic_sendov_gap_31_100`, and `quartic_two_channel_defeat_witness`. |
| `lean/SendovGap/MillerCert.lean` | `509` | `75` | Zero-GCD Bareiss-scaled real-integer (`List ℤ`) and Gaussian-integer (`List (ℤ × ℤ)`) Schur–Cohn & critical-point checkers (`checkRealWitness`, `checkQIWitness`) and pure-kernel `decide` certificates for all `11` witnesses (`n ∈ {4, 5, 6, 8, 11, 12, 15, 20, 25, 30}` plus `n = 12` nonreal `ℚ[i]`). |
| `lean/SendovGap/MillerRefutation.lean` | `1,453` | `60` | Pure-kernel Marden–Schur–Cohn theorem (`schurCohn_step_open_disk`), soundness theorems, all `11` certified upper bounds (`miller_upper_n4`..`miller_upper_n30`, `miller_nonconj_qi_n12`), `refute_universal_one_third`, `refute_miller_2004_three_tenths`, `quartic_two_sided_sandwich`, and `unconditional_separation_c30_lt_3_10_lt_31_100_le_c4`. |
| `lean/SendovGap/BoundaryAndWindows.lean` | `1,330` | `40` | `twoChannelBdryThreshold_at_3`, `twoChannelBdryThreshold_at_4`, `twoChannelBdryThreshold_lt_three_over_two_n`, `xiOrig_lt_xiPol_iff`, `polar_strictly_implies_gt_xtGL`, `sc2SingleClusterMargin_tendsto_slope`, `sc2_single_cluster_eliminates_below_one_third`, `center_window_inv_n`, `center_window_log`, `center_window_nat_log`, and `borcea_two_variance_cannot_exceed_inv_n`. |
| `lean/SendovGap/Supporting.lean` | `1,435` | `8` | `nearestCritDist_le_iff`, `exists_hasUnitDiskRoots`, `sendovRadius_le_iff`, `isValidSendovGapConst_iff_le_sendovGapConst` (`C14`), `quartic_scalar_polar_sharp_one_sixth` (`C22`), `two_channel_boundary_feasible` (`C26`), `quarter_window_third_inv_n` (`C29`), and `isValidSendovGapConst_neg_two_mul`. |
| `lean/SendovGap/PackedHorner.lean` | `827` | `44` | Pure-kernel Kronecker polynomial-identity engine (`poly_eq_of_eval_big`, `polyNorm1` algebra) and balanced-base homogeneous Horner positivity engine (`goodBox`, `goodBox_sound`, `checkBoxesCover`, `checkBoxesCover_sound`). |
| `lean/SendovGap/CompanionAnalytic.lean` | `2,228` | `66` | All-degree (`n ≥ 4`) Borcea-independent Two-Channel reductions (`polar_cut_contradiction`, `origin_cut_contradiction`, `rpow_three_halves_add_le`, `intervalIntegral_mul_sq_le`, exact `lcmUpTo` integration) and assembly theorem `isValidSendovGapConst_of_cuts`. |
| `lean/SendovGap/CompanionCertA.lean` | `1,938` | `63` | Pure-kernel `decide +kernel` Two-Channel certificates for degrees `n ∈ {4..11}` (`companion_valid_n4`..`companion_valid_n11`). |
| `lean/SendovGap/CompanionCertB.lean` | `2,709` | `41` | Pure-kernel `decide +kernel` Two-Channel certificates for degrees `n ∈ {12..15}` (`companion_valid_n12`..`companion_valid_n15`). |
| `lean/SendovGap/CompanionCertC.lean` | `3,537` | `35` | Pure-kernel `decide +kernel` Two-Channel certificates for degrees `n ∈ {16..18}` (`companion_valid_n16`..`companion_valid_n18`). |
| `lean/SendovGap/CompanionCertD.lean` | `2,375` | `22` | Pure-kernel `decide +kernel` Two-Channel certificates for degrees `n ∈ {19, 20}` (`companion_valid_n19`, `companion_valid_n20`). |
| `lean/SendovGap/CompanionTwoChannel.lean` | `61` | `1` | Top-level assembly theorem `companion_two_channel_bounds_4_to_20` (`C24`: `c_4 ≥ 11/50` and `c_n ≥ 1/n` for all `5 ≤ n ≤ 20`). |
| `lean/SendovGap/Verify.lean` | `1,448` | — | `#check @...` and `#print axioms ...` on all `701` public declarations. |
| `lean/SendovGap/Sanity.lean` | `684` | — | `90` public Sanity theorems (`26` affirmative + `26` negative definition tests + `38` non-vacuity witnesses). |
| `lean/Challenge.lean` | `551` | — | Self-contained Palomar Challenge specification (`26` definitions + `46` compared theorems). |
| `lean/Solution.lean` | `15` | — | Palomar Solution re-exporting `SendovGap`. |

---

## Exact Certified Constants Summary

- **Cubic exact constant (`cubic_sendov_gap_exact`):** $c_3 = \frac{1}{3}$ (with rational sharpness certificate $c_3 \le \frac{2779}{8325}$ at $a = \frac{999}{1000}$).
- **Quartic two-sided sandwich (`quartic_two_sided_sandwich` for $\frac{31}{100} \le c_4 \le \frac{3077500}{8630697}$; `twoChannelBdryThreshold_at_4` for `twoChannelBdryThreshold 4 = 59/228`; `quartic_two_channel_defeat_witness` for $\frac{1}{4} < \frac{59}{228} < \frac{3}{10} < \frac{31}{100}$):**
  $$\frac{1}{4} < \frac{59}{228} < \frac{3}{10} < \frac{31}{100} \le c_4 \le \frac{3077500}{8630697}.$$
- **All 11 certified finite-degree upper bounds (`SendovGap/MillerRefutation.lean`):**
  - $n = 4$: $c_4 \le \frac{3077500}{8630697}$ (`miller_upper_n4`)
  - $n = 5$: $c_5 \le \frac{318000}{999799} < \frac{1}{3}$ (`miller_upper_n5`)
  - $n = 6$: $c_6 \le \frac{96250}{262461}$ (`miller_upper_n6`)
  - $n = 8$: $c_8 \le \frac{213125}{621072}$ (`miller_upper_n8`)
  - $n = 11$: $c_{11} \le \frac{1056975}{3253639} < \frac{1}{3}$ (`miller_upper_n11`)
  - $n = 12$ (real): $c_{12} \le \frac{690425}{2092479} < \frac{1}{3}$ (`miller_upper_n12`)
  - $n = 12$ (nonreal complex polynomial witness, constructed internally in $\mathbb{Q}[i][z]$): $c_{12} \le \frac{16496}{43395}$ with $\exists k,\, \operatorname{Im}(p_k) \ne 0$ (`miller_nonconj_qi_n12`)
  - $n = 15$: $c_{15} \le \frac{7150}{22899} < \frac{1}{3}$ (`miller_upper_n15`)
  - $n = 20$: $c_{20} \le \frac{835000}{2749359} < \frac{1}{3}$ (`miller_upper_n20`)
  - $n = 25$: $c_{25} \le \frac{27086}{92391} < \frac{3}{10}$ (`miller_upper_n25`)
  - $n = 30$: $c_{30} \le \frac{7600}{26477} < \frac{3}{10}$ (`miller_upper_n30`)
- **Unconditional separation (`unconditional_separation_c30_lt_3_10_lt_31_100_le_c4`):**
  $$c_{30} \le \frac{7600}{26477} < \frac{27086}{92391} < \frac{3}{10} < \frac{31}{100} \le c_4.$$

---

## Proof-Engineering Notes

- **Algebraic clarification in `rpow_three_halves_secant_le`:** Formalizing the degree-4 Polar secant majorant in the Lean 4 kernel established the exact nonnegativity identity $A^3 - \frac{3}{2} A \delta + \frac{\delta^2}{2 A} = \frac{A}{2}(A^2 - \delta) + \frac{(A^2 - \delta)^2}{2 A} \ge 0$ and the exact square difference $\left(A^3 - \frac{3}{2} A \delta + \frac{\delta^2}{2 A}\right)^2 - (A^2 - \delta)^3 = \left(\frac{\delta (A^2 - \delta)}{2 A}\right)^2 \ge 0$.
- **Zero-GCD pure-kernel arithmetic:** Both the quartic Bernstein engine (`SPoly` in `QuarticCert.lean`) and the Marden–Schur–Cohn integer/Gaussian-integer witness checkers (`MillerCert.lean`, using exact Bareiss division by prior leading coefficients) avoid `Int.gcd` / `Rat.normalize` so every certificate evaluates inside the Lean 4 kernel via `decide`.

---

## Reproducing the Verification

From `lean/`:

```sh
lake build SendovGap SendovGap.Verify SendovGap.Sanity Challenge Solution
```
