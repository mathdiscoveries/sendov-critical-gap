# `SendovGap` — Pure-Kernel Lean 4 Formalization of Quantitative Sendov Critical-Gap Bounds

**Provenance:** Generated and checked by AI systems.  
**Review Status:** No human mathematician has yet refereed the proof.  
**Toolchain:** Lean `v4.35.0` + Mathlib (`v4.35.0`), strictly pure kernel (`allow_native_decide: false`).  
**Canonical Claim Ledger & Barriers:** `SendovGap/fidelity.json` and `SendovGap/BARRIERS.md`.

---

## Prior-Work Attribution Fence

- **Classical Sendov & Qualitative Milestones (no claim made here):** Sendov's conjecture was posed in 1958. Foundational low-degree, boundary, and asymptotic results were proved by Rubinstein (1968), Goodman–Rahman–Ratti (1969), Schmeisser (1969), Borcea (1996), and Tao (2022, sufficiently large $n$). Qualitative Sendov's conjecture ($r_n(a) \le 1$) and the qualitative Phelps–Rodriguez conjecture ($r_n(a) < 1$ on $a \in [0, 1)$, and at $a = 1$ an individual polynomial $p \in S_n(1)$ attains $d(p, 1) = 1$ iff $p(z) = \lambda(z^n - 1)$, matching the extremal radius $r_n(1) = 1$) were proved in August 2026 by Lech Mazur (ProofAtlas) and digested and formalized in Lean 4 by Terence Tao (`teorth/sendov`, Aug–Oct 2026). This library builds strictly on the quantitative critical-gap problem $c_n$ rather than qualitative Sendov.
- **Borcea 2-Variance Theorem (Oct 2026):** Bouthat & Fallat (`arXiv:2610.12499v1`, Theorem 1.1) and Zhang (`arXiv:2610.02035v1`, Theorem 1.2) proved Borcea's 2-variance inequality $d(p, a) \le \sigma_2(p)$ for all $n \ge 2$ (`33,671`–`178,274` directed-integer boxes; `532`–`12,604` boxes at $n = 4$). Here `borcea_two_variance_implies_inv_n` formalizes the 3-line deduction of $c_n \ge 1/n$ from that inequality taken as an **explicit parameter** `hBorcea` (zero custom axioms; constructively witnessed at $n = 2$ in `SendovGap/Sanity.lean`), while `borcea_two_variance_cannot_exceed_inv_n` proves that the Borcea 2-variance bound cannot exceed $1/n$ for any $n \ge 3$, witnessed by the explicit closed-disk root family `borceaCapRoots n a`.
- **Michael J. Miller's Quantitative Program (2004, 2005, 2025) & Rahman (1972):** Rahman (1972, Theorem 2) proved the exact cubic Sendov radius, and here `cubic_sendov_gap_exact` independently proves complex $c_3 = 1/3$ by combining the polar sum-of-squares admissibility lower bound (`cubic_sendov_gap_one_third`) with the matching upper bound from the explicit extremal family `cubicSharpPoly` as $a \to 1^-$ (`cubic_sendov_gap_le_one_third`). Miller (`arXiv:math/0312130v2`, 2004) proved $c_3 \ge 1/3$ (Theorem 2) and conjectured $c_n \ge 3/10$ for all $n \ge 2$, which `refute_miller_2004_three_tenths` disproves unconditionally inside the Lean 4 kernel. Miller (2005, *Trans. Amer. Math. Soc.*) proved an asymptotic $a \to 1^-$ boundary expansion implying $c_4 \le 1/3$ and $c_5 \le 3/10$. Miller (`arXiv:2506.12951v2`, Sept 2025; *J. Math. Anal. Appl.* 568(1), 2027) proved $c_2 = 1/2$, $c_3 = 1/3$, and real-quartic $c = 1/3$ (Theorems 3 and 5), posed the uniform positivity conjecture ($\inf_{n \ge 2} c_n > 0$), and reported floating-point searches (`Tables 1–10`) without certified finite-degree disproofs.

---

## Coverage Summary (Claim Counts with Denominators)

- **Companion paper numbered claims (`30` total):** **28 of 30** proved in full, `C28` given Borcea's 2-variance bound (`hBorcea`) and `C30` (`c_4 ≤ 1/3`) cited from Miller (2005). The `29` claims other than `C30` are formalized across **46** theorem targets selected in `comparator.json` against `Challenge.lean` (`0` definition targets in `comparator.json`; the `26` shared specification definitions in `Challenge.lean` and `SendovGap/Defs.lean` are covered separately by local specification checks and `SendovGap/Sanity.lean`; completed local verification is recorded in `SendovGap/receipt.json` while independent Palomar Comparator replay is pending submission). No claim rests on a computation outside Lean:
  - **Main results:** **10 of 10** proved unconditionally in pure-kernel Lean 4 and selected for Palomar comparison (including numbered `C03` / `thm:quartic`, proving `31/100 ≤ c_4 ≤ 3077500/8630697` via `quartic_sendov_gap_31_100`, `miller_upper_n4`, and `quartic_two_sided_sandwich`).
  - **Tracked abstract claims (`8` total):** `C01`, `C03`, `C06`, `C08`, `C11`, `C13`, `C27` proved in full in pure-kernel Lean 4 and selected for Palomar comparison, with `C03` as numbered (`31/100 ≤ c_4 ≤ 3077500/8630697`, by `quartic_sendov_gap_31_100`, `miller_upper_n4`, `quartic_two_sided_sandwich`). The eighth, `C30`, is the sharper upper endpoint `1/3` of the abstract's quartic interval `[31/100, 1/3]`. It is cited from Miller's (2005) external boundary expansion (`external_literature_not_in_mathlib`) and has no Lean statement.
  - **Supporting statements (`20` total):** **18 of 20** proved in full in pure-kernel Lean 4, `C28` given Borcea's 2-variance bound and `C30` cited from Miller (2005). The `19` formalized statements are all selected for Palomar comparison (`18` unconditional, including derived corollaries `C04`, `C05`, `C06` alongside `C14` admissible-constant `EReal` characterization, `C22` degree-4 scalar polar sharpness at `1/6`, `C24` Borcea-independent multi-degree Two-Channel bounds `c_4 ≥ 11/50` and `c_n ≥ 1/n` for `5 ≤ n ≤ 20` in `CompanionTwoChannel.lean`, `C26` one-way constructive boundary feasibility of the scalar two-channel relaxation setting `|Jt| = |μ| = 1` for `n ≥ 4` and `twoChannelBdryThreshold n < c ≤ 1`, and `C29` quarter-window bound `1 - 1/(3n)` in `SendovGap/Supporting.lean`; `1` conditional on explicit external parameter `hBorcea` in `C28` `borcea_two_variance_implies_inv_n` with zero custom axioms, documented in `SendovGap/BARRIERS.md`).
- **Open conjectures (not proved):** Exact complex quartic value $c_4 = 1/3$ (currently placed in $[31/100, 3077500/8630697]$ in Lean, and $[31/100, 1/3]$ with Miller 2005's asymptotic expansion) and the exact $c_n$ for $n \ge 5$ remain open. Miller's uniform Conjecture 1 ($\inf_{n \ge 2} c_n > 0$) is not proved here. A December 2026 preprint by J. A. Borrego-Morell (`arXiv:2612.11434v2`) claims a proof without an explicit constant; we have not checked its proof.

---

## Verification Receipt & Kernel Audit

The **`46`-theorem / `701`-queried-declaration (`28 of 30` claims in full, `C28` given Borcea's 2-variance bound, `C30` cited)** pure-kernel package is verified and recorded in `SendovGap/receipt.json` (`status: PASS`, `allow_native_decide: false`, `declarations_verified: 701`, `axioms_stdout_sha256` `8115e6e99012fc1ef60e077e1bcedc028adb8ec7a334a5e8e61d7a4669251df0`, and `per_file_sha256` covering the `18` receipt-tracked `.lean` files) together with `SendovGap/fidelity.json` (which records the matching `sources_sha256`, `axioms_stdout_sha256`, claim ledger, and signoffs; standalone Palomar reader exports sanitize internal audit metadata and pin reader-copy file hashes in `READER_CHECKSUMS.json`, while full historical audit records are archived at `https://mathdiscoveries.org/results/sendov-critical-gap`). This includes the Borcea-independent `C24` pure-kernel engine and certificates (`110` merged cuts, `311` `goodBox` checks across all `17` degrees `4 ≤ n ≤ 20`):

- **Compiler trust:** `"allow_native_decide": false` (zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`)
- **Forbidden constructs:** `0` `sorry` in `Solution.lean` and the audited `SendovGap` implementation declarations (outside the `46` intentional `Challenge.lean` specification placeholders), `0` `admit`, `0` custom `axiom`, `0` `unsafe`, `0` `opaque`, `0` `implemented_by`, `0` `extern`
- **Explicit axiom queries in `SendovGap/Verify.lean`:** `701` explicitly queried declarations across `15` implementation modules (`18` receipt-hashed `.lean` files / `20` total `.lean` files; auto-generated structure projections such as `SendovGap.SPoly.den` and `SendovGap.CutSpec.pCert`, along with the separate `SendovGap/Sanity.lean` suite, lie outside this `701`-declaration query roster)
- **Sanity suite (`SendovGap/Sanity.lean`):** `90` public Sanity theorems (`26` affirmative + `26` negative definition tests covering all `26` `Challenge.lean` definitions, plus `38` kernel-bound hypothesis-satisfiability witnesses covering all `38` binder-bearing compared theorems; `8` compared theorems are 0-binder)
- **Palomar Comparator Interface (`Challenge.lean` / `Solution.lean` / `comparator.json`):** `comparator.json` selects `46` theorem targets and `0` definition targets for Palomar Comparator replay (pending submission; no standalone `lake comparator` transcript is shipped in this repository); the `26` shared specification definitions appear in `Challenge.lean` and `SendovGap/Defs.lean` and are covered separately by local specification checks and `SendovGap/Sanity.lean`.

---

## Module Structure & Verified Theorems (`20` `.lean` files, `26,867` lines total; `18` receipt-tracked library files, `26,284` lines)

| File | Lines | Verify.lean Queries | Contents & Headline Declarations |
|---|---:|---:|---|
| `SendovGap.lean` | `82` | — | Root module re-exporting all 15 implementation submodules. |
| `SendovGap/Defs.lean` | `174` | `26` | All 26 self-contained specification definitions matching `Challenge.lean` identically (`HasUnitDiskRoots`, `SatisfiesSendovGap`, `IsValidSendovGapConst`, `polarQuad`, `originQuad`, `originA`, `originB`, `nearestCritDist`, `sendovRadius`, `sendovGapConst`, `quarticScalarPolarJ3`, `polyRev`, `rootCentroid`, `rootTwoVarianceSq`, `twoChannelBdryThreshold`, `xiPol`, `xiOrig`, `xtGL`, `singleClusterPoly`, `sc2SingleCluster*`, `borceaOddOmega`, `borceaEvenOmega`, `borceaCapRoots`). |
| `SendovGap/Basic.lean` | `1,969` | `64` | `gauss_lucas_unit_disk`, `exists_roots_and_crit_tuples`, `satisfiesSendovGap_zero`, `satisfiesSendovGap_one`, universal Cohn `SC2` (`cohn_SC2_general`), Polar channel (`polar_channel_P_R`, `polar_channel_scalar_bound`), Origin channel (`origin_channel_exact` for `m ≥ 2` and `0 < a < R ≤ 1`, plus `origin_channel_tangent_elim`), `borcea_two_variance_implies_inv_n`, and rational / zero-GCD integer Bernstein engines. |
| `SendovGap/QuarticCert.lean` | `490` | `84` | Zero-GCD scaled-integer polynomial engine `SPoly`, `checkPolarSecantQ4`, `checkPolarOriginPiece`, `checkPolarGoldenPiece`, and all `12` pure-kernel `decide` certificates (`1` degree-`9` scalar-polar piece, `3` degree-`13` `polar_origin` pieces, and `8` degree-`12` `polar_golden` pieces; `384` Bernstein checks total) for `c_4 ≥ 31 / 100`. |
| `SendovGap/CubicAndQuartic.lean` | `3,014` | `72` | `cubic_polar_sos_identity`, `cubic_sendov_gap_one_third`, `cubic_sendov_gap_le_one_third`, `cubic_sendov_gap_exact`, `quartic_scalar_polar_sos_identity`, `quartic_P6_ge_89`, `quartic_sendov_gap_one_sixth`, `quartic_golden_identity`, `rpow_three_halves_secant_le`, `quartic_polar_secant_majorant`, `quartic_sendov_gap_31_100`, and `quartic_two_channel_defeat_witness`. |
| `SendovGap/MillerCert.lean` | `509` | `75` | Zero-GCD Bareiss-scaled real-integer (`List ℤ`) and Gaussian-integer (`List (ℤ × ℤ)`) Schur–Cohn & critical-point checkers (`checkRealWitness`, `checkQIWitness`) and pure-kernel `decide` certificates for all `11` witnesses (`n ∈ {4, 5, 6, 8, 11, 12, 15, 20, 25, 30}` plus `n = 12` nonreal `ℚ[i]`). |
| `SendovGap/MillerRefutation.lean` | `1,455` | `60` | Pure-kernel Marden–Schur–Cohn theorem (`schurCohn_step_open_disk`), soundness theorems, all `11` certified upper bounds (`miller_upper_n4`..`miller_upper_n30`, `miller_nonconj_qi_n12`), `refute_universal_one_third`, `refute_miller_2004_three_tenths`, `quartic_two_sided_sandwich`, and `unconditional_separation_c30_lt_3_10_lt_31_100_le_c4`. |
| `SendovGap/BoundaryAndWindows.lean` | `1,346` | `40` | `twoChannelBdryThreshold_at_3`, `twoChannelBdryThreshold_at_4`, `twoChannelBdryThreshold_lt_three_over_two_n`, `xiOrig_lt_xiPol_iff`, `polar_strictly_implies_gt_xtGL`, `sc2SingleClusterMargin_tendsto_slope`, `sc2_single_cluster_eliminates_below_one_third`, `center_window_inv_n`, `center_window_log`, `center_window_nat_log`, and `borcea_two_variance_cannot_exceed_inv_n`. |
| `SendovGap/Supporting.lean` | `1,436` | `8` | `nearestCritDist_le_iff`, `exists_hasUnitDiskRoots`, `sendovRadius_le_iff`, `isValidSendovGapConst_iff_le_sendovGapConst` (`C14`), `quartic_scalar_polar_sharp_one_sixth` (`C22`), `two_channel_boundary_feasible` (`C26`), `quarter_window_third_inv_n` (`C29`), and `isValidSendovGapConst_neg_two_mul`. |
| `SendovGap/PackedHorner.lean` | `827` | `44` | Pure-kernel Kronecker polynomial-identity engine (`poly_eq_of_eval_big`, `polyNorm1` algebra) and balanced-base homogeneous Horner positivity engine (`goodBox`, `goodBox_sound`, `checkBoxesCover`, `checkBoxesCover_sound`). |
| `SendovGap/CompanionAnalytic.lean` | `2,228` | `66` | All-degree (`n ≥ 4`) Borcea-independent Two-Channel reductions (`polar_cut_contradiction`, `origin_cut_contradiction`, `rpow_three_halves_add_le`, `intervalIntegral_mul_sq_le`, exact `lcmUpTo` integration) and assembly theorem `isValidSendovGapConst_of_cuts`. |
| `SendovGap/CompanionCertA.lean` | `1,938` | `63` | Pure-kernel `decide +kernel` Two-Channel certificates for degrees `n ∈ {4..11}` (`companion_valid_n4`..`companion_valid_n11`). |
| `SendovGap/CompanionCertB.lean` | `2,709` | `41` | Pure-kernel `decide +kernel` Two-Channel certificates for degrees `n ∈ {12..15}` (`companion_valid_n12`..`companion_valid_n15`). |
| `SendovGap/CompanionCertC.lean` | `3,537` | `35` | Pure-kernel `decide +kernel` Two-Channel certificates for degrees `n ∈ {16..18}` (`companion_valid_n16`..`companion_valid_n18`). |
| `SendovGap/CompanionCertD.lean` | `2,375` | `22` | Pure-kernel `decide +kernel` Two-Channel certificates for degrees `n ∈ {19, 20}` (`companion_valid_n19`, `companion_valid_n20`). |
| `SendovGap/CompanionTwoChannel.lean` | `61` | `1` | Top-level assembly theorem `companion_two_channel_bounds_4_to_20` (`C24`: `c_4 ≥ 11/50` and `c_n ≥ 1/n` for all `5 ≤ n ≤ 20`). |
| `SendovGap/Verify.lean` | `1,450` | — | `#check @...` and `#print axioms ...` on `701` explicitly queried declarations (auto-generated structure projections and `Sanity.lean` lie outside this query roster). |
| `SendovGap/Sanity.lean` | `684` | — | `90` public Sanity theorems (`26` affirmative + `26` negative definition tests + `38` hypothesis-satisfiability witnesses). |
| `Challenge.lean` | `568` | — | Self-contained Palomar Challenge specification (`26` definitions + `46` selected theorem targets with intentional `sorry` placeholders). |
| `Solution.lean` | `15` | — | Palomar Solution re-exporting `SendovGap`. |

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

- **Algebraic clarification in `rpow_three_halves_secant_le`:** Formalizing the degree-4 Polar secant majorant in the Lean 4 kernel established, for $A > 0$ and $0 \le \delta \le A^2$, the exact nonnegativity identity $A^3 - \frac{3}{2} A \delta + \frac{\delta^2}{2 A} = \frac{A}{2}(A^2 - \delta) + \frac{(A^2 - \delta)^2}{2 A} \ge 0$ and the exact square difference $\left(A^3 - \frac{3}{2} A \delta + \frac{\delta^2}{2 A}\right)^2 - (A^2 - \delta)^3 = \left(\frac{\delta (A^2 - \delta)}{2 A}\right)^2 \ge 0$.
- **Zero-GCD pure-kernel arithmetic:** Both the quartic Bernstein engine (`SPoly` in `QuarticCert.lean`) and the Marden–Schur–Cohn integer/Gaussian-integer witness checkers (`MillerCert.lean`, using exact Bareiss division by prior leading coefficients) avoid `Int.gcd` / `Rat.normalize` so every certificate evaluates inside the Lean 4 kernel via `decide`.

---

## Reproducing the Verification

From the package root:

```sh
lake build SendovGap SendovGap.Verify SendovGap.Sanity Challenge Solution
```
