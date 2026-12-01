# `SendovGap` — Pure-Kernel Lean 4 Formalization of Quantitative Sendov Critical-Gap Bounds

**Attribution:** Generated and checked by AI systems.  
**Review Status:** No human mathematician has yet refereed the proof.  
**Toolchain:** Lean `v4.35.0` + Mathlib (`v4.35.0`), strictly pure kernel (`allow_native_decide: false`).  
**Source Packages Formalized:**
- Pod 9 (`sendov-critical-gap`, commit `b3c1f5c8`): `docs/audacious/sendov-critical-gap/theoretician/m1-report.md`
- Shadow Wall-Breaker `AS10` (`as10-sendov-beyond-two-channel`, commit `68790532`): `docs/audacious/shadow/as10-sendov-beyond-two-channel/report.md`

---

## Prior-Work Attribution Fence

- **Classical Sendov & Qualitative Milestones (no claim made here):** Sendov's conjecture was posed in 1958, with foundational low-degree, boundary, and asymptotic milestones by Rubinstein (1968), Goodman–Rahman–Ratti (1969), Schmeisser (1969), Borcea (1996), and Tao (2022, sufficiently large $n$). Qualitative Sendov's conjecture ($r_n(a) \le 1$) and the qualitative Phelps–Rodriguez conjecture ($r_n(a) < 1$ on $a \in [0, 1)$, equality at $a = 1$ iff $p(z) = \lambda(z^n - 1)$) were proved in August 2026 by Lech Mazur (ProofAtlas) and digested and formalized in Lean 4 by Terence Tao (`teorth/sendov`, Aug–Oct 2026). This library builds strictly on the quantitative critical-gap problem $c_n$ rather than qualitative Sendov.
- **Borcea 2-Variance Theorem (Oct 2026):** Bouthat & Fallat (`arXiv:2610.12499`, Theorem 1.1) and Zhang (`arXiv:2610.02035`, Theorem 1.2) proved Borcea's 2-variance inequality $d(p, a) \le \sigma_2(p)$ for all $n \ge 2$ (`33,671`–`178,274` directed-integer boxes; `532`–`12,604` boxes at $n = 4$). Here `borcea_two_variance_implies_inv_n` formalizes the 3-line deduction of $c_n \ge 1/n$ from that inequality taken as an **explicit hypothesis** (zero custom axioms), while `borcea_two_variance_cannot_exceed_inv_n` proves that the Borcea 2-variance bound cannot exceed $1/n$ for any $n \ge 3$.
- **Michael J. Miller's Quantitative Program (2004, 2005, 2025) & Rahman (1972):** Miller (`arXiv:math/0312130v2`, 2004) conjectured $c_n \ge 3/10$ for all $n \ge 2$; Miller (2005, *Trans. Amer. Math. Soc.*) proved an asymptotic $a \to 1^-$ bound; Miller (`arXiv:2506.12951v2`, Sept 2025) posed Conjecture 1 ($\inf_{n \ge 2} c_n > 0$), proved $c_2 = 1/2$, $c_3 = 1/3$ (citing Rahman 1972), and real-quartic $c = 1/3$, and reported floating-point searches (`Tables 1–10`) without certified finite-degree disproofs. Here `cubic_sendov_gap_exact` proves complex $c_3 = 1/3$ directly from the Polar channel without citing Rahman (1972), and `refute_miller_2004_three_tenths` disproves Miller's 2004 conjecture $c_n \ge 3/10$ unconditionally inside the Lean 4 kernel.

---

## Coverage Summary (Claim Counts with Denominators)

- **`AS10` main theorems formalized in pure-kernel Lean 4 (`report.md`, `68790532`):** **7 of 7** (`100%`) `exact` in Lean 4 kernel (`AS10` Lemma 2.1, Theorem 1, Theorem 2, Theorem 3 [all 11 of 11 exact $\mathbb{Q}[i]$ witnesses], Theorem 4A, Theorem 4B, Theorem 4C).
- **Pod 9 proved components (`m1-report.md`, `b3c1f5c8`, `8` proved components):** **3 of 8** (`38%`) `exact` in Lean 4 kernel (§0 Borcea 2-variance 3-line deduction from explicit hypothesis, Lemma 1.1, Lemma 1.2 for $n \ge 3$) · **3 of 8** (`38%`) mixed / partial in Lean 4 kernel (Theorem 1A $c_4 \ge 1/6$ SOS in Lean, secondary $J_3$ sharpness written; Theorem 2B $c = 1/2$ window subsumed by `[0, 1/n]` in Lean, auxiliary $r_n(a) < 1 - 1/(4n)$ written; Theorem 4 closed-form ceiling `twoChannelBdryThreshold n < 3/(2n)`, slope-crossing equivalence `xiOrig n c < xiPol n c ↔ twoChannelBdryThreshold n < c`, and `n = 4` defeat witness `quartic_two_channel_defeat_witness` in Lean, with all-$n$ constructive feasibility of the raw Polar/Origin integrals and exponential interior collapse in written proof / `m1_verify.py`) · **2 of 8** (`25%`) `certificate_only` in Pod 9 `m1_verify.py` (Theorem 1B / Lemma 2.1 / Theorem 2A 290-box $4 \le n \le 20$ certificates, strictly superseded at $n = 4$ by `quartic_sendov_gap_31_100` and conditionally for all $n \ge 2$ by `borcea_two_variance_implies_inv_n`; Theorem 3 Prong 2 $n = 7, 9, 10$ witnesses and $n = 6, 9$ relaxation barriers, while $n = 6, 11$ upper bounds are superseded by `AS10` Theorem 3). Borcea's 2-variance theorem itself (`arXiv:2610.12499`, `arXiv:2610.02035`) is external prior work and is passed explicitly as a hypothesis rather than asserted as an axiom.
- **Open conjectures (not proved):** Sharp complex quartic value $c_4 = 1/3$ and Miller's uniform Conjecture 1 ($\inf_{n \ge 2} c_n > 0$) remain open.

---

## Verification Receipt & Kernel Audit

Checked via `tools/check_lean_top10.py -d . -t SendovGap -o SendovGap/receipt.json` (strictly without `-n`):

- **Gate status:** `"status": "PASS"` (`lean/SendovGap/receipt.json`)
- **Compiler trust:** `"allow_native_decide": false` (zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`)
- **Forbidden constructs:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `unsafe`, `0` `opaque`, `0` `implemented_by`, `0` `extern`
- **Build diagnostics:** `0` errors, `0` warnings across all 8 files (`9,782` lines total)
- **Public declarations verified in `SendovGap/Verify.lean`:** `418` of `418` public declarations across all 6 implementation modules (`Basic`: `74`, `QuarticCert`: `84`, `CubicAndQuartic`: `72`, `MillerCert`: `75`, `MillerRefutation`: `61`, `BoundaryAndWindows`: `52`)
- **Axioms used across all 418 declarations:** subset of `{propext, Classical.choice, Quot.sound}` only
- **`axioms_stdout_sha256`:** `9601a85dd777570bbd4202f7fe0109d39f9f6ea462c6dcc88d631ef91d55adcd`

---

## Module Structure & Verified Theorems

| File | Lines | Public Decls | Contents & Headline Declarations |
|---|---:|---:|---|
| `lean/SendovGap.lean` | `41` | — | Root module re-exporting all 6 submodules. |
| `lean/SendovGap/Basic.lean` | `2,040` | `74` | `HasUnitDiskRoots`, `SatisfiesSendovGap`, `IsValidSendovGapConst`, `gauss_lucas_unit_disk`, `exists_roots_and_crit_tuples`, `satisfiesSendovGap_zero`, `satisfiesSendovGap_one`, universal Cohn `SC2` (`cohn_SC2_general`), Polar channel (`polar_channel_P_R`, `polar_channel_scalar_bound`), all-$m$ Origin channel (`origin_channel_exact`, `origin_channel_tangent_elim`), `borcea_two_variance_implies_inv_n`, rational and zero-GCD integer Bernstein engines (`bernstein_nonneg_of_coeffs_nonneg`, `zPolyEval_pos_of_zBernsteinPosOn`, `zPolyEval_nonneg_of_zBernsteinNonnegOn`, `zPolyEval_of_div1mX_eq`). |
| `lean/SendovGap/QuarticCert.lean` | `485` | `84` | Zero-GCD scaled-integer polynomial engine `SPoly`, `checkPolarSecantQ4`, `checkPolarOriginPiece`, `checkPolarGoldenPiece`, and all `12` pure-kernel `decide` certificates (`q4_cert_piece1` through `q4_cert_piece12`, `384` Bernstein checks total) for `c_4 ≥ 31 / 100`. |
| `lean/SendovGap/CubicAndQuartic.lean` | `3,004` | `72` | **`AS10` Thm 1:** `cubic_polar_sos_identity`, `cubic_polar_bernstein_coeffs` (`[24, 18, 16]`), `cubic_sendov_gap_one_third`, `cubicSharpPoly_hasUnitDiskRoots`, `cubic_sharpness_at_999_1000` (`2779 / 8325`), `cubic_sendov_gap_exact`. **Pod 9 Thm 1A:** `quartic_scalar_polar_sos_identity`, `quartic_P6_ge_89`, `quartic_sendov_gap_one_sixth`. **`AS10` Lemma 2.1 & Thm 2:** `quartic_golden_identity`, `rpow_three_halves_secant_le`, `quartic_polar_secant_majorant`, `quartic_polar_secant_cert_sound`, `quartic_polar_origin_cert_sound`, `quartic_u_perturbation_bounds`, `quartic_polar_golden_cert_sound`, **`quartic_sendov_gap_31_100`**, and `quartic_two_channel_defeat_witness` at `(99999/100000, 999999/1000000)`. |
| `lean/SendovGap/MillerCert.lean` | `504` | `75` | Zero-GCD Bareiss-scaled real-integer (`List ℤ`) and Gaussian-integer (`List (ℤ × ℤ)`) Schur–Cohn & critical-point checkers (`checkRealWitness`, `checkQIWitness`) and pure-kernel `decide` certificates for all `11` witnesses: `miller_cert_n4`, `n5`, `n6`, `n8`, `n11`, `n12`, `n15`, `n20`, `n25`, `n30`, plus `miller_cert_n12_qi` and `miller_cert_n12_qi_nonreal`. |
| `lean/SendovGap/MillerRefutation.lean` | `1,452` | `61` | Pure-kernel Marden–Schur–Cohn theorem (`poly_exists_root_of_sphere_bound` via `Complex.norm_le_of_forall_mem_frontier_norm_le`, `schurCohn_step_open_disk` via `isPreconnected_Icc`), soundness theorems (`zSchurCohnCheck_sound`, `realWitness_upper_bound`, `ziSchurCohnCheck_sound`, `qiWitness_upper_bound`), all `11` certified upper bounds (`miller_upper_n4`..`miller_upper_n30`, `miller_nonconj_qi_n12`), **`refute_universal_one_third`**, **`refute_miller_2004_three_tenths`**, **`quartic_two_sided_sandwich`**, and **`unconditional_separation_c30_lt_3_10_lt_31_100_le_c4`**. |
| `lean/SendovGap/BoundaryAndWindows.lean` | `1,397` | `52` | **Pod 9 Thm 4:** `twoChannelBdryThreshold`, `twoChannelBdryThreshold_at_3` (`1 / 3`), `twoChannelBdryThreshold_at_4` (`59 / 228`), `twoChannelBdryThreshold_lt_three_over_two_n`, `xiOrig_lt_xiPol_iff`. **`AS10` Thm 4A:** `gauss_lucas_x_tilde_lower_bound`, `polarQuad_at_xtGL_lt_one`, `polar_strictly_implies_gt_xtGL`, `sc2SingleClusterMargin_nonneg_of_unit_disk`, `sc2SingleClusterMargin_tendsto_slope` (exact slope `(3c - 1)n`), `sc2_single_cluster_eliminates_below_one_third`, `sc2_single_cluster_feasible_above_one_third`. **`AS10` Thm 4B:** `quadratic_sendov_gap_half`, `center_window_inv_n` (`[0, 1 / n]` for all `n ≥ 2`), `center_window_log` and `center_window_nat_log` (`[0, ⌊log₃(n / 2)⌋ / (2n)]` for all `n ≥ 6`). **`AS10` Thm 4C:** `borceaCapPoly_hasUnitDiskRoots`, `borceaCapRoots_centroid_zero`, `borceaCapRoots_twoVarianceSq` (`1 - (1 - a^2) / n`), `borcea_two_variance_cannot_exceed_inv_n` (all `n ≥ 3`). |
| `lean/SendovGap/Verify.lean` | `859` | — | `#check @...` and `#print axioms ...` on all `418` public declarations. |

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
  - $n = 12$ (non-conjugate nonreal $\mathbb{Q}[i][z]$): $c_{12} \le \frac{16496}{43395}$ with $\exists k,\, \operatorname{Im}(p_k) \ne 0$ (`miller_nonconj_qi_n12`)
  - $n = 15$: $c_{15} \le \frac{7150}{22899} < \frac{1}{3}$ (`miller_upper_n15`)
  - $n = 20$: $c_{20} \le \frac{835000}{2749359} < \frac{1}{3}$ (`miller_upper_n20`)
  - $n = 25$: $c_{25} \le \frac{27086}{92391} < \frac{3}{10}$ (`miller_upper_n25`)
  - $n = 30$: $c_{30} \le \frac{7600}{26477} < \frac{3}{10}$ (`miller_upper_n30`)
- **Unconditional separation (`unconditional_separation_c30_lt_3_10_lt_31_100_le_c4`):**
  $$c_{30} \le \frac{7600}{26477} < \frac{27086}{92391} < \frac{3}{10} < \frac{31}{100} \le c_4.$$

---

## Proof-Engineering Notes

- **Algebraic clarification in `AS10` Lemma 2.1(3):** Formalizing `rpow_three_halves_secant_le` in the Lean 4 kernel surfaced two harmless algebraic typos in the prose proof of `AS10` Lemma 2.1(3): the exact nonnegativity identity is
  $$A^3 - \frac{3}{2} A \delta + \frac{\delta^2}{2 A} = \frac{A}{2}(A^2 - \delta) + \frac{(A^2 - \delta)^2}{2 A} \ge 0$$
  (without an extra $+ A^4$ term), and the squared difference is an exact square,
  $$\left(A^3 - \frac{3}{2} A \delta + \frac{\delta^2}{2 A}\right)^2 - (A^2 - \delta)^3 = \left(\frac{\delta (A^2 - \delta)}{2 A}\right)^2 \ge 0.$$
  The stated secant inequality holds unconditionally.
- **Zero-GCD pure-kernel arithmetic:** Both the quartic Bernstein engine (`SPoly` in `QuarticCert.lean`) and the Marden–Schur–Cohn integer/Gaussian-integer witness checkers (`MillerCert.lean`, using exact Bareiss division by prior leading coefficients) avoid `Int.gcd` / `Rat.normalize` so every certificate evaluates quickly inside the Lean 4 kernel via `decide`.

---

## Reproducing the Verification

From `lean/`:

```sh
LEAN_NUM_THREADS=2 nice -n 15 lake build SendovGap SendovGap.Verify
LEAN_NUM_THREADS=2 nice -n 15 python3 ../tools/check_lean_top10.py -d . -t SendovGap -o SendovGap/receipt.json
```
