# Canonical Claim Ledger (`sendov-critical-gap` / `SendovGap`)

Exact scope of all mathematical statements formalized and Palomar-Comparator-checked in pure-kernel Lean 4 (`SendovGap`, `45` compared theorems and `26` definitions in `Challenge.lean` / `comparator.json`, covering `28` of `29` numbered claims of the companion paper — all `13` of `13` main results, all `8` of `8` abstract claims, and `15` of `16` supporting statements) together with the single external compute barrier outside the Lean kernel (`E1` / Paper `C24`, documented in `SendovGap/BARRIERS.md`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Notation and Core Definitions (`Challenge.lean`, 26 Definitions)

- **Closed-unit-disk polynomial class (`HasUnitDiskRoots p n a`):** A monic complex polynomial `p : Polynomial ℂ` of degree `p.natDegree = n` with `n ≥ 2`, a distinguished real root `a ∈ [0, 1]` (`p.IsRoot (a : ℂ)`), and all complex roots in the closed unit disk (`∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1`), written `p ∈ S_n(a)`.
- **Critical-point proximity (`SatisfiesSendovGap p a R`):** There exists a critical point `ζ : ℂ` with `p.derivative.IsRoot ζ` and `‖ζ - (a : ℂ)‖ ≤ R`.
- **Admissible quadratic critical-gap constant (`IsValidSendovGapConst n c`):** For every `p : Polynomial ℂ` and `a : ℝ` with `HasUnitDiskRoots p n a`, `SatisfiesSendovGap p a (1 - c * a * (1 - a))`.
- **Extremal quantities (`nearestCritDist`, `sendovRadius`, `sendovGapConst`):**
  - `nearestCritDist p a := sInf { r : ℝ | ∃ ζ : ℂ, p.derivative.IsRoot ζ ∧ r = ‖ζ - (a : ℂ)‖ }` (`d(p, a)`).
  - `sendovRadius n a := sSup { r : ℝ | ∃ p : Polynomial ℂ, HasUnitDiskRoots p n a ∧ r = nearestCritDist p a }` (`r_n(a)`).
  - `sendovGapConst n := sInf { x : EReal | ∃ a : ℝ, 0 < a ∧ a < 1 ∧ x = (((1 - sendovRadius n a) / (a * (1 - a)) : ℝ) : EReal) }` (`c_n` in `EReal`, allowing `c_n = ⊥`).
- **Polar and Origin channel quadratics and coefficients (`polarQuad`, `originQuad`, `originA`, `originB`, `quarticScalarPolarJ3`, `xtGL`):**
  - `polarQuad a R xt t := a^2 + 2 * a * ((1 - a^2) / R) * xt * t + ((1 - a^2) / R)^2 * t^2` (`P_R(t, xt)` with `s_1 = (1 - a^2) / R`).
  - `originQuad a R xt t := 1 - 2 * (a / R) * xt * t + (a / R)^2 * t^2` (`Q̃(t, xt)`).
  - `originA n a := ((n - 1 : ℕ) : ℝ) * a^2 + 1` and `originB n a R := a * ((n : ℝ) * R - ((n - 1 : ℕ) : ℝ) / R)`.
  - `quarticScalarPolarJ3 a R := ((a * R + (1 - a^2))^4 - (a * R)^4) / (4 * R^3 * (1 - a^2))` (`J_3(a; R)`).
  - `xtGL a R := (R^2 + a^2 - 1) / (2 * a * R)` (Gauss–Lucas scalar half-plane lower bound).
- **Conjugate reciprocal (`polyRev d p`):** `∑ k ∈ Finset.range (d + 1), C (conj (p.coeff (d - k))) * X^k`.
- **Root centroid and 2-variance (`rootCentroid`, `rootTwoVarianceSq`):** For `z : Fin n → ℂ`, `rootCentroid z := (1 / n) * ∑ k : Fin n, z k` and `rootTwoVarianceSq z := (1 / n) * (∑ k : Fin n, ‖z k‖^2) - ‖rootCentroid z‖^2` (`σ_2(z)^2`).
- **Two-channel boundary slopes and threshold (`twoChannelBdryThreshold`, `xiPol`, `xiOrig`):**
  - `twoChannelBdryThreshold n := ((n - 2) * (9 * n^2 - 28 * n + 27)) / (6 * n * (n^3 - 4 * n^2 + 6 * n - 5))` (`c_n^{2ch,bdry}`).
  - `xiPol n c := c + (n - 5) / 6` and `xiOrig n c := ((2 * n - 3 - n^2 * c) * (n - 1) * (n - 3)) / (n * (3 * n - 5))`.
- **Single-cluster boundary polynomial and Cohn `SC2` margin (`singleClusterPoly`, `sc2SingleClusterQ0`, `sc2SingleClusterQp0`, `sc2SingleClusterE1`, `sc2SingleClusterMargin`):**
  - `singleClusterPoly n a R := (X + C ((R - a : ℝ) : ℂ))^n - C ((R^n : ℝ) : ℂ)`.
  - Setting `a = 1 - ε`, `R = 1 - c * a * ε`, `α = R - a`: `sc2SingleClusterQ0 n c ε := (R^n - α^n) / a`, `sc2SingleClusterQp0 n c ε := (sc2SingleClusterQ0 n c ε - n * α^(n - 1)) / a`, `sc2SingleClusterE1 n c ε := -a - n * α`, and `sc2SingleClusterMargin n c ε := (1 - (sc2SingleClusterQ0 n c ε)^2) - |sc2SingleClusterQp0 n c ε + sc2SingleClusterE1 n c ε * sc2SingleClusterQ0 n c ε|` (`M_n(c, ε)`).
- **Borcea 2-variance cap root family (`borceaOddOmega`, `borceaEvenOmega`, `borceaCapRoots`):**
  - `borceaOddOmega a := ⟨-a / 2, Real.sqrt (4 - a^2) / 2⟩` and `borceaEvenOmega a := ⟨(1 - a) / 2, Real.sqrt (4 - (1 - a)^2) / 2⟩`.
  - `borceaCapRoots n a : Fin n → ℂ` lists `a` at index `0`, `borceaOddOmega a` and its conjugate at indices `1, 2` with alternating `1, -1` for odd `n`, and `-1`, `borceaEvenOmega a`, its conjugate at indices `1, 2, 3` with alternating `1, -1` for even `n`.

---

## Pure-Kernel Lean 4 Compared Theorems (`45` of `45` in `Challenge.lean` and `comparator.json`)

### Group 1: Foundational Disk Bounds, Endpoints, Cubic Exactness, & Complex Quartic Lower Bounds (`T01`–`T08`)

- **T01 (`gauss_lucas_unit_disk`, Foundational):** For every `p : Polynomial ℂ`, `n : ℕ`, `a : ℝ` with `HasUnitDiskRoots p n a`, every critical point `w : ℂ` (`p.derivative.IsRoot w`) lies in the closed unit disk: `‖w‖ ≤ 1`.
- **T02 (`satisfiesSendovGap_zero`, Endpoint `a = 0`):** For every `n : ℕ` and `p : Polynomial ℂ` with `HasUnitDiskRoots p n 0`, `SatisfiesSendovGap p 0 1` holds (some critical point lies within distance `1` of `0`).
- **T03 (`satisfiesSendovGap_one`, Endpoint `a = 1`, Rubinstein 1968):** For every `n : ℕ` and `p : Polynomial ℂ` with `HasUnitDiskRoots p n 1`, `SatisfiesSendovGap p 1 1` holds (some critical point lies within distance `1` of `1`).
- **T04 (`cubic_sendov_gap_one_third`, Component of Paper `C01`):** For complex cubics (`n = 3`), `1 / 3` is an admissible critical-gap constant: `IsValidSendovGapConst 3 (1 / 3)`.
- **T05 (`cubic_sendov_gap_le_one_third`, Component of Paper `C01`):** Every real constant `c` satisfying `IsValidSendovGapConst 3 c` obeys `c ≤ 1 / 3`.
- **T06 (`cubic_sendov_gap_exact`, Main Paper `C01` / `thm:cubic`, Abstract):** The supremum of the real constants admissible for degree `3` equals `1 / 3`: `sSup { c : ℝ | IsValidSendovGapConst 3 c } = 1 / 3`.
- **T07 (`quartic_sendov_gap_one_sixth`, Main Paper `C02` / `thm:sos`):** The constant `1 / 6` is admissible for degree `4` (`IsValidSendovGapConst 4 (1 / 6)`), proved via a computer-free quartic scalar polar sum-of-squares identity.
- **T08 (`quartic_sendov_gap_31_100`, Lower Half of Main Paper `C03` / `thm:quartic`, Abstract):** The constant `31 / 100` is unconditionally admissible for complex degree `4` (`IsValidSendovGapConst 4 (31 / 100)`).

### Group 2: Certified `ℚ[i]` Witness Upper Bounds, Refutations, Quartic Sandwich, & Separation (`T09`–`T23`)

- **T09 (`miller_upper_n4`, Table 2 Witness `n = 4` / Upper Half of Paper `C03`):** Every real constant `c` satisfying `IsValidSendovGapConst 4 c` obeys `c ≤ 3077500 / 8630697`.
- **T10 (`miller_upper_n5`, Table 2 Witness `n = 5`):** Every real constant `c` satisfying `IsValidSendovGapConst 5 c` obeys `c ≤ 318000 / 999799`.
- **T11 (`miller_upper_n6`, Table 2 Witness `n = 6`):** Every real constant `c` satisfying `IsValidSendovGapConst 6 c` obeys `c ≤ 96250 / 262461`.
- **T12 (`miller_upper_n8`, Table 2 Witness `n = 8`):** Every real constant `c` satisfying `IsValidSendovGapConst 8 c` obeys `c ≤ 213125 / 621072`.
- **T13 (`miller_upper_n11`, Table 2 Witness `n = 11`):** Every real constant `c` satisfying `IsValidSendovGapConst 11 c` obeys `c ≤ 1056975 / 3253639`.
- **T14 (`miller_upper_n12`, Table 2 Witness `n = 12`):** Every real constant `c` satisfying `IsValidSendovGapConst 12 c` obeys `c ≤ 690425 / 2092479`.
- **T15 (`miller_upper_n15`, Table 2 Witness `n = 15`):** Every real constant `c` satisfying `IsValidSendovGapConst 15 c` obeys `c ≤ 7150 / 22899`.
- **T16 (`miller_upper_n20`, Table 2 Witness `n = 20`):** Every real constant `c` satisfying `IsValidSendovGapConst 20 c` obeys `c ≤ 835000 / 2749359`.
- **T17 (`miller_upper_n25`, Table 2 Witness `n = 25`):** Every real constant `c` satisfying `IsValidSendovGapConst 25 c` obeys `c ≤ 27086 / 92391`.
- **T18 (`miller_upper_n30`, Table 2 Witness `n = 30`):** Every real constant `c` satisfying `IsValidSendovGapConst 30 c` obeys `c ≤ 7600 / 26477`.
- **T19 (`miller_nonconj_qi_n12`, Main Paper `C07` / `thm:nonreal`):** There exists a monic complex polynomial `p` satisfying `HasUnitDiskRoots p 12 (789 / 800)` (all zeros in the closed unit disk and a zero at `a = 789 / 800`) such that some coefficient of `p` has nonzero imaginary part (`∃ k : ℕ, (p.coeff k).im ≠ 0`), every critical point `ζ` of `p` satisfies `198969 / 200000 ≤ ‖ζ - (789 / 800 : ℂ)‖`, and every real constant `c` admissible for degree `12` satisfies `c ≤ 16496 / 43395`.
- **T20 (`refute_universal_one_third`, Main Paper `C04` / `thm:onethird`):** It is not true that `1 / 3` is admissible for every degree `n ≥ 3`: `¬ (∀ n ≥ 3, IsValidSendovGapConst n (1 / 3))`.
- **T21 (`refute_miller_2004_three_tenths`, Main Paper `C05` / `thm:miller2004`, Abstract):** It is not true that `3 / 10` is admissible for every degree `n ≥ 2`: `¬ (∀ n ≥ 2, IsValidSendovGapConst n (3 / 10))`.
- **T22 (`quartic_two_sided_sandwich`, Main Paper `C03` / `thm:quartic`, Abstract):** `31 / 100` is admissible for degree `4` (`IsValidSendovGapConst 4 (31 / 100)`), and every real constant `c` admissible for degree `4` satisfies `c ≤ 3077500 / 8630697`.
- **T23 (`unconditional_separation_c30_lt_3_10_lt_31_100_le_c4`, Main Paper `C06` / `thm:separation`, Abstract):** Every real constant admissible for degree `30` is at most `7600 / 26477`, every real constant admissible for degree `25` is at most `27086 / 92391`, `7600 / 26477 < 27086 / 92391 < 3 / 10 < 31 / 100` over `ℝ`, and `31 / 100` is admissible for degree `4`.

### Group 3: All-Degree Center Windows & Structural Barriers (`T24`–`T31`)

- **T24 (`center_window_inv_n`, Main Paper `C12` / `thm:window`):** For every `n ≥ 2`, `p : Polynomial ℂ`, and `a : ℝ` with `HasUnitDiskRoots p n a` and `a ≤ 1 / n`, `SatisfiesSendovGap p a (1 - (1 / 2) * a * (1 - a))` holds.
- **T25 (`center_window_log`, Explicit-`k` Form of Main Paper `C13` / `thm:logwindow`, Abstract):** For every `n ≥ 6`, integer `k ≥ 1` with `2 * 3^k ≤ n`, `p : Polynomial ℂ`, and `a : ℝ` with `HasUnitDiskRoots p n a` and `a ≤ k / (2 * n)`, `SatisfiesSendovGap p a (1 - (1 / 2) * a * (1 - a))` holds.
- **T26 (`center_window_nat_log`, Main Paper `C13` / `thm:logwindow`, Abstract):** For every `n ≥ 6`, `p : Polynomial ℂ`, and `a : ℝ` with `HasUnitDiskRoots p n a` and `a ≤ Nat.log 3 (n / 2) / (2 * n)` (where `n / 2` is natural floor division, so `Nat.log 3 (n / 2) = ⌊log_3 ⌊n / 2⌋⌋`), `SatisfiesSendovGap p a (1 - (1 / 2) * a * (1 - a))` holds.
- **T27 (`twoChannelBdryThreshold_lt_three_over_two_n`, Main Paper `C08` / `thm:twoch`, Abstract):** For every integer `n ≥ 3`, the two-channel boundary threshold satisfies `twoChannelBdryThreshold n < 3 / (2 * n)`.
- **T28 (`polar_strictly_implies_gt_xtGL`, Main Paper `C09` / `thm:gl`):** For every integer `m ≥ 1` and reals `0 < a < 1`, `R > 0`, and `xt` satisfying `-1 ≤ xtGL a R`, `-1 ≤ xt`, and `1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t)^(m / 2)`, we have `xtGL a R < xt`.
- **T29 (`sc2SingleClusterMargin_tendsto_slope`, Main Paper `C10` / `thm:sc2`):** For every integer `n ≥ 4` and real `c < 1 / 2`, the normalized Cohn `SC2` single-cluster margin `sc2SingleClusterMargin n c ε / ε` tends to `(3 * c - 1) * n` as `ε → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`).
- **T30 (`sc2_single_cluster_eliminates_below_one_third`, Supporting Paper `C27` / `cor:sc2`, Abstract):** For every integer `n ≥ 4` and real `c < 1 / 3`, there exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀)`, `singleClusterPoly n (1 - ε) (1 - c * (1 - ε) * ε)` does not satisfy `HasUnitDiskRoots ... n (1 - ε)`.
- **T31 (`borcea_two_variance_cannot_exceed_inv_n`, Main Paper `C11` / `thm:borceacap`, Abstract):** For every integer `n ≥ 3` and real `c > 1 / n`, there exists `a ∈ (0, 1)` such that `1 - c * a * (1 - a) < Real.sqrt (rootTwoVarianceSq (borceaCapRoots n a))`.

### Group 4: Supporting Channel, Cohn, Quartic, Schur–Cohn, Boundary, Variance, & Window Propositions (`T32`–`T45`)

- **T32 (`polar_channel_P_R`, Supporting Paper `C15` / `lem:polar`):** For `m ≥ 1`, `0 < a < 1`, `R > 0`, and root/critical-point tuples `z, w : Fin m → ℂ` with `p = (X - a) * ∏ k, (X - z k)`, `p' = (m + 1) * ∏ j, (X - w j)`, `‖z k‖ ≤ 1`, and `R ≤ ‖w j - a‖`, setting `qt j := R / (a - w j)` and `xt := (1 / m) * ∑ j, (qt j).re` gives `1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t)^(m / 2)`.
- **T33 (`origin_channel_exact`, Supporting Paper `C16` / `lem:origin`):** For `m ≥ 2`, `0 < a < R ≤ 1`, and root/critical-point tuples `z, w : Fin m → ℂ` as in `T32`, setting `qt j := R / (a - w j)`, `mu := (1 / m) * ∑ j, qt j`, `xt := mu.re`, `Jt := (∏ j, qt j) * (∏ k, z k)`, and `WR := originA (m + 1) a - originB (m + 1) a R * mu` gives `(m + 1) * R^m ≤ ‖Jt‖ * ‖WR‖ + (a * (m + 1) / m) * (1 - ‖Jt‖^2) + (m + 1) * m * R^m * (a / R)^2 * ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t)^((m - 1) / 2)`.
- **T34 (`origin_channel_tangent_elim`, Supporting Paper `C17` / `lem:tangent`):** For reals `A, B, xt, yt, P, cJ` with `xt^2 + yt^2 ≤ 1`, `0 ≤ P ≤ 1`, `0 ≤ A`, `0 ≤ B`, `0 < A - B`, `0 ≤ cJ`, and `2 * cJ ≤ A - B`, `P * Real.sqrt ((A - B * xt)^2 + (B * yt)^2) + cJ * (1 - P^2) ≤ (A - B) + A * B * (1 - xt) / (A - B)`.
- **T35 (`cohn_SC2_general`, Supporting Paper `C18` / `lem:sc2`):** For any `m : ℕ` and `z : Fin m → ℂ` with `‖z j‖ ≤ 1` for all `j`, `‖(∑ j, ∏ k ∈ Finset.univ.erase j, z k) - conj (∑ j, z j) * (∏ j, z j)‖ ≤ 1 - ‖∏ j, z j‖^2`.
- **T36 (`quartic_golden_identity`, Supporting Paper `C19` / `lem:golden`):** For any `a : ℝ`, `R > 0`, and `z, w : Fin 3 → ℂ` with `p = (X - a) * ∏ k, (X - z k)`, `p' = 4 * ∏ j, (X - w j)`, `‖z k‖ ≤ 1`, and `R ≤ ‖w j - a‖`, setting `q j := R / (a - w j)`, `μ₁ := (q 0 + q 1 + q 2) / 3`, `μ₂ := (q 0 * q 1 + q 1 * q 2 + q 2 * q 0) / 3`, `Pi_ := q 0 * q 1 * q 2`, `Jt := 4 R^3 - 6 a R^2 μ₁ + 4 a^2 R μ₂ - a^3 Pi_`, `E2P := 6 R^2 μ₁ - 8 a R μ₂ + 3 a^2 Pi_`, and `CE1_bar := 3 a conj Pi_ - 4 R conj μ₂` gives `‖conj Pi_ * E2P + CE1_bar * Jt‖ ≤ ‖Pi_‖^2 - ‖Jt‖^2`.
- **T37 (`quartic_polar_secant_majorant`, Supporting Paper `C20` / `lem:secant`):** For `0 < a < 1`, `R > 0`, and `-1 ≤ xt ≤ 1`, if `1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t)^(3 / 2)`, then `12 * R^3 * (1 - a^3) ≤ 18 * a^2 * R^2 * (1 - a^2) * xt + 12 * a * R * (1 - a^2)^2 * (xt + (2 / 3) * (1 - xt)^2) + 3 * (1 - a^2)^3`.
- **T38 (`quartic_two_channel_defeat_witness`, Supporting Paper `C21` / `prop:defeat`):** Over `ℚ`, `1 / 4 < 59 / 228 < 3 / 10 < 31 / 100`, and for each `c ∈ {3 / 10, 31 / 100}` (the two-element list `[3 / 10, 31 / 100] : List ℚ`), at `a = 99999 / 100000` and `xt = 999999 / 1000000` with `R = 1 - c a (1 - a)`, `s1 = (1 - a^2) / R`, `A = 3 a^2 + 1`, `B = a (4 R - 3 / R)`, `w_sq = A^2 - 2 A B xt + B^2`, `at_ = a / R`, `orig_int = 12 R a^2 (1/2 - (2/3) at_ xt + (1/4) at_^2)`, and `rem = 4 R^3 - orig_int`, both `1 < ((a + s1 * xt)^4 - a^4) / (4 * s1 * xt)` and `(rem ≤ 0 ∨ rem^2 < w_sq)` hold.
- **T39 (`schurCohn_step_open_disk`, Supporting Paper `C23` / `prop:sc-step`):** For `d ≥ 1` and complex polynomials `p, q` with `p.natDegree ≤ d`, `‖p.coeff 0‖ < ‖p.coeff d‖`, `X * q = C (conj (p.coeff d)) * p - C (p.coeff 0) * polyRev d p`, and every root of `q` in the open unit disk `‖z‖ < 1`, every root of `p` lies in the open unit disk `‖z‖ < 1`.
- **T40 (`xiOrig_lt_xiPol_iff`, Supporting Paper `C25` / `prop:slopes`):** For every integer `n ≥ 3` and real `c`, `xiOrig n c < xiPol n c ↔ twoChannelBdryThreshold n < c`.
- **T41 (`borcea_two_variance_implies_inv_n`, Supporting Paper `C28` / `prop:borcea`, Conditional on Explicit External Hypothesis `hBorcea`):** For every integer `n ≥ 2`, assuming the explicit Borcea 2-variance hypothesis `hBorcea` (that for every `p, a` with `HasUnitDiskRoots p n a` and every root listing `z : Fin n → ℂ` with `p = ∏ k, (X - C (z k))`, some critical point `ζ` satisfies `‖ζ - (a : ℂ)‖^2 ≤ rootTwoVarianceSq z`), `IsValidSendovGapConst n (1 / n)` holds.
- **T42 (`isValidSendovGapConst_iff_le_sendovGapConst`, Supporting Paper `C14` / `lem:admissible`):** For every integer `n ≥ 2`: (i) a real `c` satisfies `IsValidSendovGapConst n c` iff `(c : EReal) ≤ sendovGapConst n`; (ii) any real `U` upper-bounding all admissible constants for degree `n` satisfies `sendovGapConst n ≤ (U : EReal)`; and (iii) whenever `{ c : ℝ | IsValidSendovGapConst n c }` is nonempty, its real supremum coerced to `EReal` equals `sendovGapConst n`.
- **T43 (`quartic_scalar_polar_sharp_one_sixth`, Supporting Paper `C22` / `prop:j3sharp`):** For every real `c > 1 / 6`, there exists `a₀ < 1` such that `1 < quarticScalarPolarJ3 a (1 - c * a * (1 - a))` for all `a ∈ (a₀, 1)`.
- **T44 (`two_channel_boundary_feasible`, Supporting Paper `C26` / `prop:feasible`):** For every integer `n ≥ 4` and real `c` with `twoChannelBdryThreshold n < c ≤ 1`, setting `ξ := (max 0 (xiOrig n c) + xiPol n c) / 2`, there exists `ε₀ > 0` such that for every `ε ∈ (0, ε₀)`, at `a = 1 - ε`, `R = 1 - c a ε`, `xt = 1 - ξ ε`, and `m = n - 1`, both `1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t)^(m / 2)` and `n * R^m ≤ Real.sqrt ((originA n a - originB n a R * xt)^2 + (originB n a R)^2 * (1 - xt^2)) + n * m * R^m * (a / R)^2 * ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t)^((m - 1) / 2)` hold.
- **T45 (`quarter_window_third_inv_n`, Supporting Paper `C29` / `prop:quarter`):** For every integer `n ≥ 3` and real `a` with `0 ≤ a ≤ 1 / (2 * n)`, `sendovRadius n a ≤ 1 - 1 / (3 * n)` and in particular `sendovRadius n a < 1 - 1 / (4 * n)`.

---

## Claims Outside the Lean Kernel & Explicit External Hypotheses (`SendovGap/BARRIERS.md`)

- **E1 (Supporting Paper `C24` / `prop:companion` — Multi-Degree Two-Channel Bernstein Companion Table, `external_compute_scale`):** The companion exact-rational Python certificate (`evidence/pod/theoretician/m1_verify.py`, `887` lines, checking `m1_certs.py`, `1,239` lines: `140` piecewise-affine cuts and `290` exact rational Bernstein boxes across all `17` degrees `4 ≤ n ≤ 20` — `1` cut / `2` boxes at `n = 4` with max polar degree `18` (`16` boundary) and max origin degree `13`, plus `139` cuts / `288` boxes across the `16` degrees `5 ≤ n ≤ 20` — certifying `11 / 50` admissible for degree `4` and `1 / n` admissible for `5 ≤ n ≤ 20`) remains outside the Lean 4 kernel because full-family pure-kernel Lean replay of the `288`-box multi-degree sweep (`139` cuts across `5 ≤ n ≤ 20`, univariate polar margin polynomials up to exact degree `114` at `n = 20` — `6(n - 1)` for even `n`, `3(n - 1)` for odd `n`, `112` on the boundary cut after `(1 - a)^2` division — and univariate origin margin polynomials up to exact degree `45` at `n = 20` via `2n + 5`, with rational coefficient numerator/denominator bit-lengths up to `505` bits before common-denominator clearing and Bernstein conversion) without `native_decide` — together with formalizing `m1_verify.py`'s auxiliary all-degree Cauchy–Schwarz polar reduction and odd-`n` `m_cap` secant-relaxation bridges — has not been implemented and its pure-kernel Lean compilation cost is unmeasured (by contrast, `SendovGap/QuarticCert.lean` implements `12` quartic pieces — `1` degree-`9` scalar-polar piece, `3` degree-`13` `polar_origin` pieces, and `8` degree-`12` `polar_golden` pieces, `384` checks total); mathematically it is strictly superseded at `n = 4` by `T08` (`quartic_sendov_gap_31_100`, `31 / 100 > 11 / 50`) and conditionally for all `n ≥ 2` by `T41` (`borcea_two_variance_implies_inv_n`), and no main theorem or abstract claim depends on `E1`.
- **Explicit External Literature Hypothesis on `T41` (Paper `C28` / `borcea_two_variance_implies_inv_n`, `external_literature_not_in_mathlib`):** Borcea's 2-variance theorem (`d(p, a) ≤ σ_2(p)` for all `n ≥ 2`, proved via directed-integer interval arithmetic by L. Bouthat & S. Fallat, `arXiv:2610.12499v1` Theorem 1.1, and T. Zhang, `arXiv:2610.02035v1` Theorem 1.2, using `33,671`–`178,274` interval boxes) is not in Mathlib `v4.35.0` and enters `T41` strictly as an explicit parameter `hBorcea` (zero custom axioms), with non-vacuity constructively witnessed inside the kernel at `n = 2` in `SendovGap/Sanity.lean` (`borcea_two_variance_implies_inv_n_nonvacuous`).

## Open Problems and Scope Not Claimed

- **Exact value of `c_4` (Miller Conjecture 9, `c_4 = 1 / 3`):** Open; `T08`/`T22` prove `31 / 100 ≤ c_4 ≤ 3077500 / 8630697` unconditionally inside Lean (`c_4 ≤ 1 / 3` asymptotically via Miller 2005 is cited external literature, not formalized in Lean).
- **Uniform positivity `inf_{n ≥ 2} c_n > 0` (Miller 2025 Conjecture 1) and exact `c_n` for `n ≥ 5`:** Open and not proved here.
- **Qualitative Sendov and Phelps–Rodriguez conjectures:** Already resolved in full generality by L. Mazur (Aug 2026) and digested/formalized by T. Tao (`teorth/sendov`, Aug–Oct 2026); no priority or novelty is claimed on qualitative Sendov.
