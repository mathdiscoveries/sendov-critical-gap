/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Palomar Challenge: Quantitative Sendov Critical Gap (`sendov-critical-gap`)

Self-contained definitions of `HasUnitDiskRoots`, `SatisfiesSendovGap`,
`IsValidSendovGapConst`, and the structural-barrier helper definitions,
together with 31 compared theorems covering all 13 of 13 main results and
all 8 of 8 abstract claims of the companion paper:
- Exact complex cubic constant `c_3 = 1 / 3` (`cubic_sendov_gap_exact`)
- Computer-free complex quartic SOS bound `c_4 ≥ 1 / 6`
- Unconditional complex quartic bound `c_4 ≥ 31 / 100` (`quartic_sendov_gap_31_100`)
- All 11 exact `ℚ[i]` Marden–Schur–Cohn upper-bound witnesses (`n ∈ {4, 5, 6, 8, 11, 12, 12_Qi, 15, 20, 25, 30}`)
- Unconditional refutation of universal `c_n ≥ 1 / 3` (`refute_universal_one_third`)
- Unconditional refutation of Miller's (2004) conjecture `c_n ≥ 3 / 10` (`refute_miller_2004_three_tenths`)
- Two-sided quartic sandwich `31 / 100 ≤ c_4 ≤ 3077500 / 8630697` and separation `c_30 < 3 / 10 < 31 / 100 ≤ c_4`
- All-degree center windows `[0, 1 / n]` and `[0, ⌊log_3(n / 2)⌋ / (2n)]` at `c = 1 / 2`
- All-degree structural barriers: two-channel boundary threshold `< 3 / (2n)`,
  polar dominance over scalar Gauss–Lucas (`xtGL < xt`), Cohn `SC2` single-cluster
  slope `(3 c - 1) n` and elimination for `c < 1 / 3`, and Borcea 2-variance cap `1 / n`
- Gauss–Lucas disk bound and endpoints `a = 0`, `a = 1`.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate
open Polynomial Complex MeasureTheory

namespace SendovGap

/-! ## Core Definitions -/

/-- A monic complex polynomial `p` of degree `n ≥ 2` with all roots in the closed
unit disk `‖z‖ ≤ 1` and a distinguished real root `a ∈ [0, 1]`. -/
def HasUnitDiskRoots (p : Polynomial ℂ) (n : ℕ) (a : ℝ) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ 2 ≤ n ∧ 0 ≤ a ∧ a ≤ 1 ∧
  p.IsRoot (a : ℂ) ∧ ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1

/-- `p` has a critical point `ζ` (`p'(ζ) = 0`) within distance `R` of `a`. -/
def SatisfiesSendovGap (p : Polynomial ℂ) (a R : ℝ) : Prop :=
  ∃ ζ : ℂ, p.derivative.IsRoot ζ ∧ ‖ζ - (a : ℂ)‖ ≤ R

/-- `c` is a valid quadratic critical-gap constant for degree `n`: every monic
degree-`n` complex polynomial with roots in the closed unit disk and root `a ∈ [0, 1]`
has a critical point within `1 - c * a * (1 - a)` of `a`. -/
def IsValidSendovGapConst (n : ℕ) (c : ℝ) : Prop :=
  ∀ (p : Polynomial ℂ) (a : ℝ), HasUnitDiskRoots p n a →
    SatisfiesSendovGap p a (1 - c * a * (1 - a))

/-- Polar-channel quadratic `P_R(t, xt) = a^2 + 2 a s₁ xt t + s₁^2 t^2` where `s₁ = (1 - a^2) / R`. -/
noncomputable def polarQuad (a R xt t : ℝ) : ℝ :=
  a ^ 2 + 2 * a * ((1 - a ^ 2) / R) * xt * t + ((1 - a ^ 2) / R) ^ 2 * t ^ 2

/-- Root centroid `(1 / n) ∑ z_k` of an `n`-tuple of roots. -/
noncomputable def rootCentroid {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ k : Fin n, z k

/-- Squared root 2-variance `σ₂(z)^2 = (1 / n) ∑ ‖z_k‖^2 - ‖centroid(z)‖^2`. -/
noncomputable def rootTwoVarianceSq {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  (1 / (n : ℝ)) * (∑ k : Fin n, ‖z k‖ ^ 2) - ‖rootCentroid z‖ ^ 2

/-- Exact two-channel (polar + origin) boundary threshold `c_n^{2ch,bdry}`. -/
noncomputable def twoChannelBdryThreshold (n : ℕ) : ℝ :=
  (((n : ℝ) - ((2 : ℕ) : ℝ)) * (((9 : ℕ) : ℝ) * (n : ℝ) ^ 2 - ((28 : ℕ) : ℝ) * (n : ℝ) + ((27 : ℕ) : ℝ))) /
    (((6 : ℕ) : ℝ) * (n : ℝ) * ((n : ℝ) ^ 3 - ((4 : ℕ) : ℝ) * (n : ℝ) ^ 2 + ((6 : ℕ) : ℝ) * (n : ℝ) - ((5 : ℕ) : ℝ)))

/-- Gauss–Lucas scalar half-plane lower bound `xt_GL(a, R) = (R^2 + a^2 - 1) / (2 a R)`. -/
noncomputable def xtGL (a R : ℝ) : ℝ :=
  (R ^ 2 + a ^ 2 - 1) / (((2 : ℕ) : ℝ) * a * R)

/-- Single-cluster boundary test polynomial `p(z) = (z + (R - a))^n - R^n`,
whose `n - 1` critical points all coincide at `a - R`. -/
noncomputable def singleClusterPoly (n : ℕ) (a R : ℝ) : Polynomial ℂ :=
  (X + C ((R - a : ℝ) : ℂ)) ^ n - C ((R ^ n : ℝ) : ℂ)

/-- Constant term `Q(0)` of the cofactor `Q(z) = singleClusterPoly n (1 - ε) R / (z - a)`. -/
noncomputable def sc2SingleClusterQ0 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (R ^ n - α ^ n) / a

/-- Derivative value `Q'(0)` of the cofactor on `singleClusterPoly`. -/
noncomputable def sc2SingleClusterQp0 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (sc2SingleClusterQ0 n c ε - (n : ℝ) * α ^ (n - 1)) / a

/-- First elementary symmetric sum `e_1` of the `n - 1` cofactor roots of `singleClusterPoly`. -/
noncomputable def sc2SingleClusterE1 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (-a) - (n : ℝ) * α

/-- Exact Cohn `SC2` margin `(1 - |e_{n-1}|^2) - |e_{n-2} - e_1 e_{n-1}|` on
`singleClusterPoly n (1 - ε) (1 - c (1 - ε) ε)`. -/
noncomputable def sc2SingleClusterMargin (n : ℕ) (c ε : ℝ) : ℝ :=
  (1 - (sc2SingleClusterQ0 n c ε) ^ 2) -
    |sc2SingleClusterQp0 n c ε + sc2SingleClusterE1 n c ε * sc2SingleClusterQ0 n c ε|

/-- Complex unit-circle root of `z^2 + a z + 1 = 0` (`a ∈ (0, 1)`). -/
noncomputable def borceaOddOmega (a : ℝ) : ℂ :=
  ⟨-a / ((2 : ℕ) : ℝ), Real.sqrt (((4 : ℕ) : ℝ) - a ^ 2) / ((2 : ℕ) : ℝ)⟩

/-- Complex unit-circle root of `z^2 - (1 - a) z + 1 = 0` (`a ∈ (0, 1)`). -/
noncomputable def borceaEvenOmega (a : ℝ) : ℂ :=
  ⟨(1 - a) / ((2 : ℕ) : ℝ), Real.sqrt (((4 : ℕ) : ℝ) - (1 - a) ^ 2) / ((2 : ℕ) : ℝ)⟩

/-- Explicit root tuple of `P_{n, a}(z)` for all `n ≥ 3` and `a ∈ [0, 1]`:
root `0` equals `a`, all remaining `n - 1` roots lie on `|z| = 1`, and centroid equals `0`. -/
noncomputable def borceaCapRoots (n : ℕ) (a : ℝ) (k : Fin n) : ℂ :=
  if n % 2 = 1 then
    match k.val with
    | 0 => (a : ℂ)
    | 1 => borceaOddOmega a
    | 2 => conj (borceaOddOmega a)
    | j => if j % 2 = 1 then 1 else -1
  else
    match k.val with
    | 0 => (a : ℂ)
    | 1 => -1
    | 2 => borceaEvenOmega a
    | 3 => conj (borceaEvenOmega a)
    | j => if j % 2 = 0 then 1 else -1

/-! ## Compared Headline Statements -/

/-- Every critical point of `p ∈ S_n(a)` (`HasUnitDiskRoots p n a`, `n ≥ 2`) lies in the
closed unit disk (corollary of Mathlib's Gauss–Lucas theorem). -/
theorem gauss_lucas_unit_disk {p : Polynomial ℂ} {n : ℕ} {a : ℝ}
    (hp : HasUnitDiskRoots p n a) {w : ℂ} (hw : p.derivative.IsRoot w) :
    ‖w‖ ≤ 1 := by
  sorry

/-- Endpoint `a = 0`: for every `n ≥ 2` and every `p ∈ S_n(0)` (`HasUnitDiskRoots p n 0`),
`SatisfiesSendovGap p 0 1` holds. -/
theorem satisfiesSendovGap_zero {p : Polynomial ℂ} {n : ℕ}
    (hp : HasUnitDiskRoots p n 0) :
    SatisfiesSendovGap p 0 1 := by
  sorry

/-- Endpoint `a = 1` (Rubinstein 1968): every `p` with `HasUnitDiskRoots p n 1` has a
critical point `ζ` with `‖ζ - 1‖ ≤ 1`. -/
theorem satisfiesSendovGap_one {p : Polynomial ℂ} {n : ℕ}
    (hp : HasUnitDiskRoots p n 1) :
    SatisfiesSendovGap p 1 1 := by
  sorry

/-- Complex cubic lower bound: `c_3 ≥ 1 / 3`. -/
theorem cubic_sendov_gap_one_third : IsValidSendovGapConst 3 (1 / 3) := by
  sorry

/-- Complex cubic sharpness upper bound: `c_3 ≤ 1 / 3`. -/
theorem cubic_sendov_gap_le_one_third (c : ℝ) (hc : IsValidSendovGapConst 3 c) :
    c ≤ 1 / 3 := by
  sorry

/-- Exact complex cubic critical-gap constant: `c_3 = 1 / 3`. -/
theorem cubic_sendov_gap_exact : sSup { c : ℝ | IsValidSendovGapConst 3 c } = 1 / 3 := by
  sorry

/-- Computer-free complex quartic SOS lower bound: `c_4 ≥ 1 / 6`. -/
theorem quartic_sendov_gap_one_sixth : IsValidSendovGapConst 4 (1 / 6) := by
  sorry

/-- Unconditional complex quartic lower bound: `c_4 ≥ 31 / 100` (exceeding Borcea's `1/4`
and Miller's `3/10`). -/
theorem quartic_sendov_gap_31_100 : IsValidSendovGapConst 4 (31 / 100) := by
  sorry

/-- Certified upper bound at `n = 4`: `c_4 ≤ 3077500 / 8630697`. -/
theorem miller_upper_n4 : ∀ c : ℝ, IsValidSendovGapConst 4 c → c ≤ 3077500 / 8630697 := by
  sorry

/-- Certified upper bound at `n = 5`: `c_5 ≤ 318000 / 999799 < 1 / 3`. -/
theorem miller_upper_n5 : ∀ c : ℝ, IsValidSendovGapConst 5 c → c ≤ 318000 / 999799 := by
  sorry

/-- Certified upper bound at `n = 6`: `c_6 ≤ 96250 / 262461`. -/
theorem miller_upper_n6 : ∀ c : ℝ, IsValidSendovGapConst 6 c → c ≤ 96250 / 262461 := by
  sorry

/-- Certified upper bound at `n = 8`: `c_8 ≤ 213125 / 621072`. -/
theorem miller_upper_n8 : ∀ c : ℝ, IsValidSendovGapConst 8 c → c ≤ 213125 / 621072 := by
  sorry

/-- Certified upper bound at `n = 11`: `c_11 ≤ 1056975 / 3253639`. -/
theorem miller_upper_n11 : ∀ c : ℝ, IsValidSendovGapConst 11 c → c ≤ 1056975 / 3253639 := by
  sorry

/-- Certified upper bound at `n = 12`: `c_12 ≤ 690425 / 2092479`. -/
theorem miller_upper_n12 : ∀ c : ℝ, IsValidSendovGapConst 12 c → c ≤ 690425 / 2092479 := by
  sorry

/-- Certified upper bound at `n = 15`: `c_15 ≤ 7150 / 22899`. -/
theorem miller_upper_n15 : ∀ c : ℝ, IsValidSendovGapConst 15 c → c ≤ 7150 / 22899 := by
  sorry

/-- Certified upper bound at `n = 20`: `c_20 ≤ 835000 / 2749359`. -/
theorem miller_upper_n20 : ∀ c : ℝ, IsValidSendovGapConst 20 c → c ≤ 835000 / 2749359 := by
  sorry

/-- Certified upper bound at `n = 25`: `c_25 ≤ 27086 / 92391 < 3 / 10`. -/
theorem miller_upper_n25 : ∀ c : ℝ, IsValidSendovGapConst 25 c → c ≤ 27086 / 92391 := by
  sorry

/-- Certified upper bound at `n = 30`: `c_30 ≤ 7600 / 26477 < 3 / 10`. -/
theorem miller_upper_n30 : ∀ c : ℝ, IsValidSendovGapConst 30 c → c ≤ 7600 / 26477 := by
  sorry

/-- Certified non-conjugate nonreal `ℚ[i]` witness at `n = 12`:
`c_12 ≤ 16496 / 43395`. -/
theorem miller_nonconj_qi_n12 :
    ∃ p : Polynomial ℂ,
      HasUnitDiskRoots p 12 (789 / 800) ∧
      (∃ k : ℕ, (p.coeff k).im ≠ 0) ∧
      (∀ ζ : ℂ, p.derivative.IsRoot ζ → (198969 / 200000 : ℝ) ≤ ‖ζ - ((789 / 800 : ℝ) : ℂ)‖) ∧
      (∀ c : ℝ, IsValidSendovGapConst 12 c → c ≤ 16496 / 43395) := by
  sorry

/-- Unconditional refutation of universal `c_n ≥ 1 / 3` (refuted at `n = 5`). -/
theorem refute_universal_one_third : ¬ (∀ n ≥ 3, IsValidSendovGapConst n (1 / 3)) := by
  sorry

/-- Unconditional refutation of Miller's 2004 conjecture `c_n ≥ 3 / 10` for all `n ≥ 2`
(refuted at `n = 25` and `n = 30`). -/
theorem refute_miller_2004_three_tenths : ¬ (∀ n ≥ 2, IsValidSendovGapConst n (3 / 10)) := by
  sorry

/-- Unconditional two-sided quartic sandwich: `31 / 100 ≤ c_4 ≤ 3077500 / 8630697`. -/
theorem quartic_two_sided_sandwich :
    IsValidSendovGapConst 4 (31 / 100) ∧
      (∀ c : ℝ, IsValidSendovGapConst 4 c → c ≤ 3077500 / 8630697) := by
  sorry

/-- Combined unconditional separation theorem:
`c_30 ≤ 7600 / 26477 < 27086 / 92391 < 3 / 10 < 31 / 100 ≤ c_4`. -/
theorem unconditional_separation_c30_lt_3_10_lt_31_100_le_c4 :
    (∀ c : ℝ, IsValidSendovGapConst 30 c → c ≤ 7600 / 26477) ∧
      (∀ c : ℝ, IsValidSendovGapConst 25 c → c ≤ 27086 / 92391) ∧
      (7600 / 26477 : ℝ) < 27086 / 92391 ∧
      (27086 / 92391 : ℝ) < 3 / 10 ∧
      (3 / 10 : ℝ) < 31 / 100 ∧
      IsValidSendovGapConst 4 (31 / 100) := by
  sorry

/-- Doubled all-degree center window: for all `n ≥ 2`, `a ∈ [0, 1 / n]`, and `p ∈ S_n(a)`
(`HasUnitDiskRoots p n a`), `SatisfiesSendovGap p a (1 - (1 / 2) * a * (1 - a))`. -/
theorem center_window_inv_n {n : ℕ} (hn : 2 ≤ n) {p : Polynomial ℂ} {a : ℝ}
    (hp : HasUnitDiskRoots p n a) (ha_hi : a ≤ 1 / (n : ℝ)) :
    SatisfiesSendovGap p a (1 - (1 / 2 : ℝ) * a * (1 - a)) := by
  sorry

/-- Logarithmic all-degree center window `[0, k / (2n)]` with `c = 1/2` for every `p ∈ S_n(a)`
(`HasUnitDiskRoots p n a`) whenever `n ≥ 6`, `k ≥ 1`, and `2 * 3^k ≤ n`. -/
theorem center_window_log {n k : ℕ} (hn : 6 ≤ n) (hk : 1 ≤ k) (h3k : 2 * 3 ^ k ≤ n)
    {p : Polynomial ℂ} {a : ℝ} (hp : HasUnitDiskRoots p n a)
    (ha_hi : a ≤ (k : ℝ) / (2 * (n : ℝ))) :
    SatisfiesSendovGap p a (1 - (1 / 2 : ℝ) * a * (1 - a)) := by
  sorry

/-- Concrete `Nat.log 3 (n / 2)` corollary: for all `n ≥ 6`, `p ∈ S_n(a)`
(`HasUnitDiskRoots p n a`), and `a ≤ ⌊log_3(n / 2)⌋ / (2n)`,
`SatisfiesSendovGap p a (1 - (1 / 2) * a * (1 - a))`. -/
theorem center_window_nat_log {n : ℕ} (hn : 6 ≤ n) {p : Polynomial ℂ} {a : ℝ}
    (hp : HasUnitDiskRoots p n a)
    (ha_hi : a ≤ (Nat.log 3 (n / 2) : ℝ) / (2 * (n : ℝ))) :
    SatisfiesSendovGap p a (1 - (1 / 2 : ℝ) * a * (1 - a)) := by
  sorry

/-- Exact two-channel boundary threshold satisfies `c_n^{2ch,bdry} < 3 / (2 n)`
for all `n ≥ 3`. -/
theorem twoChannelBdryThreshold_lt_three_over_two_n {n : ℕ} (hn : 3 ≤ n) :
    twoChannelBdryThreshold n < 3 / (2 * (n : ℝ)) := by
  sorry

/-- Strict dominance of the polar channel over scalar Gauss–Lucas:
for every integer `m ≥ 1`, `0 < a < 1`, `R > 0`, `xtGL a R ≥ -1`, and `xt ≥ -1`
satisfying the polar integral inequality `1 ≤ ∫_0^1 (polarQuad a R xt t)^(m/2) dt`,
we have `xtGL a R < xt`. -/
theorem polar_strictly_implies_gt_xtGL {m : ℕ} {a R xt : ℝ} (hm : 1 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R) (hgl : -1 ≤ xtGL a R) (hxt : -1 ≤ xt)
    (hpol : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2)) :
    xtGL a R < xt := by
  sorry

/-- Exact right-derivative slope `(3 c - 1) * n` of the Cohn `SC2` single-cluster
margin for every `n ≥ 4` and every `c < 1 / 2`. -/
theorem sc2SingleClusterMargin_tendsto_slope {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc : c < 1 / 2) :
    Filter.Tendsto (fun ε : ℝ => sc2SingleClusterMargin n c ε / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 * c - 1) * (n : ℝ))) := by
  sorry

/-- Elimination of the single-cluster boundary configuration below `1/3`:
for every `n ≥ 4` and every `c < 1 / 3`, there exists `ε₀ > 0` such that for all
`ε ∈ (0, ε₀)`, `singleClusterPoly n (1 - ε) (1 - c (1 - ε) ε)` cannot have all roots
in the closed unit disk. -/
theorem sc2_single_cluster_eliminates_below_one_third {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc : c < 1 / 3) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ¬ HasUnitDiskRoots (singleClusterPoly n (1 - ε) (1 - c * (1 - ε) * ε)) n (1 - ε) := by
  sorry

/-- Exact `1 / n` boundary cap of Borcea's 2-variance method: for every `n ≥ 3` and
every `c > 1 / n`, there exists `a ∈ (0, 1)` where `borceaCapRoots n a` satisfies
`1 - c * a * (1 - a) < Real.sqrt (rootTwoVarianceSq (borceaCapRoots n a))`. -/
theorem borcea_two_variance_cannot_exceed_inv_n {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : 1 / (n : ℝ) < c) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      1 - c * a * (1 - a) < Real.sqrt (rootTwoVarianceSq (borceaCapRoots n a)) := by
  sorry

end SendovGap
