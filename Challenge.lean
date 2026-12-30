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
public import Mathlib.Data.EReal.Basic

/-!
# Palomar Challenge: Quantitative Sendov Critical Gap (`sendov-critical-gap`)

The 46 compared theorems use the self-contained definitions below and cover 29 of the paper's 30 numbered claims.
The library proves 28 of the 30 in full (10 of 10 main and 18 of 20 supporting, including `C04`–`C06`).
Supporting claim `C28` is conditional on Borcea's 2-variance inequality (`hBorcea`). Supporting claim `C30`
(`c_4 ≤ 1/3`) is cited from Miller (2005) and has no Lean statement. Of the 8 tracked abstract claims Lean proves 7 in
full, including `C03` as numbered (`31/100 ≤ c_4 ≤ 3077500/8630697`). The eighth is `C30`, the sharper upper endpoint.
- Exact complex cubic constant `c_3 = 1 / 3` (`cubic_sendov_gap_exact`)
- Computer-free complex quartic SOS bound `c_4 ≥ 1 / 6` and scalar polar sharpness (`quartic_scalar_polar_sharp_one_sixth`)
- Unconditional complex quartic bound `c_4 ≥ 31 / 100` (`quartic_sendov_gap_31_100`) and Golden-Quartic / secant-majorant lemmas
- Companion Borcea-independent multi-degree Two-Channel bounds `c_4 ≥ 11 / 50` and `c_n ≥ 1 / n` for all `5 ≤ n ≤ 20` (`companion_two_channel_bounds_4_to_20`)
- All 11 certified finite-degree upper bounds (`n ∈ {4, 5, 6, 8, 11, 12, 15, 20, 25, 30}` plus the nonreal degree-12 complex polynomial witness `miller_nonconj_qi_n12`, constructed internally from exact `ℚ[i]` polynomials) and the Schur–Cohn open-disk induction step
- Unconditional refutation of universal `c_n ≥ 1 / 3` (`refute_universal_one_third`)
- Unconditional refutation of Miller's (2004) conjecture `c_n ≥ 3 / 10` (`refute_miller_2004_three_tenths`)
- Two-sided quartic sandwich `31 / 100 ≤ c_4 ≤ 3077500 / 8630697` and separation `c_30 < 3 / 10 < 31 / 100 ≤ c_4`
- Center windows `[0, 1 / n]` (`n ≥ 2`), `[0, ⌊log_3(n / 2)⌋ / (2n)]` (`n ≥ 6`), and quarter-window bound `1 - 1 / (3 n)` (`n ≥ 3`)
- Structural barriers: polar (`m ≥ 1`) and origin (`m ≥ 2`, `0 < a < R ≤ 1`) channels, two-channel threshold `< 3 / (2n)` (`n ≥ 3`), constructive scalar feasibility (`n ≥ 4`, `threshold < c ≤ 1`, `|Jt| = |μ| = 1`), polar dominance over scalar Gauss–Lucas (`m ≥ 1`, `0 < a < 1`, `R > 0`, `-1 ≤ xt`, `-1 ≤ xtGL a R`), universal Cohn `SC2` inequality, single-cluster slope `(3 c - 1) n` (`n ≥ 4`, `c < 1 / 2`) and elimination (`n ≥ 4`, `c < 1 / 3`), Borcea 2-variance cap `1 / n` (`n ≥ 3`), and conditional Borcea 2-variance deduction (`n ≥ 2`, `borcea_two_variance_implies_inv_n`)
- Admissible-constant `EReal` characterization (`n ≥ 2`), Gauss–Lucas disk bound, and endpoints `a = 0`, `a = 1` (`n ≥ 2`).

Generated and checked by AI systems.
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

/-- Origin-channel quadratic `Q_tilde(t, xt) = 1 - 2 (a / R) xt t + (a / R)^2 t^2`. -/
noncomputable def originQuad (a R xt t : ℝ) : ℝ :=
  1 - 2 * (a / R) * xt * t + (a / R) ^ 2 * t ^ 2

/-- Origin-channel coefficient `A(a) = (n - 1) a^2 + 1`. -/
noncomputable def originA (n : ℕ) (a : ℝ) : ℝ :=
  ((n - 1 : ℕ) : ℝ) * a ^ 2 + 1

/-- Origin-channel coefficient `B(a, R) = a (n R - (n - 1) / R)`. -/
noncomputable def originB (n : ℕ) (a R : ℝ) : ℝ :=
  a * ((n : ℝ) * R - ((n - 1 : ℕ) : ℝ) / R)

/-- Nearest critical-point distance `d(p, a) = inf { ‖ζ - a‖ | p'(ζ) = 0 }` (attained as the
minimum whenever `p ∈ S_n(a)` with `n ≥ 2`). -/
noncomputable def nearestCritDist (p : Polynomial ℂ) (a : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ ζ : ℂ, p.derivative.IsRoot ζ ∧ r = ‖ζ - (a : ℂ)‖ }

/-- Extremal Sendov radius `r_n(a) = sup { d(p, a) | p ∈ S_n(a) }`. -/
noncomputable def sendovRadius (n : ℕ) (a : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ p : Polynomial ℂ, HasUnitDiskRoots p n a ∧ r = nearestCritDist p a }

/-- Quantitative Sendov critical-gap constant `c_n = inf_{0 < a < 1} (1 - r_n(a)) / (a (1 - a))`
in `EReal` (allowing `c_n = ⊥` for `-∞`). -/
noncomputable def sendovGapConst (n : ℕ) : EReal :=
  sInf { x : EReal | ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    x = (((1 - sendovRadius n a) / (a * (1 - a)) : ℝ) : EReal) }

/-- Degree-4 scalar polar integral
`J_3(a; R) = ((a * R + (1 - a^2))^4 - (a * R)^4) / (4 * R^3 * (1 - a^2))`. -/
noncomputable def quarticScalarPolarJ3 (a R : ℝ) : ℝ :=
  ((a * R + (1 - a ^ 2)) ^ 4 - (a * R) ^ 4) / (4 * R ^ 3 * (1 - a ^ 2))

/-- The degree-`d` conjugate-reciprocal polynomial `p*(z) = ∑_{k=0}^d conj(p.coeff (d - k)) * z^k`. -/
noncomputable def polyRev (d : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1), C (conj (p.coeff (d - k))) * X ^ k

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

/-- First-order Polar boundary slope `ξ_pol(n, c) = c + (n - 5) / 6`. -/
noncomputable def xiPol (n : ℕ) (c : ℝ) : ℝ :=
  c + ((n : ℝ) - 5) / 6

/-- First-order Origin boundary slope `ξ_orig(n, c)`. -/
noncomputable def xiOrig (n : ℕ) (c : ℝ) : ℝ :=
  ((2 * (n : ℝ) - 3 - (n : ℝ) ^ 2 * c) * ((n : ℝ) - 1) * ((n : ℝ) - 3)) /
    ((n : ℝ) * (3 * (n : ℝ) - 5))

/-- Gauss–Lucas scalar half-plane lower bound `xt_GL(a, R) = (R^2 + a^2 - 1) / (2 a R)`. -/
noncomputable def xtGL (a R : ℝ) : ℝ :=
  (R ^ 2 + a ^ 2 - 1) / (((2 : ℕ) : ℝ) * a * R)

/-- Single-cluster boundary test polynomial `p(z) = (z + (R - a))^n - R^n`.
For `n ≥ 2`, the derivative has `n - 1` zeros counted with multiplicity, all at `a - R`. For `n = 0`, the polynomial is zero. -/
noncomputable def singleClusterPoly (n : ℕ) (a R : ℝ) : Polynomial ℂ :=
  (X + C ((R - a : ℝ) : ℂ)) ^ n - C ((R ^ n : ℝ) : ℂ)

/-- For `n ≥ 2` and `a = 1 - ε ≠ 0`, the constant term of `Q(z) = singleClusterPoly n a (1 - c a ε) / (z - a)`. -/
noncomputable def sc2SingleClusterQ0 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (R ^ n - α ^ n) / a

/-- For `n ≥ 2` and `a = 1 - ε ≠ 0`, the derivative at zero of `Q(z) = singleClusterPoly n a (1 - c a ε) / (z - a)`. -/
noncomputable def sc2SingleClusterQp0 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (sc2SingleClusterQ0 n c ε - (n : ℝ) * α ^ (n - 1)) / a

/-- For `n ≥ 2`, the first elementary symmetric sum `e_1` of the cofactor roots at `a = 1 - ε`, `R = 1 - c a ε`. -/
noncomputable def sc2SingleClusterE1 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (-a) - (n : ℝ) * α

/-- For `a = 1 - ε ≠ 0` and `n ≥ 3`, the Cohn `SC2` margin `(1 - |e_{n-1}|^2) - |e_{n-2} - e_1 e_{n-1}|`
of the cofactor `Q(z) = singleClusterPoly n a (1 - c a ε) / (z - a)`. For the same `a` and `n = 2`, the formula also holds since `Q` is monic linear and `Q'(0) = e_0 = 1`. -/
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

/-- Certified degree-12 nonreal complex polynomial witness yielding `c_12 ≤ 16496 / 43395`:
the compared statement asserts existence of `p : Polynomial ℂ` with `HasUnitDiskRoots p 12 (789 / 800)`,
a nonreal coefficient `(p.coeff k).im ≠ 0`, and all critical points at distance `≥ 198969 / 200000`
(constructed internally from an explicit `ℚ[i]` polynomial in `SendovGap/MillerRefutation.lean`). -/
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
using the degree-30 bound. The degree-25 bound gives a separate counterexample. -/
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

/-! ## Compared Supporting Propositions & Structural Lemmas -/

/-- Lemma 2.2 (`R`-Scaled Polar Channel): let `m ≥ 1`, `0 < a < 1`, `R > 0`, and let `p ∈ S_{m+1}(a)` have critical points `w j`, listed with
multiplicity, with `‖w j - a‖ ≥ R` for all `j`. For `xt = (1 / m) ∑ j, Re (R / (a - w j))`, `1 ≤ ∫_0^1 P_R(t, xt)^(m/2) dt`. -/
theorem polar_channel_P_R {p : Polynomial ℂ} {m : ℕ} {a R : ℝ}
    {z w : Fin m → ℂ} (hm : 1 ≤ m) (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)))
    (hp' : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1) (hd : ∀ j, R ≤ ‖w j - (a : ℂ)‖) :
    let qt : Fin m → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
    let xt : ℝ := (1 / (m : ℝ)) * ∑ j : Fin m, (qt j).re
    1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2) := by
  sorry

/-- Lemma 2.3 (`R`-Scaled Origin Channel, exact inequality for all `m ≥ 2`, `n = m + 1 ≥ 3`): let `0 < a < R ≤ 1` and `p ∈ S_n(a)`, with other
roots `z k` and critical points `w j`, listed with multiplicity, and `R ≤ ‖w j - a‖` for all `j`. With `Jt`, `WR`, `xt` formed from `z`, `w` as below,
`n * R^m ≤ ‖Jt‖ * ‖WR‖ + (a * n / m) * (1 - ‖Jt‖^2) + n * m * R^m * (a/R)^2 * ∫_0^1 t * Q(t, xt)^((m-1)/2) dt`. -/
theorem origin_channel_exact {p : Polynomial ℂ} {m : ℕ} {a R : ℝ}
    {z w : Fin m → ℂ} (hm : 2 ≤ m) (ha0 : 0 < a) (haR : a < R) (hR1 : R ≤ 1)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)))
    (hp' : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1) (hd : ∀ j, R ≤ ‖w j - (a : ℂ)‖) :
    let qt : Fin m → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
    let mu : ℂ := ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ j : Fin m, qt j
    let xt : ℝ := mu.re
    let Jt : ℂ := (∏ j : Fin m, qt j) * (∏ k : Fin m, z k)
    let WR : ℂ := ((originA (m + 1) a : ℝ) : ℂ) - ((originB (m + 1) a R : ℝ) : ℂ) * mu
    ((m + 1 : ℕ) : ℝ) * R ^ m ≤
      ‖Jt‖ * ‖WR‖ + (a * ((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2) +
        ((m + 1 : ℕ) : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 *
          ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2) := by
  sorry

/-- Exact tangent elimination bound for real parameters `A, B, xt, yt, P, cJ` satisfying
`xt^2 + yt^2 ≤ 1`, `0 ≤ P ≤ 1`, `0 ≤ A`, `0 ≤ B`, `0 < A - B`, `0 ≤ cJ`, and the separate
hypothesis `2 * cJ ≤ A - B` (Lemma 2.4). -/
theorem origin_channel_tangent_elim {A B xt yt P cJ : ℝ}
    (hxy : xt ^ 2 + yt ^ 2 ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A - B) (_hcJ0 : 0 ≤ cJ) (h2cJ : 2 * cJ ≤ A - B) :
    P * Real.sqrt ((A - B * xt) ^ 2 + (B * yt) ^ 2) + cJ * (1 - P ^ 2) ≤
      (A - B) + A * B * (1 - xt) / (A - B) := by
  sorry

/-- Universal Cohn first Schur–Cohn step `SC2`:
for any `m`-tuple `z : Fin m → ℂ` in the closed unit disk `‖z j‖ ≤ 1`,
`‖e_{m-1}(z) - conj(e₁(z)) * e_m(z)‖ ≤ 1 - ‖e_m(z)‖^2`. -/
theorem cohn_SC2_general {m : ℕ} (z : Fin m → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖(∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, z k) -
      conj (∑ j : Fin m, z j) * (∏ j : Fin m, z j)‖ ≤
    1 - ‖∏ j : Fin m, z j‖ ^ 2 := by
  sorry

/-- Exact division-free quartic `Golden-Quartic` inequality for complex quartics
`p(z) = (z - a) * ∏ k, (z - z k)` with real `a`, positive radius `0 < R`, all three other
roots in the closed unit disk (`∀ k, ‖z k‖ ≤ 1`), and all critical points at distance `≥ R` from `a`. -/
theorem quartic_golden_identity {p : Polynomial ℂ} {a R : ℝ} {z w : Fin 3 → ℂ}
    (hR : 0 < R)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin 3, (X - C (z k)))
    (hp' : p.derivative = C (4 : ℂ) * ∏ j : Fin 3, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1) (hd : ∀ j, R ≤ ‖w j - (a : ℂ)‖) :
    let q : Fin 3 → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
    let μ₁ : ℂ := (q 0 + q 1 + q 2) / 3
    let μ₂ : ℂ := (q 0 * q 1 + q 1 * q 2 + q 2 * q 0) / 3
    let Pi_ : ℂ := q 0 * q 1 * q 2
    let Jt : ℂ := 4 * (R : ℂ) ^ 3 - 6 * (a : ℂ) * (R : ℂ) ^ 2 * μ₁ +
      4 * (a : ℂ) ^ 2 * (R : ℂ) * μ₂ - (a : ℂ) ^ 3 * Pi_
    let E2P : ℂ := 6 * (R : ℂ) ^ 2 * μ₁ - 8 * (a : ℂ) * (R : ℂ) * μ₂ + 3 * (a : ℂ) ^ 2 * Pi_
    let CE1_bar : ℂ := 3 * (a : ℂ) * conj Pi_ - 4 * (R : ℂ) * conj μ₂
    ‖conj Pi_ * E2P + CE1_bar * Jt‖ ≤ ‖Pi_‖ ^ 2 - ‖Jt‖ ^ 2 := by
  sorry

/-- Degree-4 Polar secant majorant (cleared-denominator form). -/
theorem quartic_polar_secant_majorant {a R xt : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R) (hx0 : -1 ≤ xt) (hx1 : xt ≤ 1)
    (hint : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((3 : ℝ) / 2)) :
    12 * R ^ 3 * (1 - a ^ 3) ≤
      18 * a ^ 2 * R ^ 2 * (1 - a ^ 2) * xt +
        12 * a * R * (1 - a ^ 2) ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) +
        3 * (1 - a ^ 2) ^ 3 := by
  sorry

/-- Benchmark comparison and feasibility witness for the degree-4 scalar two-channel relaxation:
`(a, xt) = (99999/100000, 999999/1000000)` is feasible for the scalar two-channel relaxation at
`c = 3/10` and `c = 31/100` (using the scalar polar lower bound `pol_lb` and the scalar origin
relaxation with `‖Jt‖ = 1` and `‖μ‖ = 1` in place of the polynomial- and critical-point-dependent
quantities `Jt` and `μ` in `origin_channel_exact`), while `1/4 < 59/228 < 3/10 < 31/100`.
Because the relaxation sets `|Jt| = |μ| = 1` rather than coupling them to a common polynomial,
feasibility rules out a proof from those scalar channel inequalities alone rather than exhibiting
a degree-4 polynomial (note `quartic_sendov_gap_31_100` already proves `c_4 ≥ 31/100`). -/
theorem quartic_two_channel_defeat_witness :
    (1 / 4 : ℚ) < 59 / 228 ∧ (59 / 228 : ℚ) < 3 / 10 ∧ (3 / 10 : ℚ) < 31 / 100 ∧
    (∀ c ∈ ([3 / 10, 31 / 100] : List ℚ),
      let a : ℚ := 99999 / 100000
      let xt : ℚ := 999999 / 1000000
      let R : ℚ := 1 - c * a * (1 - a)
      let s1 : ℚ := (1 - a ^ 2) / R
      let pol_lb : ℚ := ((a + s1 * xt) ^ 4 - a ^ 4) / (4 * s1 * xt)
      let A : ℚ := 3 * a ^ 2 + 1
      let B : ℚ := a * (4 * R - 3 / R)
      let w_sq : ℚ := A ^ 2 - 2 * A * B * xt + B ^ 2
      let at_ : ℚ := a / R
      let orig_int : ℚ := 12 * R * a ^ 2 * (1 / 2 - (2 / 3) * at_ * xt + (1 / 4) * at_ ^ 2)
      let rem : ℚ := 4 * R ^ 3 - orig_int
      1 < pol_lb ∧ (rem ≤ 0 ∨ rem ^ 2 < w_sq)) := by
  sorry

/-- Pure-kernel Marden–Schur–Cohn inductive step:
if `p : Polynomial ℂ` has `natDegree ≤ d` (`d ≥ 1`), `‖p.coeff 0‖ < ‖p.coeff d‖`, and
`X * q = C (conj (p.coeff d)) * p - C (p.coeff 0) * polyRev d p` where every root of `q`
lies in the open unit disk `‖z‖ < 1`, then every root of `p` lies in the open unit disk `‖z‖ < 1`. -/
theorem schurCohn_step_open_disk {d : ℕ} {p q : Polynomial ℂ} (hd : 1 ≤ d)
    (hdeg : p.natDegree ≤ d)
    (hlt : ‖p.coeff 0‖ < ‖p.coeff d‖)
    (hq_eq : X * q = C (conj (p.coeff d)) * p - C (p.coeff 0) * polyRev d p)
    (hq_roots : ∀ z : ℂ, q.eval z = 0 → ‖z‖ < 1) :
    ∀ z : ℂ, p.eval z = 0 → ‖z‖ < 1 := by
  sorry

/-- Strict first-order slope ordering equivalence for the Two-Channel boundary analysis (`n ≥ 3`):
`xiOrig n c < xiPol n c ↔ twoChannelBdryThreshold n < c`. This characterizes strict ordering of the
two first-order boundary slopes; the separate one-way constructive feasibility result for the scalar
two-channel relaxation (setting `|Jt| = |μ| = 1`, for `n ≥ 4` and
`twoChannelBdryThreshold n < c ≤ 1`) is `two_channel_boundary_feasible`. -/
theorem xiOrig_lt_xiPol_iff {n : ℕ} (hn : 3 ≤ n) (c : ℝ) :
    xiOrig n c < xiPol n c ↔ twoChannelBdryThreshold n < c := by
  sorry

/-- Borcea 2-variance 3-line deduction:
under the explicit Borcea 2-variance inequality hypothesis (zero custom axioms),
every degree `n ≥ 2` satisfies `IsValidSendovGapConst n (1 / n)`. -/
theorem borcea_two_variance_implies_inv_n (n : ℕ) (hn : 2 ≤ n)
    (hBorcea : ∀ (p : Polynomial ℂ) (a : ℝ), HasUnitDiskRoots p n a →
      ∀ (z : Fin n → ℂ), p = ∏ k : Fin n, (X - C (z k)) →
        ∃ ζ : ℂ, p.derivative.IsRoot ζ ∧ ‖ζ - (a : ℂ)‖ ^ 2 ≤ rootTwoVarianceSq z) :
    IsValidSendovGapConst n (1 / (n : ℝ)) := by
  sorry

/-- Admissible-constant characterization (`C14`): for `n ≥ 2` (allowing `c_n = ⊥` in `EReal`),
a real `c` is admissible for degree `n` iff `(c : EReal) ≤ sendovGapConst n`; any upper bound
on all admissible constants bounds `sendovGapConst n`; and if the admissible constants are
nonempty, their real supremum equals `sendovGapConst n`. -/
theorem isValidSendovGapConst_iff_le_sendovGapConst {n : ℕ} (hn : 2 ≤ n) :
    (∀ c : ℝ, IsValidSendovGapConst n c ↔ (c : EReal) ≤ sendovGapConst n) ∧
    (∀ U : ℝ, (∀ c : ℝ, IsValidSendovGapConst n c → c ≤ U) → sendovGapConst n ≤ (U : EReal)) ∧
    (({ c : ℝ | IsValidSendovGapConst n c }).Nonempty →
      ((sSup { c : ℝ | IsValidSendovGapConst n c } : ℝ) : EReal) = sendovGapConst n) := by
  sorry

/-- Limit of the degree-4 scalar polar method (`C22`): for every `c > 1 / 6` there exists
`a₀ < 1` such that `1 < quarticScalarPolarJ3 a (1 - c * a * (1 - a))` for all `a ∈ (a₀, 1)`. -/
theorem quartic_scalar_polar_sharp_one_sixth {c : ℝ} (hc : 1 / 6 < c) :
    ∃ a₀ < (1 : ℝ), ∀ a ∈ Set.Ioo a₀ 1,
      1 < quarticScalarPolarJ3 a (1 - c * a * (1 - a)) := by
  sorry

/-- Boundary feasibility of the scalar two-channel relaxation (`C26`): for every `n ≥ 4` and
`twoChannelBdryThreshold n < c ≤ 1`, setting `ξ = (max 0 (xiOrig n c) + xiPol n c) / 2`, there
exists `ε₀ > 0` such that for every `ε ∈ (0, ε₀)`, the point `(a, xt) = (1 - ε, 1 - ξ * ε)` with
`R = 1 - c * a * ε` is feasible for both the polar integral inequality and the scalar relaxation
of the origin integral inequality obtained by setting `|Jt| = 1` and `|μ| = 1` (replacing the
root- and critical-point-dependent quantities `Jt` and `μ` determined by a common polynomial `p`
and its critical points in `origin_channel_exact`). -/
theorem two_channel_boundary_feasible {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc_lo : twoChannelBdryThreshold n < c) (hc_hi : c ≤ 1) :
    let ξ : ℝ := (max 0 (xiOrig n c) + xiPol n c) / 2
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let a : ℝ := 1 - ε
      let R : ℝ := 1 - c * a * ε
      let xt : ℝ := 1 - ξ * ε
      let m : ℕ := n - 1
      (1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2)) ∧
      ((n : ℝ) * R ^ m ≤
        Real.sqrt ((originA n a - originB n a R * xt) ^ 2 + (originB n a R) ^ 2 * (1 - xt ^ 2)) +
          (n : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 *
            ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2)) := by
  sorry

/-- Quarter-window bound (`C29`): for every `n ≥ 3` and `0 ≤ a ≤ 1 / (2 * n)`,
`sendovRadius n a ≤ 1 - 1 / (3 * n)` and in particular `sendovRadius n a < 1 - 1 / (4 * n)`. -/
theorem quarter_window_third_inv_n {n : ℕ} (hn : 3 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha_hi : a ≤ 1 / (2 * (n : ℝ))) :
    sendovRadius n a ≤ 1 - 1 / (3 * (n : ℝ)) ∧
      sendovRadius n a < 1 - 1 / (4 * (n : ℝ)) := by
  sorry

/-- Companion Borcea-independent multi-degree Two-Channel bound (`C24`):
`11 / 50` is admissible for degree `4`, and `1 / n` is admissible for every degree
`5 ≤ n ≤ 20`, proved unconditionally in the pure Lean 4 kernel without invoking
Borcea's 2-variance theorem. -/
theorem companion_two_channel_bounds_4_to_20 :
    IsValidSendovGapConst 4 (11 / 50) ∧
      ∀ n : ℕ, 5 ≤ n → n ≤ 20 → IsValidSendovGapConst n (1 / (n : ℝ)) := by
  sorry

end SendovGap
