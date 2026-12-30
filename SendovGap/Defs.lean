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
# SendovGap.Defs

Shared public specification definitions for `SendovGap`, aligned verbatim with
`Challenge.lean` (identical imports, scopes, declaration order, and bodies;
zero `Mathlib.Tactic` import) so that Comparator kernel-`Expr` checks match
every definition and auxiliary elaboration proof term identically.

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

end SendovGap
