/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap.Basic
public import SendovGap.PackedHorner

public import Mathlib.Tactic.LinearCombination

/-!
# SendovGap.CompanionAnalytic

All-degree (`n ≥ 4`) Borcea-independent Two-Channel (`Polar + Origin`) analytic
reductions and pure-kernel certificate checker for Proposition 3.2 (`C24`):

- Exact integer-cleared polynomial convolution & `∫_0^1 t^d (...) dt` integration
  using `lcmUpTo`, verifying the same underlying Two-Channel polynomial
  inequalities as `papers/sendov-critical-gap/draft4/certificate/m1_verify.py`
  up to cut merging, positive integer scaling, terminal `(1 - a)` cancellation,
  and box-counting conventions.
- Even-`m` (exact polynomial integral) and odd-`m` (Cauchy–Schwarz) Polar channel
  contradiction lemmas.
- Even-`(n - 2)` (exact polynomial integral) and odd-`(n - 2)` (`m_cap` secant majorant
  `(u^2 + δ)^(3/2) ≤ u^3 + (3/2) u δ + M δ` for `u, M ≥ 0` and `0 ≤ δ ≤ M^2`) Origin channel contradiction lemmas.
- Pure-kernel cut checker (`checkCut`), global side-condition checker (`checkGlobal`),
  partition checker (`checkPartition`), and assembly theorem `isValidSendovGapConst_of_cuts`.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate
open Polynomial Complex MeasureTheory

namespace SendovGap

/-! ## Section 1: LCM Denominators & Polymorphic `t`-Polynomial Convolution / Integration -/

/-- Least common multiple of `{1, 2, ..., n}` (`lcmUpTo 0 = 1`). -/
def lcmUpTo : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

theorem lcmUpTo_pos : ∀ n : ℕ, 0 < lcmUpTo n
  | 0 => by decide
  | n + 1 => Nat.lcm_pos (lcmUpTo_pos n) (Nat.succ_pos n)

theorem dvd_lcmUpTo : ∀ {n k : ℕ}, 1 ≤ k → k ≤ n → k ∣ lcmUpTo n
  | 0, _, hk1, hk0 => by omega
  | n + 1, k, hk1, hkn => by
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (dvd_lcmUpTo hk1 (by omega)) (Nat.dvd_lcm_left _ _)

/-- Coefficient-wise addition of polynomials in `t` stored in ascending power order. -/
def lAdd {α : Type*} [Add α] : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: lAdd xs ys

/-- Scalar multiplication of a polynomial in `t`. -/
def lScale {α : Type*} [Mul α] (c : α) (xs : List α) : List α :=
  xs.map (c * ·)

/-- Compute ascending `t`-coefficients of `(q0 + q1 * t + q2 * t^2)^k`. -/
def convQuad {α : Type*} [Zero α] [One α] [Add α] [Mul α] (q0 q1 q2 : α) : ℕ → List α
  | 0 => [1]
  | k + 1 =>
    let prev := convQuad q0 q1 q2 k
    lAdd (lScale q0 prev) (lAdd (0 :: lScale q1 prev) (0 :: 0 :: lScale q2 prev))

/-- Multiply ascending `t`-polynomial `xs` by cubic `b0 + b1 * t + b2 * t^2 + b3 * t^3`. -/
def convCubic {α : Type*} [Zero α] [Add α] [Mul α] (b0 b1 b2 b3 : α) (xs : List α) : List α :=
  lAdd (lScale b0 xs)
    (lAdd (0 :: lScale b1 xs)
      (lAdd (0 :: 0 :: lScale b2 xs) (0 :: 0 :: 0 :: lScale b3 xs)))

/-- Evaluate ascending `t`-polynomial `xs` at `t`. -/
def lEval {α : Type*} [Semiring α] : List α → α → α
  | [], _ => 0
  | c :: cs, t => c + t * lEval cs t

/-- The sum of `(L / (d + j + 1)) * xs[j]` over `j`, with natural-number quotients, in any semiring. Over `ℝ` it equals `L * ∫_0^1 t^d * (lEval xs t) dt` if every `d + j + 1` with `j < xs.length` divides `L`. -/
def lIntWeighted {α : Type*} [Semiring α] (L : ℕ) : ℕ → List α → α
  | _, [] => 0
  | d, c :: cs => ((L / (d + 1) : ℕ) : α) * c + lIntWeighted L (d + 1) cs

/-- Core-`ℤ` specialization of `lIntWeighted` (zero Mathlib typeclass projections in kernel). -/
def lIntWeightedZ (L : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | d, c :: cs => ((L / (d + 1) : ℕ) : ℤ) * c + lIntWeightedZ L (d + 1) cs

theorem lIntWeightedZ_eq (L : ℕ) (d : ℕ) (xs : List ℤ) :
    lIntWeightedZ L d xs = lIntWeighted L d xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons c cs ih =>
    simp only [lIntWeightedZ, lIntWeighted, ih]

theorem lAdd_map {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β) :
    ∀ xs ys : List α, (lAdd xs ys).map f = lAdd (xs.map f) (ys.map f)
  | [], ys => by simp [lAdd]
  | x :: xs, [] => by simp [lAdd]
  | x :: xs, y :: ys => by simp [lAdd, map_add, lAdd_map f xs ys]

theorem lScale_map {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β)
    (c : α) (xs : List α) :
    (lScale c xs).map f = lScale (f c) (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lScale, map_mul, ih]

theorem convQuad_map {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β)
    (q0 q1 q2 : α) :
    ∀ k : ℕ, (convQuad q0 q1 q2 k).map f = convQuad (f q0) (f q1) (f q2) k
  | 0 => by simp [convQuad, map_one]
  | k + 1 => by
    simp only [convQuad, lAdd_map, lScale_map, List.map_cons, map_zero, convQuad_map f q0 q1 q2 k]

theorem convCubic_map {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β)
    (b0 b1 b2 b3 : α) (xs : List α) :
    (convCubic b0 b1 b2 b3 xs).map f = convCubic (f b0) (f b1) (f b2) (f b3) (xs.map f) := by
  simp only [convCubic, lAdd_map, lScale_map, List.map_cons, map_zero]

theorem lIntWeighted_map {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β)
    (L : ℕ) :
    ∀ (d : ℕ) (xs : List α), f (lIntWeighted L d xs) = lIntWeighted L d (xs.map f)
  | _, [] => by simp [lIntWeighted]
  | d, c :: cs => by
    simp only [lIntWeighted, List.map_cons, map_add, map_mul, map_natCast,
      lIntWeighted_map f L (d + 1) cs]

theorem lAdd_length_le {α : Type*} [Add α] :
    ∀ xs ys : List α, (lAdd xs ys).length ≤ max xs.length ys.length
  | [], ys => by simp [lAdd]
  | x :: xs, [] => by simp [lAdd]
  | x :: xs, y :: ys => by
    simp only [lAdd, List.length_cons]
    have ih := lAdd_length_le xs ys
    omega

theorem convQuad_length_le {α : Type*} [Zero α] [One α] [Add α] [Mul α] (q0 q1 q2 : α) :
    ∀ k : ℕ, (convQuad q0 q1 q2 k).length ≤ 2 * k + 1
  | 0 => by simp [convQuad]
  | k + 1 => by
    simp only [convQuad]
    have hls : ∀ (c : α) (xs : List α), (lScale c xs).length = xs.length :=
      fun _ _ => List.length_map _
    have ih := convQuad_length_le q0 q1 q2 k
    have h1 := lAdd_length_le (lScale q0 (convQuad q0 q1 q2 k))
      (lAdd (0 :: lScale q1 (convQuad q0 q1 q2 k)) (0 :: 0 :: lScale q2 (convQuad q0 q1 q2 k)))
    have h2 := lAdd_length_le (0 :: lScale q1 (convQuad q0 q1 q2 k))
      (0 :: 0 :: lScale q2 (convQuad q0 q1 q2 k))
    simp only [List.length_cons, hls] at h1 h2
    omega

theorem convCubic_length_le {α : Type*} [Zero α] [Add α] [Mul α]
    (b0 b1 b2 b3 : α) (xs : List α) :
    (convCubic b0 b1 b2 b3 xs).length ≤ xs.length + 3 := by
  unfold convCubic
  have hls : ∀ (c : α) (ys : List α), (lScale c ys).length = ys.length :=
    fun _ _ => List.length_map _
  have h1 := lAdd_length_le (lScale b0 xs)
    (lAdd (0 :: lScale b1 xs) (lAdd (0 :: 0 :: lScale b2 xs) (0 :: 0 :: 0 :: lScale b3 xs)))
  have h2 := lAdd_length_le (0 :: lScale b1 xs)
    (lAdd (0 :: 0 :: lScale b2 xs) (0 :: 0 :: 0 :: lScale b3 xs))
  have h3 := lAdd_length_le (0 :: 0 :: lScale b2 xs) (0 :: 0 :: 0 :: lScale b3 xs)
  simp only [List.length_cons, hls] at h1 h2 h3
  omega

theorem lEval_lAdd {α : Type*} [CommRing α] :
    ∀ (xs ys : List α) (t : α), lEval (lAdd xs ys) t = lEval xs t + lEval ys t
  | [], ys, t => by simp [lAdd, lEval]
  | x :: xs, [], t => by simp [lAdd, lEval]
  | x :: xs, y :: ys, t => by
    simp only [lAdd, lEval, lEval_lAdd xs ys t]; ring

theorem lEval_lScale {α : Type*} [CommRing α] (c : α) :
    ∀ (xs : List α) (t : α), lEval (lScale c xs) t = c * lEval xs t
  | [], t => by simp [lScale, lEval]
  | x :: xs, t => by
    simp only [lScale, List.map_cons, lEval]
    have ih := lEval_lScale c xs t
    simp only [lScale] at ih
    rw [ih]; ring

theorem lEval_convQuad {α : Type*} [CommRing α] (q0 q1 q2 t : α) :
    ∀ k : ℕ, lEval (convQuad q0 q1 q2 k) t = (q0 + q1 * t + q2 * t ^ 2) ^ k
  | 0 => by simp [convQuad, lEval]
  | k + 1 => by
    simp only [convQuad, lEval_lAdd, lEval, lEval_lScale, lEval_convQuad q0 q1 q2 t k]
    rw [pow_succ']
    ring

theorem lEval_convCubic {α : Type*} [CommRing α] (b0 b1 b2 b3 : α) (xs : List α) (t : α) :
    lEval (convCubic b0 b1 b2 b3 xs) t =
      (b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3) * lEval xs t := by
  simp only [convCubic, lEval_lAdd, lEval, lEval_lScale]
  ring

private theorem intervalIntegral_pow_zero_one (d : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ d = 1 / ((d + 1 : ℕ) : ℝ) := by
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ (d + 1) / ((d + 1 : ℕ) : ℝ)) (t ^ d) t := by
    intro t _
    have h1 := (hasDerivAt_pow (d + 1) t).div_const ((d + 1 : ℕ) : ℝ)
    convert h1 using 1
    simp only [Nat.add_sub_cancel]
    field_simp [hd1] <;> ring
  have hcont : Continuous (fun t : ℝ => t ^ d) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [hftc]
  simp [zero_pow (Nat.succ_ne_zero d)]

private theorem continuous_lEval : ∀ xs : List ℝ, Continuous (fun t : ℝ => lEval xs t)
  | [] => by simp [lEval]; fun_prop
  | c :: cs => by
    simp only [lEval]
    exact continuous_const.add (continuous_id.mul (continuous_lEval cs))

/-- Exact integration theorem: if `(d + j + 1) ∣ L` for every `j < xs.length`, then
`lIntWeighted L d xs = L * ∫_0^1 t^d * lEval xs t dt`. -/
theorem lIntWeighted_eq_integral (L : ℕ) :
    ∀ (xs : List ℝ) (d : ℕ),
      (∀ j < xs.length, (d + j + 1) ∣ L) →
      lIntWeighted L d xs = (L : ℝ) * ∫ t in (0 : ℝ)..1, t ^ d * lEval xs t
  | [], d, _ => by simp [lIntWeighted, lEval]
  | c :: cs, d, hdvd => by
    simp only [lIntWeighted, lEval]
    have hd1_dvd : (d + 1) ∣ L := by simpa using hdvd 0 (by simp)
    have hcs_dvd : ∀ j < cs.length, (d + 1 + j + 1) ∣ L := fun j hj => by
      have h := hdvd (j + 1) (by simp; omega)
      have heq : d + (j + 1) + 1 = d + 1 + j + 1 := by omega
      rwa [heq] at h
    have ih := lIntWeighted_eq_integral L cs (d + 1) hcs_dvd
    have hsplit : ∀ t : ℝ, t ^ d * (c + t * lEval cs t) =
        c * t ^ d + t ^ (d + 1) * lEval cs t := fun t => by rw [pow_succ]; ring
    simp_rw [hsplit]
    have hc1 : IntervalIntegrable (fun t : ℝ => c * t ^ d) volume 0 1 :=
      (continuous_const.mul (continuous_pow d)).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (fun t : ℝ => t ^ (d + 1) * lEval cs t) volume 0 1 :=
      ((continuous_pow (d + 1)).mul (continuous_lEval cs)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral_pow_zero_one d, mul_add, ← ih]
    congr 1
    have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hmul_nat : (L / (d + 1)) * (d + 1) = L := Nat.div_mul_cancel hd1_dvd
    have hmul_R : ((L / (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) = (L : ℝ) := by
      exact_mod_cast hmul_nat
    have hrhs : (L : ℝ) * (c * (1 / ((d + 1 : ℕ) : ℝ))) = (L : ℝ) * c / ((d + 1 : ℕ) : ℝ) := by ring
    rw [hrhs, eq_div_iff hd1_ne, ← hmul_R]
    ring

/-! ## Section 2: `L¹` Norm Bounds for `t`-Polynomial Lists over `Polynomial ℤ` -/

/-- Sum of `polyNorm1` over a list of `Polynomial ℤ` coefficients. -/
noncomputable def listPolyNorm1 : List (Polynomial ℤ) → ℕ
  | [] => 0
  | p :: ps => polyNorm1 p + listPolyNorm1 ps

theorem listPolyNorm1_lAdd_le :
    ∀ xs ys : List (Polynomial ℤ),
      listPolyNorm1 (lAdd xs ys) ≤ listPolyNorm1 xs + listPolyNorm1 ys
  | [], ys => by simp [lAdd, listPolyNorm1]
  | x :: xs, [] => by simp [lAdd, listPolyNorm1]
  | x :: xs, y :: ys => by
    simp only [lAdd, listPolyNorm1]
    have h1 := polyNorm1_add_le x y
    have h2 := listPolyNorm1_lAdd_le xs ys
    omega

theorem listPolyNorm1_lScale_le (q : Polynomial ℤ) :
    ∀ xs : List (Polynomial ℤ),
      listPolyNorm1 (lScale q xs) ≤ polyNorm1 q * listPolyNorm1 xs
  | [] => by simp [lScale, listPolyNorm1]
  | x :: xs => by
    simp only [lScale, List.map_cons, listPolyNorm1]
    have h1 := polyNorm1_mul_le q x
    have h2 := listPolyNorm1_lScale_le q xs
    simp only [lScale] at h2
    rw [Nat.mul_add]
    omega

theorem listPolyNorm1_convQuad_le (q0 q1 q2 : Polynomial ℤ) :
    ∀ k : ℕ,
      listPolyNorm1 (convQuad q0 q1 q2 k) ≤ (polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2) ^ k
  | 0 => by simp [convQuad, listPolyNorm1, polyNorm1_one]
  | k + 1 => by
    simp only [convQuad]
    set prev := convQuad q0 q1 q2 k
    have ih := listPolyNorm1_convQuad_le q0 q1 q2 k
    have h1 := listPolyNorm1_lAdd_le (lScale q0 prev)
      (lAdd (0 :: lScale q1 prev) (0 :: 0 :: lScale q2 prev))
    have h2 := listPolyNorm1_lAdd_le (0 :: lScale q1 prev) (0 :: 0 :: lScale q2 prev)
    simp only [listPolyNorm1, polyNorm1_zero, zero_add] at h2
    have hs0 := listPolyNorm1_lScale_le q0 prev
    have hs1 := listPolyNorm1_lScale_le q1 prev
    have hs2 := listPolyNorm1_lScale_le q2 prev
    have hcomb : listPolyNorm1 (lAdd (lScale q0 prev)
        (lAdd (0 :: lScale q1 prev) (0 :: 0 :: lScale q2 prev))) ≤
        (polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2) * listPolyNorm1 prev := by
      have hdist : (polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2) * listPolyNorm1 prev =
          polyNorm1 q0 * listPolyNorm1 prev + polyNorm1 q1 * listPolyNorm1 prev +
          polyNorm1 q2 * listPolyNorm1 prev := by ring
      omega
    calc listPolyNorm1 (lAdd (lScale q0 prev)
            (lAdd (0 :: lScale q1 prev) (0 :: 0 :: lScale q2 prev)))
        ≤ (polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2) * listPolyNorm1 prev := hcomb
      _ ≤ (polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2) *
            (polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2) ^ k := Nat.mul_le_mul_left _ ih
      _ = (polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2) ^ (k + 1) := by rw [pow_succ']

theorem listPolyNorm1_convCubic_le (b0 b1 b2 b3 : Polynomial ℤ) (xs : List (Polynomial ℤ)) :
    listPolyNorm1 (convCubic b0 b1 b2 b3 xs) ≤
      (polyNorm1 b0 + polyNorm1 b1 + polyNorm1 b2 + polyNorm1 b3) * listPolyNorm1 xs := by
  unfold convCubic
  have h1 := listPolyNorm1_lAdd_le (lScale b0 xs)
    (lAdd (0 :: lScale b1 xs) (lAdd (0 :: 0 :: lScale b2 xs) (0 :: 0 :: 0 :: lScale b3 xs)))
  have h2 := listPolyNorm1_lAdd_le (0 :: lScale b1 xs)
    (lAdd (0 :: 0 :: lScale b2 xs) (0 :: 0 :: 0 :: lScale b3 xs))
  have h3 := listPolyNorm1_lAdd_le (0 :: 0 :: lScale b2 xs) (0 :: 0 :: 0 :: lScale b3 xs)
  simp only [listPolyNorm1, polyNorm1_zero, zero_add] at h2 h3
  have hs0 := listPolyNorm1_lScale_le b0 xs
  have hs1 := listPolyNorm1_lScale_le b1 xs
  have hs2 := listPolyNorm1_lScale_le b2 xs
  have hs3 := listPolyNorm1_lScale_le b3 xs
  have hdist : (polyNorm1 b0 + polyNorm1 b1 + polyNorm1 b2 + polyNorm1 b3) * listPolyNorm1 xs =
      polyNorm1 b0 * listPolyNorm1 xs + polyNorm1 b1 * listPolyNorm1 xs +
      polyNorm1 b2 * listPolyNorm1 xs + polyNorm1 b3 * listPolyNorm1 xs := by ring
  omega

theorem polyNorm1_lIntWeighted_le (L : ℕ) :
    ∀ (d : ℕ) (xs : List (Polynomial ℤ)),
      polyNorm1 (lIntWeighted L d xs) ≤ L * listPolyNorm1 xs
  | _, [] => by simp [lIntWeighted, listPolyNorm1, polyNorm1_zero]
  | d, c :: cs => by
    simp only [lIntWeighted, listPolyNorm1]
    have h1 := polyNorm1_add_le (((L / (d + 1) : ℕ) : Polynomial ℤ) * c)
      (lIntWeighted L (d + 1) cs)
    have h2 : polyNorm1 (((L / (d + 1) : ℕ) : Polynomial ℤ) * c) ≤ L * polyNorm1 c := by
      have hC : C ((L / (d + 1) : ℕ) : ℤ) = ((L / (d + 1) : ℕ) : Polynomial ℤ) :=
        map_natCast Polynomial.C (L / (d + 1))
      rw [← hC, polyNorm1_C_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (Nat.div_le_self L (d + 1))
    have h3 := polyNorm1_lIntWeighted_le L (d + 1) cs
    rw [Nat.mul_add]
    omega

/-! ## Section 3: Exact Small Global & Cap Polynomials -/

/-- Exact descending-power coefficients of `cDen^2 * (n * R(a)^2 - (n - 1))`. -/
def nR2mList (n cNum cDen : ℕ) : List ℤ :=
  let N : ℤ := (n : ℤ)
  let M : ℤ := ((n - 1 : ℕ) : ℤ)
  let cn : ℤ := (cNum : ℤ)
  let cd : ℤ := (cDen : ℤ)
  [ N * cn ^ 2,
    -(2 * N * cn ^ 2),
    N * (cn ^ 2 + 2 * cn * cd),
    -(2 * N * cn * cd),
    (N - M) * cd ^ 2 ]

/-- Exact descending-power coefficients of `cDen^2 * D(a) = cDen^2 * (R * A - a * (n * R^2 - m))`. -/
def dpList (n cNum cDen : ℕ) : List ℤ :=
  let N : ℤ := (n : ℤ)
  let M : ℤ := ((n - 1 : ℕ) : ℤ)
  let cn : ℤ := (cNum : ℤ)
  let cd : ℤ := (cDen : ℤ)
  [ -(N * cn ^ 2),
    2 * N * cn ^ 2 + cd * cn * M,
    -(N * (cn ^ 2 + 2 * cn * cd)) - cd * cn * M,
    2 * N * cn * cd + cd * (cd * M + cn),
    -((N - M) * cd ^ 2) - cd * cn,
    cd ^ 2 ]

/-- Exact descending-power coefficients of `cDen^2 * ((n - 1) * D(a) - 2 * n * a * R(a))`. -/
def growList (n cNum cDen : ℕ) : List ℤ :=
  let N : ℤ := (n : ℤ)
  let M : ℤ := ((n - 1 : ℕ) : ℤ)
  let cn : ℤ := (cNum : ℤ)
  let cd : ℤ := (cDen : ℤ)
  [ M * (-(N * cn ^ 2)),
    M * (2 * N * cn ^ 2 + cd * cn * M),
    M * (-(N * (cn ^ 2 + 2 * cn * cd)) - cd * cn * M) - 2 * N * cd * cn,
    M * (2 * N * cn * cd + cd * (cd * M + cn)) + 2 * N * cd * cn,
    M * (-((N - M) * cd ^ 2) - cd * cn) - 2 * N * cd ^ 2,
    M * cd ^ 2 ]

/-- Exact descending-power coefficients of `cDen * xDen * mDen^2 * (m_cap^2 * R - 2 * a * (1 - x))`. -/
def capList (cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) : List ℤ :=
  let cn : ℤ := (cNum : ℤ)
  let cd : ℤ := (cDen : ℤ)
  let xd : ℤ := (xDen : ℤ)
  let mn : ℤ := (mNum : ℤ)
  let md : ℤ := (mDen : ℤ)
  [ xd * mn ^ 2 * cn + 2 * cd * md ^ 2 * x1,
    -(xd * mn ^ 2 * cn) - 2 * cd * md ^ 2 * (xd - x0),
    xd * mn ^ 2 * cd ]

theorem nR2mList_eval (n cNum cDen : ℕ) (hcDen : 0 < cDen) (a : ℝ) :
    let R : ℝ := 1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)
    evalDescReal (nR2mList n cNum cDen) a =
      (cDen : ℝ) ^ 2 * ((n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ)) := by
  have hcd : (cDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  simp only [nR2mList, evalDescReal, evalDescRealAux]
  push_cast
  field_simp [hcd] <;> ring

theorem dpList_eval (n cNum cDen : ℕ) (hcDen : 0 < cDen) (a : ℝ) :
    let R : ℝ := 1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)
    evalDescReal (dpList n cNum cDen) a =
      (cDen : ℝ) ^ 2 * (R * originA n a - a * ((n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ))) := by
  have hcd : (cDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  simp only [dpList, evalDescReal, evalDescRealAux, originA]
  push_cast
  field_simp [hcd] <;> ring

theorem growList_eval (n cNum cDen : ℕ) (hcDen : 0 < cDen) (a : ℝ) :
    let R : ℝ := 1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)
    let Dp : ℝ := R * originA n a - a * ((n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ))
    evalDescReal (growList n cNum cDen) a =
      (cDen : ℝ) ^ 2 * (((n - 1 : ℕ) : ℝ) * Dp - 2 * (n : ℝ) * a * R) := by
  have hcd : (cDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  simp only [growList, evalDescReal, evalDescRealAux, originA]
  push_cast
  field_simp [hcd] <;> ring

theorem capList_eval (cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ)
    (hcDen : 0 < cDen) (hxDen : 0 < xDen) (hmDen : 0 < mDen) (a : ℝ) :
    let R : ℝ := 1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)
    let xCut : ℝ := ((x0 : ℝ) + (x1 : ℝ) * a) / (xDen : ℝ)
    let mCap : ℝ := (mNum : ℝ) / (mDen : ℝ)
    evalDescReal (capList cNum cDen x0 x1 xDen mNum mDen) a =
      (cDen : ℝ) * (xDen : ℝ) * (mDen : ℝ) ^ 2 * (mCap ^ 2 * R - 2 * a * (1 - xCut)) := by
  have hcd : (cDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcDen.ne'
  have hxd : (xDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxDen.ne'
  have hmd : (mDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmDen.ne'
  simp only [capList, evalDescReal, evalDescRealAux]
  push_cast
  field_simp [hcd, hxd, hmd] <;> ring

/-! ## Section 4: Cleared-Integer Polar & Origin Margin Polynomials, Evaluators, & Bounds -/

/-- Polymorphic cleared-integer Polar margin expression (used over `Polynomial ℤ` and `ℝ`). -/
def polarMarginGen {α : Type*} [CommRing α]
    (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen : ℕ) (a : α) : α :=
  let m := n - 1
  let cd : α := (cDen : α)
  let cn : α := (cNum : α)
  let xd : α := (xDen : α)
  let rVal : α := cd - cn * a + cn * a ^ 2
  let xVal : α := (x0 : α) + (x1 : α) * a
  let om2 : α := 1 - a ^ 2
  let q0 : α := xd * (a * rVal) ^ 2
  let q1 : α := 2 * cd * (a * rVal) * om2 * xVal
  let q2 : α := cd ^ 2 * xd * om2 ^ 2
  let k := m / 2
  if m % 2 = 0 then
    let L := lcmUpTo (2 * k + 1)
    (L : α) * xd ^ k * rVal ^ (2 * k) - lIntWeighted L 0 (convQuad q0 q1 q2 k)
  else
    let L1 := lcmUpTo (2 * k + 1)
    let L2 := lcmUpTo (2 * (k + 1) + 1)
    (L1 : α) * (L2 : α) * xd ^ (2 * k + 1) * rVal ^ (4 * k + 2) -
      lIntWeighted L1 0 (convQuad q0 q1 q2 k) *
        lIntWeighted L2 0 (convQuad q0 q1 q2 (k + 1))

/-- Pure core-`ℤ` evaluator for Polar margin (zero Mathlib typeclasses in kernel reduction). -/
def polarMarginEvalZ (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen : ℕ) (a : ℤ) : ℤ :=
  let m := n - 1
  let cd : ℤ := (cDen : ℤ)
  let cn : ℤ := (cNum : ℤ)
  let xd : ℤ := (xDen : ℤ)
  let rVal : ℤ := cd - cn * a + cn * a ^ 2
  let xVal : ℤ := x0 + x1 * a
  let om2 : ℤ := 1 - a ^ 2
  let q0 : ℤ := xd * (a * rVal) ^ 2
  let q1 : ℤ := 2 * cd * (a * rVal) * om2 * xVal
  let q2 : ℤ := cd ^ 2 * xd * om2 ^ 2
  let k := m / 2
  if m % 2 == 0 then
    let L := lcmUpTo (2 * k + 1)
    (L : ℤ) * xd ^ k * rVal ^ (2 * k) - lIntWeightedZ L 0 (convQuad q0 q1 q2 k)
  else
    let L1 := lcmUpTo (2 * k + 1)
    let L2 := lcmUpTo (2 * (k + 1) + 1)
    (L1 : ℤ) * (L2 : ℤ) * xd ^ (2 * k + 1) * rVal ^ (4 * k + 2) -
      lIntWeightedZ L1 0 (convQuad q0 q1 q2 k) *
        lIntWeightedZ L2 0 (convQuad q0 q1 q2 (k + 1))

/-- Cleared-integer Polar margin polynomial in `Polynomial ℤ`. -/
noncomputable def polarMarginPoly (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen : ℕ) : Polynomial ℤ :=
  polarMarginGen n cNum cDen x0 x1 xDen X

/-- Computable `ℕ` upper bound on `polyNorm1 (polarMarginPoly ...)`. -/
def polarMarginBound (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen : ℕ) : ℕ :=
  let m := n - 1
  let rNorm := cDen + cNum + cNum
  let xNorm := x0.natAbs + x1.natAbs
  let q0Norm := xDen * rNorm ^ 2
  let q1Norm := 4 * cDen * rNorm * xNorm
  let q2Norm := 4 * cDen ^ 2 * xDen
  let qSum := q0Norm + q1Norm + q2Norm
  let k := m / 2
  if m % 2 == 0 then
    let L := lcmUpTo (2 * k + 1)
    L * xDen ^ k * rNorm ^ (2 * k) + L * qSum ^ k
  else
    let L1 := lcmUpTo (2 * k + 1)
    let L2 := lcmUpTo (2 * (k + 1) + 1)
    L1 * L2 * xDen ^ (2 * k + 1) * rNorm ^ (4 * k + 2) +
      (L1 * qSum ^ k) * (L2 * qSum ^ (k + 1))

theorem polarMarginGen_map {α β : Type*} [CommRing α] [CommRing β] (f : α →+* β)
    (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen : ℕ) (a : α) :
    f (polarMarginGen n cNum cDen x0 x1 xDen a) =
      polarMarginGen n cNum cDen x0 x1 xDen (f a) := by
  unfold polarMarginGen
  dsimp only
  split_ifs <;>
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_intCast, map_one, map_ofNat,
      lIntWeighted_map, convQuad_map]

theorem polarMarginPoly_eval (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen : ℕ) (B : ℤ) :
    (polarMarginPoly n cNum cDen x0 x1 xDen).eval B =
      polarMarginEvalZ n cNum cDen x0 x1 xDen B := by
  have h := polarMarginGen_map (Polynomial.evalRingHom B) n cNum cDen x0 x1 xDen X
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at h
  change (polarMarginPoly n cNum cDen x0 x1 xDen).eval B =
    polarMarginGen n cNum cDen x0 x1 xDen B at h
  rw [h]
  unfold polarMarginGen polarMarginEvalZ
  dsimp only
  by_cases hm : (n - 1) % 2 = 0
  · simp [hm, lIntWeightedZ_eq]
  · simp [hm, lIntWeightedZ_eq]

theorem polarMarginPoly_aeval (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen : ℕ) (a : ℝ) :
    Polynomial.aeval a (polarMarginPoly n cNum cDen x0 x1 xDen) =
      polarMarginGen n cNum cDen x0 x1 xDen a := by
  have h := polarMarginGen_map (Polynomial.aeval a : Polynomial ℤ →ₐ[ℤ] ℝ).toRingHom
    n cNum cDen x0 x1 xDen X
  simpa [polarMarginPoly] using h

private theorem polyNorm1_natCast (k : ℕ) : polyNorm1 (k : Polynomial ℤ) = k := by
  have h : C (k : ℤ) = (k : Polynomial ℤ) := map_natCast Polynomial.C k
  rw [← h, polyNorm1_C, Int.natAbs_natCast]

private theorem polyNorm1_intCast (z : ℤ) : polyNorm1 (z : Polynomial ℤ) = z.natAbs := by
  have h : C z = (z : Polynomial ℤ) := by simp
  rw [← h, polyNorm1_C]

private theorem polyNorm1_two : polyNorm1 (2 : Polynomial ℤ) = 2 := by
  simpa using polyNorm1_natCast 2

private theorem polyNorm1_three : polyNorm1 (3 : Polynomial ℤ) = 3 := by
  simpa using polyNorm1_natCast 3

theorem polyNorm1_polarMarginPoly_le (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen : ℕ) :
    polyNorm1 (polarMarginPoly n cNum cDen x0 x1 xDen) ≤
      polarMarginBound n cNum cDen x0 x1 xDen := by
  unfold polarMarginPoly polarMarginGen polarMarginBound
  dsimp only
  set m := n - 1
  set cd : Polynomial ℤ := (cDen : Polynomial ℤ)
  set cn : Polynomial ℤ := (cNum : Polynomial ℤ)
  set xd : Polynomial ℤ := (xDen : Polynomial ℤ)
  set rVal : Polynomial ℤ := cd - cn * X + cn * X ^ 2
  set xVal : Polynomial ℤ := (x0 : Polynomial ℤ) + (x1 : Polynomial ℤ) * X
  set om2 : Polynomial ℤ := 1 - X ^ 2
  set q0 : Polynomial ℤ := xd * (X * rVal) ^ 2
  set q1 : Polynomial ℤ := 2 * cd * (X * rVal) * om2 * xVal
  set q2 : Polynomial ℤ := cd ^ 2 * xd * om2 ^ 2
  have hcd : polyNorm1 cd = cDen := polyNorm1_natCast cDen
  have hcn : polyNorm1 cn = cNum := polyNorm1_natCast cNum
  have hxd : polyNorm1 xd = xDen := polyNorm1_natCast xDen
  have hr : polyNorm1 rVal ≤ cDen + cNum + cNum := by
    have h1 := polyNorm1_add_le (cd - cn * X) (cn * X ^ 2)
    have h2 := polyNorm1_sub_le cd (cn * X)
    have h3 : polyNorm1 (cn * X) ≤ cNum := by
      simpa [hcn, polyNorm1_X] using polyNorm1_mul_le cn X
    have h4 : polyNorm1 (cn * X ^ 2) ≤ cNum := by
      have hx2 : polyNorm1 (X ^ 2 : Polynomial ℤ) ≤ 1 := by
        simpa [polyNorm1_X] using polyNorm1_pow_le X 2
      have hm := polyNorm1_mul_le cn (X ^ 2)
      rw [hcn] at hm
      exact hm.trans (by simpa using Nat.mul_le_mul_left cNum hx2)
    dsimp only [rVal]
    omega
  have hx : polyNorm1 xVal ≤ x0.natAbs + x1.natAbs := by
    have h1 := polyNorm1_add_le (x0 : Polynomial ℤ) ((x1 : Polynomial ℤ) * X)
    have h2 : polyNorm1 ((x1 : Polynomial ℤ) * X) ≤ x1.natAbs := by
      simpa [polyNorm1_intCast, polyNorm1_X] using polyNorm1_mul_le (x1 : Polynomial ℤ) X
    rw [polyNorm1_intCast] at h1
    dsimp only [xVal]
    omega
  have hom2 : polyNorm1 om2 ≤ 2 := by
    have h1 := polyNorm1_sub_le (1 : Polynomial ℤ) (X ^ 2)
    have hx2 : polyNorm1 (X ^ 2 : Polynomial ℤ) ≤ 1 := by
      simpa [polyNorm1_X] using polyNorm1_pow_le X 2
    rw [polyNorm1_one] at h1
    dsimp only [om2]
    omega
  have hxr : polyNorm1 (X * rVal) ≤ cDen + cNum + cNum := by
    rw [polyNorm1_X_mul]; exact hr
  have hq0 : polyNorm1 q0 ≤ xDen * (cDen + cNum + cNum) ^ 2 := by
    calc polyNorm1 q0 ≤ polyNorm1 xd * polyNorm1 ((X * rVal) ^ 2) := polyNorm1_mul_le _ _
      _ ≤ xDen * (polyNorm1 (X * rVal)) ^ 2 := by
          rw [hxd]; exact Nat.mul_le_mul_left _ (polyNorm1_pow_le _ 2)
      _ ≤ xDen * (cDen + cNum + cNum) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxr 2)
  have hq1 : polyNorm1 q1 ≤ 4 * cDen * (cDen + cNum + cNum) * (x0.natAbs + x1.natAbs) := by
    have h2n : polyNorm1 (2 : Polynomial ℤ) = 2 := polyNorm1_two
    have hstep1 : polyNorm1 (2 * cd * (X * rVal) * om2) ≤ 4 * cDen * (cDen + cNum + cNum) := by
      have ha := polyNorm1_mul_le (2 * cd * (X * rVal)) om2
      have hb := polyNorm1_mul_le (2 * cd) (X * rVal)
      have hc := polyNorm1_mul_le (2 : Polynomial ℤ) cd
      rw [h2n, hcd] at hc
      have hbc : polyNorm1 (2 * cd * (X * rVal)) ≤ 2 * cDen * (cDen + cNum + cNum) :=
        hb.trans (Nat.mul_le_mul hc hxr)
      calc polyNorm1 (2 * cd * (X * rVal) * om2)
          ≤ (2 * cDen * (cDen + cNum + cNum)) * 2 := ha.trans (Nat.mul_le_mul hbc hom2)
        _ = 4 * cDen * (cDen + cNum + cNum) := by ring
    exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul hstep1 hx)
  have hq2 : polyNorm1 q2 ≤ 4 * cDen ^ 2 * xDen := by
    have hcd2 : polyNorm1 (cd ^ 2) ≤ cDen ^ 2 := by
      simpa [hcd] using polyNorm1_pow_le cd 2
    have hom22 : polyNorm1 (om2 ^ 2) ≤ 4 := by
      calc polyNorm1 (om2 ^ 2) ≤ (polyNorm1 om2) ^ 2 := polyNorm1_pow_le _ 2
        _ ≤ 2 ^ 2 := Nat.pow_le_pow_left hom2 2
        _ = 4 := by decide
    have h1 := polyNorm1_mul_le (cd ^ 2 * xd) (om2 ^ 2)
    have h2 := polyNorm1_mul_le (cd ^ 2) xd
    rw [hxd] at h2
    calc polyNorm1 q2 ≤ (cDen ^ 2 * xDen) * 4 := h1.trans (Nat.mul_le_mul (h2.trans (Nat.mul_le_mul_right _ hcd2)) hom22)
      _ = 4 * cDen ^ 2 * xDen := by ring
  have hqSum : polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2 ≤
      xDen * (cDen + cNum + cNum) ^ 2 +
        4 * cDen * (cDen + cNum + cNum) * (x0.natAbs + x1.natAbs) +
        4 * cDen ^ 2 * xDen := by omega
  by_cases hm : m % 2 = 0
  · simp only [beq_iff_eq, hm, ↓reduceIte]
    set k := m / 2
    set L := lcmUpTo (2 * k + 1)
    have hlhs : polyNorm1 ((L : Polynomial ℤ) * xd ^ k * rVal ^ (2 * k)) ≤
        L * xDen ^ k * (cDen + cNum + cNum) ^ (2 * k) := by
      have h1 := polyNorm1_mul_le ((L : Polynomial ℤ) * xd ^ k) (rVal ^ (2 * k))
      have h2 := polyNorm1_mul_le (L : Polynomial ℤ) (xd ^ k)
      rw [polyNorm1_natCast] at h2
      have hxd_k : polyNorm1 (xd ^ k) ≤ xDen ^ k := by simpa [hxd] using polyNorm1_pow_le xd k
      have hr_2k : polyNorm1 (rVal ^ (2 * k)) ≤ (cDen + cNum + cNum) ^ (2 * k) :=
        (polyNorm1_pow_le rVal (2 * k)).trans (Nat.pow_le_pow_left hr (2 * k))
      exact h1.trans (Nat.mul_le_mul (h2.trans (Nat.mul_le_mul_left L hxd_k)) hr_2k)
    have hrhs : polyNorm1 (lIntWeighted L 0 (convQuad q0 q1 q2 k)) ≤
        L * (xDen * (cDen + cNum + cNum) ^ 2 +
          4 * cDen * (cDen + cNum + cNum) * (x0.natAbs + x1.natAbs) +
          4 * cDen ^ 2 * xDen) ^ k := by
      calc polyNorm1 (lIntWeighted L 0 (convQuad q0 q1 q2 k))
          ≤ L * listPolyNorm1 (convQuad q0 q1 q2 k) := polyNorm1_lIntWeighted_le _ _ _
        _ ≤ L * (polyNorm1 q0 + polyNorm1 q1 + polyNorm1 q2) ^ k :=
            Nat.mul_le_mul_left _ (listPolyNorm1_convQuad_le q0 q1 q2 k)
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqSum k)
    exact (polyNorm1_sub_le _ _).trans (Nat.add_le_add hlhs hrhs)
  · simp only [beq_iff_eq, hm, ↓reduceIte]
    set k := m / 2
    set L1 := lcmUpTo (2 * k + 1)
    set L2 := lcmUpTo (2 * (k + 1) + 1)
    have hlhs : polyNorm1 ((L1 : Polynomial ℤ) * (L2 : Polynomial ℤ) * xd ^ (2 * k + 1) *
        rVal ^ (4 * k + 2)) ≤
        L1 * L2 * xDen ^ (2 * k + 1) * (cDen + cNum + cNum) ^ (4 * k + 2) := by
      have h1 := polyNorm1_mul_le ((L1 : Polynomial ℤ) * (L2 : Polynomial ℤ) * xd ^ (2 * k + 1))
        (rVal ^ (4 * k + 2))
      have h2 := polyNorm1_mul_le ((L1 : Polynomial ℤ) * (L2 : Polynomial ℤ)) (xd ^ (2 * k + 1))
      have h3 := polyNorm1_mul_le (L1 : Polynomial ℤ) (L2 : Polynomial ℤ)
      rw [polyNorm1_natCast, polyNorm1_natCast] at h3
      have hxd_p : polyNorm1 (xd ^ (2 * k + 1)) ≤ xDen ^ (2 * k + 1) := by
        simpa [hxd] using polyNorm1_pow_le xd (2 * k + 1)
      have hr_p : polyNorm1 (rVal ^ (4 * k + 2)) ≤ (cDen + cNum + cNum) ^ (4 * k + 2) :=
        (polyNorm1_pow_le rVal (4 * k + 2)).trans (Nat.pow_le_pow_left hr (4 * k + 2))
      exact h1.trans (Nat.mul_le_mul (h2.trans (Nat.mul_le_mul h3 hxd_p)) hr_p)
    have hi1 : polyNorm1 (lIntWeighted L1 0 (convQuad q0 q1 q2 k)) ≤
        L1 * (xDen * (cDen + cNum + cNum) ^ 2 +
          4 * cDen * (cDen + cNum + cNum) * (x0.natAbs + x1.natAbs) +
          4 * cDen ^ 2 * xDen) ^ k :=
      (polyNorm1_lIntWeighted_le _ _ _).trans
        (Nat.mul_le_mul_left _ ((listPolyNorm1_convQuad_le q0 q1 q2 k).trans
          (Nat.pow_le_pow_left hqSum k)))
    have hi2 : polyNorm1 (lIntWeighted L2 0 (convQuad q0 q1 q2 (k + 1))) ≤
        L2 * (xDen * (cDen + cNum + cNum) ^ 2 +
          4 * cDen * (cDen + cNum + cNum) * (x0.natAbs + x1.natAbs) +
          4 * cDen ^ 2 * xDen) ^ (k + 1) :=
      (polyNorm1_lIntWeighted_le _ _ _).trans
        (Nat.mul_le_mul_left _ ((listPolyNorm1_convQuad_le q0 q1 q2 (k + 1)).trans
          (Nat.pow_le_pow_left hqSum (k + 1))))
    have hrhs := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul hi1 hi2)
    exact (polyNorm1_sub_le _ _).trans (Nat.add_le_add hlhs hrhs)

/-- Polymorphic cleared-integer Origin margin expression (used over `Polynomial ℤ` and `ℝ`). -/
def originMarginGen {α : Type*} [CommRing α]
    (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) (a : α) : α :=
  let m := n - 1
  let cd : α := (cDen : α)
  let cn : α := (cNum : α)
  let xd : α := (xDen : α)
  let mn : α := (mNum : α)
  let md : α := (mDen : α)
  let rVal : α := cd - cn * a + cn * a ^ 2
  let xVal : α := (x0 : α) + (x1 : α) * a
  let omx : α := xd - xVal
  let aBig : α := 1 + (m : α) * a ^ 2
  let brVal : α := a * ((n : α) * rVal ^ 2 - (m : α) * cd ^ 2)
  let dpVal : α := cd * rVal * aBig - brVal
  let krVal : α := xd * dpVal ^ 2 + cd * rVal * aBig * brVal * omx
  let oq0 : α := xd * rVal ^ 2
  let oq1 : α := -(2 * cd * a * rVal * xVal)
  let oq2 : α := cd ^ 2 * xd * a ^ 2
  if (n - 2) % 2 = 0 then
    let k := (n - 2) / 2
    let L := lcmUpTo (2 * k + 2)
    let intRm1 := lIntWeighted L 1 (convQuad oq0 oq1 oq2 k)
    let lhs := (L : α) * (n : α) * xd ^ k * dpVal * rVal ^ n
    let krS := (L : α) * cd ^ (2 * k) * xd ^ (k - 1) * krVal
    let t2 := (n : α) * (m : α) * cd ^ 2 * a ^ 2 * dpVal * intRm1
    lhs - (krS + t2)
  else
    let k := (n - 3) / 2
    let L := lcmUpTo (2 * k + 3)
    let qk1 := convQuad oq0 oq1 oq2 (k - 1)
    let b0 : α := xd * md * rVal ^ 3
    let b1 : α := cd * rVal ^ 2 * a * (-(3 * xd * md) + (3 * md + 2 * mn) * omx)
    let b2 : α := 3 * cd ^ 2 * md * rVal * a ^ 2 * xVal
    let b3 : α := -(cd ^ 3 * xd * md * a ^ 3)
    let intRm1 := lIntWeighted L 1 (convCubic b0 b1 b2 b3 qk1)
    let lhs := (L : α) * (n : α) * xd ^ k * md * dpVal * rVal ^ n
    let krS := (L : α) * cd ^ (2 * k + 1) * xd ^ (k - 1) * md * krVal
    let t2 := (n : α) * (m : α) * cd ^ 2 * a ^ 2 * dpVal * intRm1
    lhs - (krS + t2)

/-- Pure core-`ℤ` evaluator for Origin margin (zero Mathlib typeclasses in kernel reduction). -/
def originMarginEvalZ (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) (a : ℤ) : ℤ :=
  let m := n - 1
  let cd : ℤ := (cDen : ℤ)
  let cn : ℤ := (cNum : ℤ)
  let xd : ℤ := (xDen : ℤ)
  let mn : ℤ := (mNum : ℤ)
  let md : ℤ := (mDen : ℤ)
  let rVal : ℤ := cd - cn * a + cn * a ^ 2
  let xVal : ℤ := x0 + x1 * a
  let omx : ℤ := xd - xVal
  let aBig : ℤ := 1 + (m : ℤ) * a ^ 2
  let brVal : ℤ := a * ((n : ℤ) * rVal ^ 2 - (m : ℤ) * cd ^ 2)
  let dpVal : ℤ := cd * rVal * aBig - brVal
  let krVal : ℤ := xd * dpVal ^ 2 + cd * rVal * aBig * brVal * omx
  let oq0 : ℤ := xd * rVal ^ 2
  let oq1 : ℤ := -(2 * cd * a * rVal * xVal)
  let oq2 : ℤ := cd ^ 2 * xd * a ^ 2
  if (n - 2) % 2 == 0 then
    let k := (n - 2) / 2
    let L := lcmUpTo (2 * k + 2)
    let intRm1 := lIntWeightedZ L 1 (convQuad oq0 oq1 oq2 k)
    let lhs := (L : ℤ) * (n : ℤ) * xd ^ k * dpVal * rVal ^ n
    let krS := (L : ℤ) * cd ^ (2 * k) * xd ^ (k - 1) * krVal
    let t2 := (n : ℤ) * (m : ℤ) * cd ^ 2 * a ^ 2 * dpVal * intRm1
    lhs - (krS + t2)
  else
    let k := (n - 3) / 2
    let L := lcmUpTo (2 * k + 3)
    let qk1 := convQuad oq0 oq1 oq2 (k - 1)
    let b0 : ℤ := xd * md * rVal ^ 3
    let b1 : ℤ := cd * rVal ^ 2 * a * (-(3 * xd * md) + (3 * md + 2 * mn) * omx)
    let b2 : ℤ := 3 * cd ^ 2 * md * rVal * a ^ 2 * xVal
    let b3 : ℤ := -(cd ^ 3 * xd * md * a ^ 3)
    let intRm1 := lIntWeightedZ L 1 (convCubic b0 b1 b2 b3 qk1)
    let lhs := (L : ℤ) * (n : ℤ) * xd ^ k * md * dpVal * rVal ^ n
    let krS := (L : ℤ) * cd ^ (2 * k + 1) * xd ^ (k - 1) * md * krVal
    let t2 := (n : ℤ) * (m : ℤ) * cd ^ 2 * a ^ 2 * dpVal * intRm1
    lhs - (krS + t2)

/-- Cleared-integer Origin margin polynomial in `Polynomial ℤ`. -/
noncomputable def originMarginPoly (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) :
    Polynomial ℤ :=
  originMarginGen n cNum cDen x0 x1 xDen mNum mDen X

/-- Computable `ℕ` upper bound on `polyNorm1 (originMarginPoly ...)`. -/
def originMarginBound (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) : ℕ :=
  let m := n - 1
  let rNorm := cDen + cNum + cNum
  let xNorm := x0.natAbs + x1.natAbs
  let omxNorm := xDen + xNorm
  let aNorm := 1 + m
  let brNorm := n * rNorm ^ 2 + m * cDen ^ 2
  let dpNorm := cDen * rNorm * aNorm + brNorm
  let krNorm := xDen * dpNorm ^ 2 + cDen * rNorm * aNorm * brNorm * omxNorm
  let oq0Norm := xDen * rNorm ^ 2
  let oq1Norm := 2 * cDen * rNorm * xNorm
  let oq2Norm := cDen ^ 2 * xDen
  let oqSum := oq0Norm + oq1Norm + oq2Norm
  if (n - 2) % 2 == 0 then
    let k := (n - 2) / 2
    let L := lcmUpTo (2 * k + 2)
    let intNorm := L * oqSum ^ k
    let lhsNorm := L * n * xDen ^ k * dpNorm * rNorm ^ n
    let krSNorm := L * cDen ^ (2 * k) * xDen ^ (k - 1) * krNorm
    let t2Norm := n * m * cDen ^ 2 * dpNorm * intNorm
    lhsNorm + (krSNorm + t2Norm)
  else
    let k := (n - 3) / 2
    let L := lcmUpTo (2 * k + 3)
    let b0Norm := xDen * mDen * rNorm ^ 3
    let b1Norm := cDen * rNorm ^ 2 * (3 * xDen * mDen + (3 * mDen + 2 * mNum) * omxNorm)
    let b2Norm := 3 * cDen ^ 2 * mDen * rNorm * xNorm
    let b3Norm := cDen ^ 3 * xDen * mDen
    let intNorm := L * ((b0Norm + b1Norm + b2Norm + b3Norm) * oqSum ^ (k - 1))
    let lhsNorm := L * n * xDen ^ k * mDen * dpNorm * rNorm ^ n
    let krSNorm := L * cDen ^ (2 * k + 1) * xDen ^ (k - 1) * mDen * krNorm
    let t2Norm := n * m * cDen ^ 2 * dpNorm * intNorm
    lhsNorm + (krSNorm + t2Norm)

theorem originMarginGen_map {α β : Type*} [CommRing α] [CommRing β] (f : α →+* β)
    (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) (a : α) :
    f (originMarginGen n cNum cDen x0 x1 xDen mNum mDen a) =
      originMarginGen n cNum cDen x0 x1 xDen mNum mDen (f a) := by
  unfold originMarginGen
  dsimp only
  by_cases hn2 : (n - 2) % 2 = 0
  · simp only [hn2, ↓reduceIte, map_sub, map_add, map_mul, map_neg, map_pow, map_natCast,
      map_intCast, map_one, map_ofNat, lIntWeighted_map, convQuad_map]
  · simp only [hn2, ↓reduceIte, map_sub, map_add, map_mul, map_neg, map_pow, map_natCast,
      map_intCast, map_one, map_ofNat, lIntWeighted_map, convQuad_map, convCubic_map]

theorem originMarginPoly_eval (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) (B : ℤ) :
    (originMarginPoly n cNum cDen x0 x1 xDen mNum mDen).eval B =
      originMarginEvalZ n cNum cDen x0 x1 xDen mNum mDen B := by
  have h := originMarginGen_map (Polynomial.evalRingHom B) n cNum cDen x0 x1 xDen mNum mDen X
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at h
  change (originMarginPoly n cNum cDen x0 x1 xDen mNum mDen).eval B =
    originMarginGen n cNum cDen x0 x1 xDen mNum mDen B at h
  rw [h]
  unfold originMarginGen originMarginEvalZ
  dsimp only
  by_cases hn2 : (n - 2) % 2 = 0
  · simp [hn2, lIntWeightedZ_eq]
  · simp [hn2, lIntWeightedZ_eq]

theorem originMarginPoly_aeval (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) (a : ℝ) :
    Polynomial.aeval a (originMarginPoly n cNum cDen x0 x1 xDen mNum mDen) =
      originMarginGen n cNum cDen x0 x1 xDen mNum mDen a := by
  have h := originMarginGen_map (Polynomial.aeval a : Polynomial ℤ →ₐ[ℤ] ℝ).toRingHom
    n cNum cDen x0 x1 xDen mNum mDen X
  simpa [originMarginPoly] using h

private theorem polyNorm1_mul_X_pow (P : Polynomial ℤ) (k : ℕ) :
    polyNorm1 (P * X ^ k) = polyNorm1 P := by
  rw [mul_comm, polyNorm1_X_pow_mul]

theorem polyNorm1_originMarginPoly_le (n cNum cDen : ℕ) (x0 x1 : ℤ) (xDen mNum mDen : ℕ) :
    polyNorm1 (originMarginPoly n cNum cDen x0 x1 xDen mNum mDen) ≤
      originMarginBound n cNum cDen x0 x1 xDen mNum mDen := by
  unfold originMarginPoly originMarginGen originMarginBound
  dsimp only
  set m := n - 1
  set cd : Polynomial ℤ := (cDen : Polynomial ℤ)
  set cn : Polynomial ℤ := (cNum : Polynomial ℤ)
  set xd : Polynomial ℤ := (xDen : Polynomial ℤ)
  set mn : Polynomial ℤ := (mNum : Polynomial ℤ)
  set md : Polynomial ℤ := (mDen : Polynomial ℤ)
  set rVal : Polynomial ℤ := cd - cn * X + cn * X ^ 2
  set xVal : Polynomial ℤ := (x0 : Polynomial ℤ) + (x1 : Polynomial ℤ) * X
  set omx : Polynomial ℤ := xd - xVal
  set aBig : Polynomial ℤ := 1 + (m : Polynomial ℤ) * X ^ 2
  set brVal : Polynomial ℤ := X * ((n : Polynomial ℤ) * rVal ^ 2 - (m : Polynomial ℤ) * cd ^ 2)
  set dpVal : Polynomial ℤ := cd * rVal * aBig - brVal
  set krVal : Polynomial ℤ := xd * dpVal ^ 2 + cd * rVal * aBig * brVal * omx
  set oq0 : Polynomial ℤ := xd * rVal ^ 2
  set oq1 : Polynomial ℤ := -(2 * cd * X * rVal * xVal)
  set oq2 : Polynomial ℤ := cd ^ 2 * xd * X ^ 2
  set rNorm := cDen + cNum + cNum
  set xNorm := x0.natAbs + x1.natAbs
  set omxNorm := xDen + xNorm
  set aNorm := 1 + m
  set brNorm := n * rNorm ^ 2 + m * cDen ^ 2
  set dpNorm := cDen * rNorm * aNorm + brNorm
  set krNorm := xDen * dpNorm ^ 2 + cDen * rNorm * aNorm * brNorm * omxNorm
  set oqSum := xDen * rNorm ^ 2 + 2 * cDen * rNorm * xNorm + cDen ^ 2 * xDen
  have hcd : polyNorm1 cd = cDen := polyNorm1_natCast cDen
  have hcn : polyNorm1 cn = cNum := polyNorm1_natCast cNum
  have hxd : polyNorm1 xd = xDen := polyNorm1_natCast xDen
  have hmn : polyNorm1 mn = mNum := polyNorm1_natCast mNum
  have hmd : polyNorm1 md = mDen := polyNorm1_natCast mDen
  have hr : polyNorm1 rVal ≤ rNorm := by
    have h1 := polyNorm1_add_le (cd - cn * X) (cn * X ^ 2)
    have h2 := polyNorm1_sub_le cd (cn * X)
    have h3 : polyNorm1 (cn * X) ≤ cNum := by
      simpa [hcn, polyNorm1_X] using polyNorm1_mul_le cn X
    have h4 : polyNorm1 (cn * X ^ 2) = cNum := by
      rw [polyNorm1_mul_X_pow, hcn]
    dsimp only [rVal, rNorm]
    omega
  have hx : polyNorm1 xVal ≤ xNorm := by
    have h1 := polyNorm1_add_le (x0 : Polynomial ℤ) ((x1 : Polynomial ℤ) * X)
    have h2 : polyNorm1 ((x1 : Polynomial ℤ) * X) ≤ x1.natAbs := by
      simpa [polyNorm1_intCast, polyNorm1_X] using polyNorm1_mul_le (x1 : Polynomial ℤ) X
    rw [polyNorm1_intCast] at h1
    dsimp only [xVal, xNorm]
    omega
  have homx : polyNorm1 omx ≤ omxNorm := by
    have h1 := polyNorm1_sub_le xd xVal
    rw [hxd] at h1
    exact h1.trans (Nat.add_le_add_left hx xDen)
  have haBig : polyNorm1 aBig ≤ aNorm := by
    have h1 := polyNorm1_add_le (1 : Polynomial ℤ) ((m : Polynomial ℤ) * X ^ 2)
    rw [polyNorm1_one, polyNorm1_mul_X_pow, polyNorm1_natCast] at h1
    exact h1
  have hbr : polyNorm1 brVal ≤ brNorm := by
    rw [polyNorm1_X_mul]
    have h1 := polyNorm1_sub_le ((n : Polynomial ℤ) * rVal ^ 2) ((m : Polynomial ℤ) * cd ^ 2)
    have h2 : polyNorm1 ((n : Polynomial ℤ) * rVal ^ 2) ≤ n * rNorm ^ 2 := by
      calc polyNorm1 ((n : Polynomial ℤ) * rVal ^ 2)
          ≤ polyNorm1 (n : Polynomial ℤ) * polyNorm1 (rVal ^ 2) := polyNorm1_mul_le _ _
        _ ≤ n * rNorm ^ 2 := by
            rw [polyNorm1_natCast]
            exact Nat.mul_le_mul_left n ((polyNorm1_pow_le rVal 2).trans (Nat.pow_le_pow_left hr 2))
    have h3 : polyNorm1 ((m : Polynomial ℤ) * cd ^ 2) ≤ m * cDen ^ 2 := by
      calc polyNorm1 ((m : Polynomial ℤ) * cd ^ 2)
          ≤ polyNorm1 (m : Polynomial ℤ) * polyNorm1 (cd ^ 2) := polyNorm1_mul_le _ _
        _ ≤ m * cDen ^ 2 := by
            rw [polyNorm1_natCast]
            exact Nat.mul_le_mul_left m (by simpa [hcd] using polyNorm1_pow_le cd 2)
    exact h1.trans (Nat.add_le_add h2 h3)
  have hcdra : polyNorm1 (cd * rVal * aBig) ≤ cDen * rNorm * aNorm := by
    have h1 := polyNorm1_mul_le (cd * rVal) aBig
    have h2 : polyNorm1 (cd * rVal) ≤ cDen * rNorm := by
      have hm := polyNorm1_mul_le cd rVal
      rw [hcd] at hm
      exact hm.trans (Nat.mul_le_mul_left cDen hr)
    exact h1.trans (Nat.mul_le_mul h2 haBig)
  have hdp : polyNorm1 dpVal ≤ dpNorm :=
    (polyNorm1_sub_le _ _).trans (Nat.add_le_add hcdra hbr)
  have hkr : polyNorm1 krVal ≤ krNorm := by
    have h1 : polyNorm1 (xd * dpVal ^ 2) ≤ xDen * dpNorm ^ 2 := by
      have hm := polyNorm1_mul_le xd (dpVal ^ 2)
      rw [hxd] at hm
      exact hm.trans (Nat.mul_le_mul_left xDen
        ((polyNorm1_pow_le dpVal 2).trans (Nat.pow_le_pow_left hdp 2)))
    have h2 : polyNorm1 (cd * rVal * aBig * brVal * omx) ≤
        cDen * rNorm * aNorm * brNorm * omxNorm :=
      (polyNorm1_mul_le _ _).trans
        (Nat.mul_le_mul ((polyNorm1_mul_le _ _).trans (Nat.mul_le_mul hcdra hbr)) homx)
    exact (polyNorm1_add_le _ _).trans (Nat.add_le_add h1 h2)
  have hoq0 : polyNorm1 oq0 ≤ xDen * rNorm ^ 2 := by
    have hm := polyNorm1_mul_le xd (rVal ^ 2)
    rw [hxd] at hm
    exact hm.trans (Nat.mul_le_mul_left xDen
      ((polyNorm1_pow_le rVal 2).trans (Nat.pow_le_pow_left hr 2)))
  have hoq1 : polyNorm1 oq1 ≤ 2 * cDen * rNorm * xNorm := by
    rw [polyNorm1_neg]
    have h2n : polyNorm1 (2 : Polynomial ℤ) = 2 := polyNorm1_two
    have h1 := polyNorm1_mul_le (2 * cd * X * rVal) xVal
    have h2 := polyNorm1_mul_le (2 * cd * X) rVal
    have h3 : polyNorm1 (2 * cd * X) ≤ 2 * cDen := by
      have ha := polyNorm1_mul_le (2 * cd) X
      have hb := polyNorm1_mul_le (2 : Polynomial ℤ) cd
      rw [polyNorm1_X, mul_one] at ha
      rw [h2n, hcd] at hb
      exact ha.trans hb
    exact h1.trans (Nat.mul_le_mul (h2.trans (Nat.mul_le_mul h3 hr)) hx)
  have hoq2 : polyNorm1 oq2 ≤ cDen ^ 2 * xDen := by
    rw [polyNorm1_mul_X_pow]
    have h1 := polyNorm1_mul_le (cd ^ 2) xd
    have h2 : polyNorm1 (cd ^ 2) ≤ cDen ^ 2 := by simpa [hcd] using polyNorm1_pow_le cd 2
    rw [hxd] at h1
    exact h1.trans (Nat.mul_le_mul_right xDen h2)
  have hoqSum : polyNorm1 oq0 + polyNorm1 oq1 + polyNorm1 oq2 ≤ oqSum :=
    Nat.add_le_add (Nat.add_le_add hoq0 hoq1) hoq2
  by_cases hn2 : (n - 2) % 2 = 0
  · simp only [beq_iff_eq, hn2, ↓reduceIte]
    set k := (n - 2) / 2
    set L := lcmUpTo (2 * k + 2)
    have hint : polyNorm1 (lIntWeighted L 1 (convQuad oq0 oq1 oq2 k)) ≤ L * oqSum ^ k :=
      (polyNorm1_lIntWeighted_le _ _ _).trans
        (Nat.mul_le_mul_left L ((listPolyNorm1_convQuad_le oq0 oq1 oq2 k).trans
          (Nat.pow_le_pow_left hoqSum k)))
    have hlhs : polyNorm1 ((L : Polynomial ℤ) * (n : Polynomial ℤ) * xd ^ k * dpVal * rVal ^ n) ≤
        L * n * xDen ^ k * dpNorm * rNorm ^ n := by
      have hLn : polyNorm1 ((L : Polynomial ℤ) * (n : Polynomial ℤ)) ≤ L * n := by
        simpa [polyNorm1_natCast] using polyNorm1_mul_le (L : Polynomial ℤ) (n : Polynomial ℤ)
      have hxd_k : polyNorm1 (xd ^ k) ≤ xDen ^ k := by simpa [hxd] using polyNorm1_pow_le xd k
      have hr_n : polyNorm1 (rVal ^ n) ≤ rNorm ^ n :=
        (polyNorm1_pow_le rVal n).trans (Nat.pow_le_pow_left hr n)
      have h1 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul hLn hxd_k)
      have h2 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h1 hdp)
      exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h2 hr_n)
    have hkrS : polyNorm1 ((L : Polynomial ℤ) * cd ^ (2 * k) * xd ^ (k - 1) * krVal) ≤
        L * cDen ^ (2 * k) * xDen ^ (k - 1) * krNorm := by
      have hcd_p : polyNorm1 (cd ^ (2 * k)) ≤ cDen ^ (2 * k) := by
        simpa [hcd] using polyNorm1_pow_le cd (2 * k)
      have hxd_p : polyNorm1 (xd ^ (k - 1)) ≤ xDen ^ (k - 1) := by
        simpa [hxd] using polyNorm1_pow_le xd (k - 1)
      have h1 : polyNorm1 ((L : Polynomial ℤ) * cd ^ (2 * k)) ≤ L * cDen ^ (2 * k) := by
        have hm := polyNorm1_mul_le (L : Polynomial ℤ) (cd ^ (2 * k))
        rw [polyNorm1_natCast] at hm
        exact hm.trans (Nat.mul_le_mul_left L hcd_p)
      have h2 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h1 hxd_p)
      exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h2 hkr)
    have ht2 : polyNorm1 ((n : Polynomial ℤ) * (m : Polynomial ℤ) * cd ^ 2 * X ^ 2 * dpVal *
        lIntWeighted L 1 (convQuad oq0 oq1 oq2 k)) ≤
        n * m * cDen ^ 2 * dpNorm * (L * oqSum ^ k) := by
      have hnm : polyNorm1 ((n : Polynomial ℤ) * (m : Polynomial ℤ)) ≤ n * m := by
        simpa [polyNorm1_natCast] using polyNorm1_mul_le (n : Polynomial ℤ) (m : Polynomial ℤ)
      have hcd2 : polyNorm1 (cd ^ 2) ≤ cDen ^ 2 := by simpa [hcd] using polyNorm1_pow_le cd 2
      have h1 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul hnm hcd2)
      have h2 : polyNorm1 ((n : Polynomial ℤ) * (m : Polynomial ℤ) * cd ^ 2 * X ^ 2) ≤
          n * m * cDen ^ 2 := by rw [polyNorm1_mul_X_pow]; exact h1
      have h3 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h2 hdp)
      exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h3 hint)
    exact (polyNorm1_sub_le _ _).trans (Nat.add_le_add hlhs ((polyNorm1_add_le _ _).trans
      (Nat.add_le_add hkrS ht2)))
  · simp only [beq_iff_eq, hn2, ↓reduceIte]
    set k := (n - 3) / 2
    set L := lcmUpTo (2 * k + 3)
    set b0 : Polynomial ℤ := xd * md * rVal ^ 3
    set b1 : Polynomial ℤ := cd * rVal ^ 2 * X * (-(3 * xd * md) + (3 * md + 2 * mn) * omx)
    set b2 : Polynomial ℤ := 3 * cd ^ 2 * md * rVal * X ^ 2 * xVal
    set b3 : Polynomial ℤ := -(cd ^ 3 * xd * md * X ^ 3)
    have h2n : polyNorm1 (2 : Polynomial ℤ) = 2 := polyNorm1_two
    have h3n : polyNorm1 (3 : Polynomial ℤ) = 3 := polyNorm1_three
    have hb0 : polyNorm1 b0 ≤ xDen * mDen * rNorm ^ 3 := by
      have h1 : polyNorm1 (xd * md) ≤ xDen * mDen := by
        simpa [hxd, hmd] using polyNorm1_mul_le xd md
      have h2 : polyNorm1 (rVal ^ 3) ≤ rNorm ^ 3 :=
        (polyNorm1_pow_le rVal 3).trans (Nat.pow_le_pow_left hr 3)
      exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h1 h2)
    have hb1 : polyNorm1 b1 ≤
        cDen * rNorm ^ 2 * (3 * xDen * mDen + (3 * mDen + 2 * mNum) * omxNorm) := by
      have hleft : polyNorm1 (cd * rVal ^ 2 * X) ≤ cDen * rNorm ^ 2 := by
        rw [show cd * rVal ^ 2 * X = cd * rVal ^ 2 * X ^ 1 by simp, polyNorm1_mul_X_pow]
        have hm := polyNorm1_mul_le cd (rVal ^ 2)
        rw [hcd] at hm
        exact hm.trans (Nat.mul_le_mul_left cDen
          ((polyNorm1_pow_le rVal 2).trans (Nat.pow_le_pow_left hr 2)))
      have hr1 : polyNorm1 (-(3 * xd * md)) ≤ 3 * xDen * mDen := by
        rw [polyNorm1_neg]
        have ha := polyNorm1_mul_le (3 * xd) md
        have hb := polyNorm1_mul_le (3 : Polynomial ℤ) xd
        rw [h3n, hxd] at hb; rw [hmd] at ha
        exact ha.trans (Nat.mul_le_mul_right mDen hb)
      have hr2 : polyNorm1 ((3 * md + 2 * mn) * omx) ≤ (3 * mDen + 2 * mNum) * omxNorm := by
        have h3m : polyNorm1 (3 * md) ≤ 3 * mDen := by
          simpa [h3n, hmd] using polyNorm1_mul_le (3 : Polynomial ℤ) md
        have h2m : polyNorm1 (2 * mn) ≤ 2 * mNum := by
          simpa [h2n, hmn] using polyNorm1_mul_le (2 : Polynomial ℤ) mn
        exact (polyNorm1_mul_le _ _).trans
          (Nat.mul_le_mul ((polyNorm1_add_le _ _).trans (Nat.add_le_add h3m h2m)) homx)
      exact (polyNorm1_mul_le _ _).trans
        (Nat.mul_le_mul hleft ((polyNorm1_add_le _ _).trans (Nat.add_le_add hr1 hr2)))
    have hb2 : polyNorm1 b2 ≤ 3 * cDen ^ 2 * mDen * rNorm * xNorm := by
      have hcd2 : polyNorm1 (cd ^ 2) ≤ cDen ^ 2 := by simpa [hcd] using polyNorm1_pow_le cd 2
      have h1 : polyNorm1 (3 * cd ^ 2) ≤ 3 * cDen ^ 2 := by
        have hm := polyNorm1_mul_le (3 : Polynomial ℤ) (cd ^ 2)
        rw [h3n] at hm
        exact hm.trans (Nat.mul_le_mul_left 3 hcd2)
      have h2 : polyNorm1 (3 * cd ^ 2 * md) ≤ 3 * cDen ^ 2 * mDen := by
        have hm := polyNorm1_mul_le (3 * cd ^ 2) md
        rw [hmd] at hm
        exact hm.trans (Nat.mul_le_mul_right mDen h1)
      have h3 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h2 hr)
      have h4 : polyNorm1 (3 * cd ^ 2 * md * rVal * X ^ 2) ≤ 3 * cDen ^ 2 * mDen * rNorm := by
        rw [polyNorm1_mul_X_pow]; exact h3
      exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h4 hx)
    have hb3 : polyNorm1 b3 ≤ cDen ^ 3 * xDen * mDen := by
      rw [polyNorm1_neg, polyNorm1_mul_X_pow]
      have hcd3 : polyNorm1 (cd ^ 3) ≤ cDen ^ 3 := by simpa [hcd] using polyNorm1_pow_le cd 3
      have h1 : polyNorm1 (cd ^ 3 * xd) ≤ cDen ^ 3 * xDen := by
        have hm := polyNorm1_mul_le (cd ^ 3) xd
        rw [hxd] at hm
        exact hm.trans (Nat.mul_le_mul_right xDen hcd3)
      have hm := polyNorm1_mul_le (cd ^ 3 * xd) md
      rw [hmd] at hm
      exact hm.trans (Nat.mul_le_mul_right mDen h1)
    have hint : polyNorm1 (lIntWeighted L 1 (convCubic b0 b1 b2 b3 (convQuad oq0 oq1 oq2 (k - 1)))) ≤
        L * ((xDen * mDen * rNorm ^ 3 +
          cDen * rNorm ^ 2 * (3 * xDen * mDen + (3 * mDen + 2 * mNum) * omxNorm) +
          3 * cDen ^ 2 * mDen * rNorm * xNorm + cDen ^ 3 * xDen * mDen) * oqSum ^ (k - 1)) := by
      have hqk : listPolyNorm1 (convQuad oq0 oq1 oq2 (k - 1)) ≤ oqSum ^ (k - 1) :=
        (listPolyNorm1_convQuad_le oq0 oq1 oq2 (k - 1)).trans (Nat.pow_le_pow_left hoqSum (k - 1))
      have hbSum : polyNorm1 b0 + polyNorm1 b1 + polyNorm1 b2 + polyNorm1 b3 ≤
          xDen * mDen * rNorm ^ 3 +
          cDen * rNorm ^ 2 * (3 * xDen * mDen + (3 * mDen + 2 * mNum) * omxNorm) +
          3 * cDen ^ 2 * mDen * rNorm * xNorm + cDen ^ 3 * xDen * mDen :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb0 hb1) hb2) hb3
      exact (polyNorm1_lIntWeighted_le _ _ _).trans
        (Nat.mul_le_mul_left L ((listPolyNorm1_convCubic_le b0 b1 b2 b3 _).trans
          (Nat.mul_le_mul hbSum hqk)))
    have hlhs : polyNorm1 ((L : Polynomial ℤ) * (n : Polynomial ℤ) * xd ^ k * md * dpVal * rVal ^ n) ≤
        L * n * xDen ^ k * mDen * dpNorm * rNorm ^ n := by
      have hLn : polyNorm1 ((L : Polynomial ℤ) * (n : Polynomial ℤ)) ≤ L * n := by
        simpa [polyNorm1_natCast] using polyNorm1_mul_le (L : Polynomial ℤ) (n : Polynomial ℤ)
      have hxd_k : polyNorm1 (xd ^ k) ≤ xDen ^ k := by simpa [hxd] using polyNorm1_pow_le xd k
      have hr_n : polyNorm1 (rVal ^ n) ≤ rNorm ^ n :=
        (polyNorm1_pow_le rVal n).trans (Nat.pow_le_pow_left hr n)
      have h1 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul hLn hxd_k)
      have h2 : polyNorm1 ((L : Polynomial ℤ) * (n : Polynomial ℤ) * xd ^ k * md) ≤
          L * n * xDen ^ k * mDen := by
        have hm := polyNorm1_mul_le ((L : Polynomial ℤ) * (n : Polynomial ℤ) * xd ^ k) md
        rw [hmd] at hm
        exact hm.trans (Nat.mul_le_mul_right mDen h1)
      have h3 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h2 hdp)
      exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h3 hr_n)
    have hkrS : polyNorm1 ((L : Polynomial ℤ) * cd ^ (2 * k + 1) * xd ^ (k - 1) * md * krVal) ≤
        L * cDen ^ (2 * k + 1) * xDen ^ (k - 1) * mDen * krNorm := by
      have hcd_p : polyNorm1 (cd ^ (2 * k + 1)) ≤ cDen ^ (2 * k + 1) := by
        simpa [hcd] using polyNorm1_pow_le cd (2 * k + 1)
      have hxd_p : polyNorm1 (xd ^ (k - 1)) ≤ xDen ^ (k - 1) := by
        simpa [hxd] using polyNorm1_pow_le xd (k - 1)
      have h1 : polyNorm1 ((L : Polynomial ℤ) * cd ^ (2 * k + 1)) ≤ L * cDen ^ (2 * k + 1) := by
        have hm := polyNorm1_mul_le (L : Polynomial ℤ) (cd ^ (2 * k + 1))
        rw [polyNorm1_natCast] at hm
        exact hm.trans (Nat.mul_le_mul_left L hcd_p)
      have h2 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h1 hxd_p)
      have h3 : polyNorm1 ((L : Polynomial ℤ) * cd ^ (2 * k + 1) * xd ^ (k - 1) * md) ≤
          L * cDen ^ (2 * k + 1) * xDen ^ (k - 1) * mDen := by
        have hm := polyNorm1_mul_le ((L : Polynomial ℤ) * cd ^ (2 * k + 1) * xd ^ (k - 1)) md
        rw [hmd] at hm
        exact hm.trans (Nat.mul_le_mul_right mDen h2)
      exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h3 hkr)
    have ht2 : polyNorm1 ((n : Polynomial ℤ) * (m : Polynomial ℤ) * cd ^ 2 * X ^ 2 * dpVal *
        lIntWeighted L 1 (convCubic b0 b1 b2 b3 (convQuad oq0 oq1 oq2 (k - 1)))) ≤
        n * m * cDen ^ 2 * dpNorm *
          (L * ((xDen * mDen * rNorm ^ 3 +
            cDen * rNorm ^ 2 * (3 * xDen * mDen + (3 * mDen + 2 * mNum) * omxNorm) +
            3 * cDen ^ 2 * mDen * rNorm * xNorm + cDen ^ 3 * xDen * mDen) * oqSum ^ (k - 1))) := by
      have hnm : polyNorm1 ((n : Polynomial ℤ) * (m : Polynomial ℤ)) ≤ n * m := by
        simpa [polyNorm1_natCast] using polyNorm1_mul_le (n : Polynomial ℤ) (m : Polynomial ℤ)
      have hcd2 : polyNorm1 (cd ^ 2) ≤ cDen ^ 2 := by simpa [hcd] using polyNorm1_pow_le cd 2
      have h1 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul hnm hcd2)
      have h2 : polyNorm1 ((n : Polynomial ℤ) * (m : Polynomial ℤ) * cd ^ 2 * X ^ 2) ≤
          n * m * cDen ^ 2 := by rw [polyNorm1_mul_X_pow]; exact h1
      have h3 := (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h2 hdp)
      exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h3 hint)
    exact (polyNorm1_sub_le _ _).trans (Nat.add_le_add hlhs ((polyNorm1_add_le _ _).trans
      (Nat.add_le_add hkrS ht2)))

/-! ## Section 5: Analytic Inequalities (Cauchy–Schwarz, Secant Majorant, Channel Contradictions) -/

/-- Self-contained Cauchy–Schwarz inequality for continuous real functions on `[0, 1]`. -/
theorem intervalIntegral_mul_sq_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, f t * g t) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, f t ^ 2) * (∫ t in (0 : ℝ)..1, g t ^ 2) := by
  set A := ∫ t in (0 : ℝ)..1, f t ^ 2
  set B := ∫ t in (0 : ℝ)..1, f t * g t
  set C := ∫ t in (0 : ℝ)..1, g t ^ 2
  have hnonneg : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A - 2 * lam * B + C := by
    intro lam
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..1, (lam * f t - g t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
    have hexp : ∀ t : ℝ, (lam * f t - g t) ^ 2 =
        lam ^ 2 * f t ^ 2 - 2 * lam * (f t * g t) + g t ^ 2 := fun t => by ring
    simp_rw [hexp] at h1
    have hf2 : IntervalIntegrable (fun t => lam ^ 2 * f t ^ 2) volume 0 1 :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable 0 1
    have hfg : IntervalIntegrable (fun t => 2 * lam * (f t * g t)) volume 0 1 :=
      (continuous_const.mul (hf.mul hg)).intervalIntegrable 0 1
    have hg2 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 :=
      (hg.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hf2.sub hfg) hg2,
      intervalIntegral.integral_sub hf2 hfg,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h1
    exact h1
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hnonneg ((C + 1) / (2 * B))
      rw [← hAeq, mul_zero, zero_sub] at h1
      have h2 : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    rw [hB0, ← hAeq]; simp
  · have h1 := hnonneg (B / A)
    have hmul := mul_nonneg hApos.le h1
    have hid : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne'] <;> ring
    linarith

/-- Odd-`n` Origin channel secant majorant: for `u ≥ 0`, `δ ≥ 0`, `M ≥ 0` with `δ ≤ M^2`,
`(u^2 + δ)^(3/2) ≤ u^3 + (3/2) * u * δ + M * δ`. -/
theorem rpow_three_halves_add_le {u δ M : ℝ}
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hδM : δ ≤ M ^ 2) :
    (u ^ 2 + δ) ^ ((3 : ℝ) / 2) ≤ u ^ 3 + (3 / 2 : ℝ) * u * δ + M * δ := by
  set s := Real.sqrt (u ^ 2 + δ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = u ^ 2 + δ := Real.sq_sqrt (by positivity)
  have hrpow : (u ^ 2 + δ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    have h1 : (u ^ 2 + δ) ^ ((3 : ℝ) / 2) = ((u ^ 2 + δ) ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((u ^ 2 + δ) ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    rw [h1, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hu_le_s : u ≤ s := by nlinarith [hs_sq, hu, hs0, hδ]
  have hs_le_uM : s ≤ u + M := by nlinarith [hs_sq, hu, hs0, hM, hδM, mul_nonneg hu hM]
  have hu2_le : u ^ 2 * (s - u) ≤ (1 / 2 : ℝ) * u * δ := by
    have h1 : 0 ≤ (1 / 2 : ℝ) * u * (s - u) ^ 2 := by positivity
    have hid : (1 / 2 : ℝ) * u * δ - u ^ 2 * (s - u) = (1 / 2 : ℝ) * u * (s - u) ^ 2 := by
      linear_combination -(1 / 2 : ℝ) * u * hs_sq
    linarith
  have hcube : s ^ 3 - u ^ 3 = u ^ 2 * (s - u) + δ * s := by
    linear_combination s * hs_sq
  have hδs : δ * s ≤ δ * (u + M) := mul_le_mul_of_nonneg_left hs_le_uM hδ
  linarith [hcube, hu2_le, hδs]

/-- Monotonicity of `originQuad` in `xt` (decreasing in `xt`). -/
theorem originQuad_anti_x {a R x₁ x₂ t : ℝ} (hR : 0 < R) (ha0 : 0 ≤ a)
    (ht : 0 ≤ t) (hx : x₁ ≤ x₂) :
    originQuad a R x₂ t ≤ originQuad a R x₁ t := by
  unfold originQuad
  have hprod : 0 ≤ 2 * (a / R) * t := by positivity
  nlinarith

/-- Polar-channel contradiction for ALL degrees `n ≥ 4` (both even and odd `m = n - 1`):
if `1 ≤ ∫_0^1 (polarQuad a R xt t)^(m/2) dt`, `-1 ≤ xt ≤ xCut`, and `0 < polarMarginGen ... a`,
then `False`. -/
theorem polar_cut_contradiction {n cNum cDen : ℕ} {x0 x1 : ℤ} {xDen : ℕ} {a xt : ℝ}
    (hn : 4 ≤ n) (hcDen : 0 < cDen) (hxDen : 0 < xDen)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 < 1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a))
    (hxt_ge : -1 ≤ xt) (hxt_le : xt ≤ ((x0 : ℝ) + (x1 : ℝ) * a) / (xDen : ℝ))
    (hpol : 1 ≤ ∫ t in (0 : ℝ)..1,
      (polarQuad a (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) xt t) ^ (((n - 1 : ℕ) : ℝ) / 2))
    (hmargin : 0 < polarMarginGen n cNum cDen x0 x1 xDen a) :
    False := by
  set m := n - 1
  set R : ℝ := 1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)
  set xCut : ℝ := ((x0 : ℝ) + (x1 : ℝ) * a) / (xDen : ℝ)
  have hpol' : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2) := hpol
  have hcd_pos : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hxd_pos : (0 : ℝ) < (xDen : ℝ) := Nat.cast_pos.mpr hxDen
  set S : ℝ := (cDen : ℝ) ^ 2 * (xDen : ℝ)
  have hS_pos : 0 < S := by positivity
  -- Scaled quadratic coefficients matching `polarMarginGen` over `ℝ`:
  set rVal : ℝ := (cDen : ℝ) - (cNum : ℝ) * a + (cNum : ℝ) * a ^ 2
  set xVal : ℝ := (x0 : ℝ) + (x1 : ℝ) * a
  set om2 : ℝ := 1 - a ^ 2
  set q0 : ℝ := (xDen : ℝ) * (a * rVal) ^ 2
  set q1 : ℝ := 2 * (cDen : ℝ) * (a * rVal) * om2 * xVal
  set q2 : ℝ := (cDen : ℝ) ^ 2 * (xDen : ℝ) * om2 ^ 2
  have hrVal_eq : rVal = (cDen : ℝ) * R := by
    simp only [rVal, R]; field_simp [hcd_pos.ne'] <;> ring
  have hxVal_eq : xVal = (xDen : ℝ) * xCut := by
    simp only [xVal, xCut]; field_simp [hxd_pos.ne'] <;> ring
  have hquad_eq : ∀ t : ℝ, q0 + q1 * t + q2 * t ^ 2 = S * (R ^ 2 * polarQuad a R xCut t) := by
    intro t
    simp only [q0, q1, q2, S, hrVal_eq, hxVal_eq, om2, polarQuad]
    field_simp [hR.ne'] <;> ring
  have hQ_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q0 + q1 * t + q2 * t ^ 2 := by
    intro t ht
    rw [hquad_eq t]
    have hP0 := polarQuad_nonneg hR ha0.le ha1.le ht.1 (hxt_ge.trans hxt_le)
    positivity
  -- Step 1: monotonicity `xt ≤ xCut` and scaling by `(S * R^2)^(m/2) = (cDen^2 * xDen)^(m/2) * R^m`:
  have hmono : ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2) ≤
      ∫ t in (0 : ℝ)..1, (polarQuad a R xCut t) ^ ((m : ℝ) / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht => ?_
    · have hc : Continuous (fun t : ℝ => polarQuad a R xt t) := by unfold polarQuad; fun_prop
      exact (hc.rpow_const fun _ => Or.inr (by positivity)).intervalIntegrable 0 1
    · have hc : Continuous (fun t : ℝ => polarQuad a R xCut t) := by unfold polarQuad; fun_prop
      exact (hc.rpow_const fun _ => Or.inr (by positivity)).intervalIntegrable 0 1
    · exact Real.rpow_le_rpow (polarQuad_nonneg hR ha0.le ha1.le ht.1 hxt_ge)
        (polarQuad_mono_x hR ha0.le ha1.le ht.1 hxt_le) (by positivity)
  have hpol_cut : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xCut t) ^ ((m : ℝ) / 2) :=
    hpol'.trans hmono
  have hscaled_int : (S * R ^ 2) ^ ((m : ℝ) / 2) ≤
      ∫ t in (0 : ℝ)..1, (q0 + q1 * t + q2 * t ^ 2) ^ ((m : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hpol_cut
      (Real.rpow_nonneg (by positivity : 0 ≤ S * R ^ 2) ((m : ℝ) / 2))
    rw [mul_one, ← intervalIntegral.integral_const_mul] at h1
    refine h1.trans_eq (intervalIntegral.integral_congr fun t ht => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hquad_eq t, ← mul_assoc,
      Real.mul_rpow (by positivity : 0 ≤ S * R ^ 2)
        (polarQuad_nonneg hR ha0.le ha1.le ht.1 (hxt_ge.trans hxt_le))]
  -- Helper: `lIntWeighted L 0 (convQuad q0 q1 q2 j) = L * ∫_0^1 (q0 + q1*t + q2*t^2)^j dt`:
  have hint_poly : ∀ j : ℕ,
      lIntWeighted (lcmUpTo (2 * j + 1)) 0 (convQuad q0 q1 q2 j) =
        (lcmUpTo (2 * j + 1) : ℝ) * ∫ t in (0 : ℝ)..1, (q0 + q1 * t + q2 * t ^ 2) ^ j := by
    intro j
    rw [lIntWeighted_eq_integral (lcmUpTo (2 * j + 1)) (convQuad q0 q1 q2 j) 0]
    · congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [lEval_convQuad]
    · intro i hi
      have hlen := convQuad_length_le q0 q1 q2 j
      exact dvd_lcmUpTo (by omega) (by omega)
  -- Split on parity of `m`:
  unfold polarMarginGen at hmargin
  dsimp only at hmargin
  by_cases hm_even : (n - 1) % 2 = 0
  · simp only [hm_even, ↓reduceIte] at hmargin
    set k := m / 2
    have hm_eq : m = 2 * k := by omega
    set L := lcmUpTo (2 * k + 1)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos _)
    change 0 < (L : ℝ) * (xDen : ℝ) ^ k * rVal ^ (2 * k) -
      lIntWeighted L 0 (convQuad q0 q1 q2 k) at hmargin
    have hexp : ((m : ℝ) / 2) = (k : ℝ) := by rw [hm_eq]; push_cast; ring
    rw [hexp] at hscaled_int
    have hlhs_eq : (S * R ^ 2) ^ (k : ℝ) = (xDen : ℝ) ^ k * rVal ^ (2 * k) := by
      rw [Real.rpow_natCast, hrVal_eq]
      dsimp only [S]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring
    have hrhs_eq : ∫ t in (0 : ℝ)..1, (q0 + q1 * t + q2 * t ^ 2) ^ (k : ℝ) =
        ∫ t in (0 : ℝ)..1, (q0 + q1 * t + q2 * t ^ 2) ^ k :=
      intervalIntegral.integral_congr fun t _ => Real.rpow_natCast _ k
    rw [hlhs_eq, hrhs_eq] at hscaled_int
    have hmul := mul_le_mul_of_nonneg_left hscaled_int hL_pos.le
    have hint_k := hint_poly k
    change lIntWeighted L 0 (convQuad q0 q1 q2 k) =
      (L : ℝ) * ∫ t in (0 : ℝ)..1, (q0 + q1 * t + q2 * t ^ 2) ^ k at hint_k
    rw [← mul_assoc, ← hint_k] at hmul
    linarith
  · simp only [hm_even, ↓reduceIte] at hmargin
    set k := m / 2
    have hk1 : 1 ≤ k := by omega
    have hm_eq : m = 2 * k + 1 := by omega
    set L1 := lcmUpTo (2 * k + 1)
    set L2 := lcmUpTo (2 * (k + 1) + 1)
    have hL1_pos : (0 : ℝ) < (L1 : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos _)
    have hL2_pos : (0 : ℝ) < (L2 : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos _)
    change 0 < (L1 : ℝ) * (L2 : ℝ) * (xDen : ℝ) ^ (2 * k + 1) * rVal ^ (4 * k + 2) -
      lIntWeighted L1 0 (convQuad q0 q1 q2 k) *
        lIntWeighted L2 0 (convQuad q0 q1 q2 (k + 1)) at hmargin
    -- Apply Cauchy–Schwarz to `f t = (Q t)^(k/2)` and `g t = (Q t)^((k+1)/2)`:
    let Q : ℝ → ℝ := fun t => q0 + q1 * t + q2 * t ^ 2
    let f : ℝ → ℝ := fun t => (Q t) ^ ((k : ℝ) / 2)
    let g : ℝ → ℝ := fun t => (Q t) ^ (((k + 1 : ℕ) : ℝ) / 2)
    have hcQ : Continuous Q := by unfold Q; fun_prop
    have hcf : Continuous f := hcQ.rpow_const fun _ => Or.inr (by positivity)
    have hcg : Continuous g := hcQ.rpow_const fun _ => Or.inr (by positivity)
    have hcs := intervalIntegral_mul_sq_le hcf hcg
    have hfg_eq : ∫ t in (0 : ℝ)..1, f t * g t = ∫ t in (0 : ℝ)..1, (Q t) ^ ((m : ℝ) / 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hQt0 : 0 ≤ Q t := hQ_nn t ht
      have hexp_sum : (k : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 := by
        rw [hm_eq]; push_cast; ring
      by_cases hQtz : Q t = 0
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp1 : (k : ℝ) / 2 ≠ 0 := by positivity
        have hpm : (m : ℝ) / 2 ≠ 0 := by positivity
        simp [f, g, hQtz, Real.zero_rpow hp1, Real.zero_rpow hpm]
      · simp only [f, g]
        rw [← Real.rpow_add (lt_of_le_of_ne hQt0 (Ne.symm hQtz)), hexp_sum]
    have hf2_eq : ∫ t in (0 : ℝ)..1, f t ^ 2 = ∫ t in (0 : ℝ)..1, (Q t) ^ k := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [f]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hQ_nn t ht)]
      have : (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = (k : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have hg2_eq : ∫ t in (0 : ℝ)..1, g t ^ 2 = ∫ t in (0 : ℝ)..1, (Q t) ^ (k + 1) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [g]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hQ_nn t ht)]
      have : ((k + 1 : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hfg_eq, hf2_eq, hg2_eq] at hcs
    have hsq_lhs : ((S * R ^ 2) ^ ((m : ℝ) / 2)) ^ 2 =
        (xDen : ℝ) ^ (2 * k + 1) * rVal ^ (4 * k + 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : 0 ≤ S * R ^ 2)]
      have hexp2 : (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
        rw [hm_eq]; push_cast; ring
      rw [hexp2, Real.rpow_natCast, hrVal_eq]
      dsimp only [S]
      have hpow : 2 * (2 * k + 1) = 4 * k + 2 := by omega
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, hpow]
      ring
    have hsq_le : (xDen : ℝ) ^ (2 * k + 1) * rVal ^ (4 * k + 2) ≤
        (∫ t in (0 : ℝ)..1, (Q t) ^ k) * (∫ t in (0 : ℝ)..1, (Q t) ^ (k + 1)) := by
      have h1 : ((S * R ^ 2) ^ ((m : ℝ) / 2)) ^ 2 ≤ (∫ t in (0 : ℝ)..1, (Q t) ^ ((m : ℝ) / 2)) ^ 2 := by
        have hpos_l : 0 ≤ (S * R ^ 2) ^ ((m : ℝ) / 2) :=
          Real.rpow_nonneg (by positivity) _
        exact pow_le_pow_left₀ hpos_l hscaled_int 2
      rw [hsq_lhs] at h1
      exact h1.trans hcs
    have hmul := mul_le_mul_of_nonneg_left hsq_le (mul_pos hL1_pos hL2_pos).le
    have hi1 := hint_poly k
    have hi2 := hint_poly (k + 1)
    change lIntWeighted L1 0 (convQuad q0 q1 q2 k) =
      (L1 : ℝ) * ∫ t in (0 : ℝ)..1, (Q t) ^ k at hi1
    change lIntWeighted L2 0 (convQuad q0 q1 q2 (k + 1)) =
      (L2 : ℝ) * ∫ t in (0 : ℝ)..1, (Q t) ^ (k + 1) at hi2
    have hprod_eq : (L1 : ℝ) * (L2 : ℝ) *
        ((∫ t in (0 : ℝ)..1, (Q t) ^ k) * (∫ t in (0 : ℝ)..1, (Q t) ^ (k + 1))) =
        lIntWeighted L1 0 (convQuad q0 q1 q2 k) * lIntWeighted L2 0 (convQuad q0 q1 q2 (k + 1)) := by
      rw [hi1, hi2]; ring
    rw [← mul_assoc, hprod_eq] at hmul
    linarith

private theorem origin_clear_step {n : ℕ} {a R xt yt P xCut : ℝ}
    (hn : 4 ≤ n) (ha0 : 0 < a) (haR : a < R)
    (hxy : xt ^ 2 + yt ^ 2 ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hxt_ge : xCut ≤ xt) (hxt_le1 : xt ≤ 1)
    (hnR2m : 0 < (n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ))
    (hDp_pos : 0 < R * originA n a - a * ((n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ)))
    (hgrow_pos : 0 < ((n - 1 : ℕ) : ℝ) *
      (R * originA n a - a * ((n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ))) -
      2 * (n : ℝ) * a * R)
    (horig : (n : ℝ) * R ^ (n - 1) ≤
      P * Real.sqrt ((originA n a - originB n a R * xt) ^ 2 + (originB n a R * yt) ^ 2) +
      (a * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (1 - P ^ 2) +
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * R ^ (n - 1) * (a / R) ^ 2 *
        ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((n - 2 : ℕ) : ℝ) / 2)) :
    let A := originA n a
    let BR := a * ((n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ))
    let Dp := R * A - BR
    (n : ℝ) * R ^ n * Dp ≤
      (Dp ^ 2 + R * A * BR * (1 - xCut)) +
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * a ^ 2 * Dp *
        ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
  dsimp only
  set m := n - 1
  set A : ℝ := originA n a
  set BR : ℝ := a * ((n : ℝ) * R ^ 2 - (m : ℝ))
  set Dp : ℝ := R * A - BR
  have hR : 0 < R := lt_trans ha0 haR
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxCut_le1 : xCut ≤ 1 := hxt_ge.trans hxt_le1
  have hDp_pos' : 0 < Dp := hDp_pos
  have hgrow_pos' : 0 < (m : ℝ) * Dp - 2 * (n : ℝ) * a * R := hgrow_pos
  have horig' : (n : ℝ) * R ^ m ≤
      P * Real.sqrt ((A - originB n a R * xt) ^ 2 + (originB n a R * yt) ^ 2) +
      (a * (n : ℝ) / (m : ℝ)) * (1 - P ^ 2) +
      (n : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 *
        ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((n - 2 : ℕ) : ℝ) / 2) := horig
  have hA_pos : 0 < A := by unfold A originA; positivity
  have hBR_pos : 0 < BR := mul_pos ha0 hnR2m
  have hB_eq : originB n a R = BR / R := by
    unfold originB BR; field_simp [hR.ne'] <;> ring
  have hAB_eq : A - originB n a R = Dp / R := by
    rw [hB_eq]; simp only [Dp]; field_simp [hR.ne'] <;> ring
  have htan := origin_channel_tangent_elim (A := A) (B := originB n a R)
    (cJ := a * (n : ℝ) / (m : ℝ)) hxy hP0 hP1 hA_pos.le
    (by rw [hB_eq]; exact div_nonneg hBR_pos.le hR.le)
    (by rw [hAB_eq]; exact div_pos hDp_pos' hR)
    (by positivity)
    (by
      rw [hAB_eq, le_div_iff₀ hR]
      have h1 : 2 * (a * (n : ℝ) / (m : ℝ)) * R = 2 * (n : ℝ) * a * R / (m : ℝ) := by ring
      rw [h1, div_le_iff₀ hm_pos]
      linarith [hgrow_pos'])
  have hcomb : (n : ℝ) * R ^ m ≤
      ((A - originB n a R) + A * originB n a R * (1 - xt) / (A - originB n a R)) +
      (n : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 *
        ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
    linarith [horig', htan]
  have hmul := mul_le_mul_of_nonneg_left hcomb (mul_pos hR hDp_pos').le
  have hlhs_eq : R * Dp * ((n : ℝ) * R ^ m) = (n : ℝ) * R ^ n * Dp := by
    have hRpow : R ^ n = R ^ m * R := by
      rw [show n = m + 1 by omega, pow_succ]
    rw [hRpow]; ring
  have hkr_eq : R * Dp * ((A - originB n a R) + A * originB n a R * (1 - xt) / (A - originB n a R)) =
      Dp ^ 2 + R * A * BR * (1 - xt) := by
    rw [hAB_eq, hB_eq]; field_simp [hR.ne', hDp_pos'.ne'] <;> ring
  have hkr_le : Dp ^ 2 + R * A * BR * (1 - xt) ≤ Dp ^ 2 + R * A * BR * (1 - xCut) := by
    have hcoeff : 0 ≤ R * A * BR := by positivity
    have h1 : R * A * BR * (1 - xt) ≤ R * A * BR * (1 - xCut) :=
      mul_le_mul_of_nonneg_left (by linarith [hxt_ge]) hcoeff
    linarith
  have hint_mono : ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((n - 2 : ℕ) : ℝ) / 2) ≤
      ∫ t in (0 : ℝ)..1, t * (originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht => ?_
    · have hc : Continuous (fun t : ℝ => originQuad a R xt t) := by unfold originQuad; fun_prop
      exact (continuous_id.mul (hc.rpow_const fun _ => Or.inr (by positivity))).intervalIntegrable 0 1
    · have hc : Continuous (fun t : ℝ => originQuad a R xCut t) := by unfold originQuad; fun_prop
      exact (continuous_id.mul (hc.rpow_const fun _ => Or.inr (by positivity))).intervalIntegrable 0 1
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ((sq_nonneg _).trans (originQuad_ge_sq hR ha0.le ht.1 hxt_le1))
          (originQuad_anti_x hR ha0.le ht.1 hxt_ge) (by positivity)) ht.1
  have hpowR : R ^ (n - 2) = (R ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
    have h1 : (R ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) = R ^ ((2 : ℝ) * (((n - 2 : ℕ) : ℝ) / 2)) := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      simp only [Nat.cast_ofNat]
    have h2 : (2 : ℝ) * (((n - 2 : ℕ) : ℝ) / 2) = ((n - 2 : ℕ) : ℝ) := by ring
    rw [h1, h2, Real.rpow_natCast]
  set I := ∫ t in (0 : ℝ)..1, t * (originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2)
  have ht2_eq : R * Dp * ((n : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 * I) =
      (n : ℝ) * (m : ℝ) * a ^ 2 * Dp *
        ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
    have hRpow : R * R ^ m * (a / R) ^ 2 = a ^ 2 * R ^ (n - 2) := by
      have hsplit : m = (n - 2) + 1 := by omega
      rw [hsplit, pow_succ]
      field_simp [hR.ne'] <;> ring
    have hfactor : R * Dp * ((n : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 * I) =
        (n : ℝ) * (m : ℝ) * a ^ 2 * Dp * (R ^ (n - 2) * I) := by
      linear_combination (n : ℝ) * (m : ℝ) * Dp * I * hRpow
    rw [hfactor]
    dsimp only [I]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hpowR, ← mul_left_comm,
      Real.mul_rpow (sq_nonneg R) ((sq_nonneg _).trans (originQuad_ge_sq hR ha0.le ht.1 hxCut_le1))]
  have ht2_le : R * Dp * ((n : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 *
      ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((n - 2 : ℕ) : ℝ) / 2)) ≤
      R * Dp * ((n : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 * I) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_mono (by positivity))
      (mul_pos hR hDp_pos').le
  rw [mul_add, hlhs_eq, hkr_eq] at hmul
  linarith [hmul, hkr_le, ht2_le, ht2_eq]

private theorem origin_cut_odd_pt {n cDen xDen mNum mDen : ℕ} {a R xCut rVal xVal omx : ℝ}
    (hn : 4 ≤ n) (hn2_odd : (n - 2) % 2 ≠ 0) (hmd_pos : (0 : ℝ) < (mDen : ℝ))
    (ha0 : 0 < a) (haR : a < R) (hxCut_le1 : xCut ≤ 1)
    (hcap_pos : 0 < ((mNum : ℝ) / (mDen : ℝ)) ^ 2 * R - 2 * a * (1 - xCut))
    (hrVal_eq : rVal = (cDen : ℝ) * R)
    (hxVal_eq : xVal = (xDen : ℝ) * xCut)
    (homx_eq : omx = (xDen : ℝ) * (1 - xCut))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let k := (n - 3) / 2
    let S : ℝ := (cDen : ℝ) ^ 2 * (xDen : ℝ)
    let oq0 : ℝ := (xDen : ℝ) * rVal ^ 2
    let oq1 : ℝ := -(2 * (cDen : ℝ) * a * rVal * xVal)
    let oq2 : ℝ := (cDen : ℝ) ^ 2 * (xDen : ℝ) * a ^ 2
    let b0 : ℝ := (xDen : ℝ) * (mDen : ℝ) * rVal ^ 3
    let b1 : ℝ := (cDen : ℝ) * rVal ^ 2 * a *
      (-(3 * (xDen : ℝ) * (mDen : ℝ)) + (3 * (mDen : ℝ) + 2 * (mNum : ℝ)) * omx)
    let b2 : ℝ := 3 * (cDen : ℝ) ^ 2 * (mDen : ℝ) * rVal * a ^ 2 * xVal
    let b3 : ℝ := -((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) * a ^ 3)
    (cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) * S ^ (k - 1) *
      (t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2)) ≤
    t * lEval (convCubic b0 b1 b2 b3 (convQuad oq0 oq1 oq2 (k - 1))) t := by
  dsimp only
  set k := (n - 3) / 2
  set S : ℝ := (cDen : ℝ) ^ 2 * (xDen : ℝ)
  set oq0 : ℝ := (xDen : ℝ) * rVal ^ 2
  set oq1 : ℝ := -(2 * (cDen : ℝ) * a * rVal * xVal)
  set oq2 : ℝ := (cDen : ℝ) ^ 2 * (xDen : ℝ) * a ^ 2
  set b0 : ℝ := (xDen : ℝ) * (mDen : ℝ) * rVal ^ 3
  set b1 : ℝ := (cDen : ℝ) * rVal ^ 2 * a *
    (-(3 * (xDen : ℝ) * (mDen : ℝ)) + (3 * (mDen : ℝ) + 2 * (mNum : ℝ)) * omx)
  set b2 : ℝ := 3 * (cDen : ℝ) ^ 2 * (mDen : ℝ) * rVal * a ^ 2 * xVal
  set b3 : ℝ := -((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) * a ^ 3)
  have hR : 0 < R := lt_trans ha0 haR
  set mCap : ℝ := (mNum : ℝ) / (mDen : ℝ)
  have hcap_pos' : 0 < mCap ^ 2 * R - 2 * a * (1 - xCut) := hcap_pos
  set u : ℝ := R - a * t
  set δ : ℝ := 2 * a * R * (1 - xCut) * t
  set M : ℝ := mCap * R
  have hu_pos : 0 < u := by
    dsimp only [u]
    have hat : a * t ≤ a := mul_le_of_le_one_right ha0.le ht.2
    linarith
  have hδ_nn : 0 ≤ δ := by
    have h1x : 0 ≤ 1 - xCut := by linarith
    have ht0 : 0 ≤ t := ht.1
    dsimp only [δ]; positivity
  have hM_nn : 0 ≤ M := by positivity
  have hδM : δ ≤ M ^ 2 := by
    dsimp only [δ, M]
    have h1 : 2 * a * R * (1 - xCut) * t ≤ 2 * a * R * (1 - xCut) :=
      mul_le_of_le_one_right (mul_nonneg (by positivity) (by linarith)) ht.2
    have h2 : 2 * a * R * (1 - xCut) ≤ (mCap * R) ^ 2 := by
      have hmul := mul_pos hR hcap_pos'
      have hid : (mCap * R) ^ 2 - 2 * a * R * (1 - xCut) =
          R * (mCap ^ 2 * R - 2 * a * (1 - xCut)) := by ring
      linarith
    exact h1.trans h2
  have hoq_eq : oq0 + oq1 * t + oq2 * t ^ 2 = S * (R ^ 2 * originQuad a R xCut t) := by
    simp only [oq0, oq1, oq2, S, hrVal_eq, hxVal_eq, originQuad]
    field_simp [hR.ne'] <;> ring
  have hQ_uδ : R ^ 2 * originQuad a R xCut t = u ^ 2 + δ := by
    simp only [originQuad, u, δ]; field_simp [hR.ne'] <;> ring
  have hQ_pos : 0 < R ^ 2 * originQuad a R xCut t := by
    rw [hQ_uδ]; positivity
  have hsec := rpow_three_halves_add_le hu_pos.le hδ_nn hM_nn hδM
  have hcub_eq : b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3 =
      (cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) * (u ^ 3 + (3 / 2 : ℝ) * u * δ + M * δ) := by
    simp only [b0, b1, b2, b3, hrVal_eq, hxVal_eq, homx_eq, u, δ, M, mCap]
    field_simp [hmd_pos.ne'] <;> ring
  have hsplit_rpow : (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2) =
      (R ^ 2 * originQuad a R xCut t) ^ (k - 1) *
        (R ^ 2 * originQuad a R xCut t) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (R ^ 2 * originQuad a R xCut t) (k - 1), ← Real.rpow_add hQ_pos]
    congr 1
    have hnat : n - 2 = 2 * (k - 1) + 3 := by omega
    rw [hnat]; push_cast; ring
  rw [lEval_convCubic, lEval_convQuad, hoq_eq, hcub_eq, hsplit_rpow, hQ_uδ]
  have hfac_nn : 0 ≤ t * ((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ)) *
      (S ^ (k - 1) * (u ^ 2 + δ) ^ (k - 1)) := by
    have ht0 : 0 ≤ t := ht.1
    positivity
  calc (cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) * S ^ (k - 1) *
        (t * ((u ^ 2 + δ) ^ (k - 1) * (u ^ 2 + δ) ^ ((3 : ℝ) / 2)))
      = t * ((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ)) *
          (S ^ (k - 1) * (u ^ 2 + δ) ^ (k - 1)) * (u ^ 2 + δ) ^ ((3 : ℝ) / 2) := by ring
    _ ≤ t * ((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ)) *
          (S ^ (k - 1) * (u ^ 2 + δ) ^ (k - 1)) * (u ^ 3 + (3 / 2 : ℝ) * u * δ + M * δ) :=
        mul_le_mul_of_nonneg_left hsec hfac_nn
    _ = t * ((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) *
          (u ^ 3 + (3 / 2 : ℝ) * u * δ + M * δ) *
          (S * (u ^ 2 + δ)) ^ (k - 1)) := by rw [mul_pow S (u ^ 2 + δ) (k - 1)]; ring

/-- Origin-channel contradiction for ALL degrees `n ≥ 4` (both even and odd `n`):
given global positivities `n * R^2 - m > 0`, `Dp > 0`, `grow > 0`, `xCut ≤ xt ≤ 1`,
`0 < originMarginGen ... a`, and (for odd `n`) `0 < mCap^2 * R - 2 * a * (1 - xCut)`,
derives `False`. -/
theorem origin_cut_contradiction {n cNum cDen : ℕ} {x0 x1 : ℤ} {xDen mNum mDen : ℕ}
    {a xt yt P : ℝ}
    (hn : 4 ≤ n) (hcDen : 0 < cDen) (hxDen : 0 < xDen) (hmNum : 0 < mNum) (hmDen : 0 < mDen)
    (ha0 : 0 < a) (haR : a < 1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a))
    (hxy : xt ^ 2 + yt ^ 2 ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hxt_ge : ((x0 : ℝ) + (x1 : ℝ) * a) / (xDen : ℝ) ≤ xt)
    (hxt_le1 : xt ≤ 1)
    (hnR2m : 0 < (n : ℝ) * (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) ^ 2 - ((n - 1 : ℕ) : ℝ))
    (hDp_pos : 0 < (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) * originA n a -
      a * ((n : ℝ) * (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) ^ 2 - ((n - 1 : ℕ) : ℝ)))
    (hgrow_pos : 0 < ((n - 1 : ℕ) : ℝ) *
      ((1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) * originA n a -
        a * ((n : ℝ) * (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) ^ 2 - ((n - 1 : ℕ) : ℝ))) -
      2 * (n : ℝ) * a * (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)))
    (horig : (n : ℝ) * (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) ^ (n - 1) ≤
      P * Real.sqrt ((originA n a - originB n a (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) * xt) ^ 2 +
        (originB n a (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) * yt) ^ 2) +
      (a * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (1 - P ^ 2) +
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) ^ (n - 1) *
        (a / (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a))) ^ 2 *
        ∫ t in (0 : ℝ)..1, t *
          (originQuad a (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) xt t) ^ (((n - 2 : ℕ) : ℝ) / 2))
    (hcap : (n - 2) % 2 ≠ 0 →
      0 < ((mNum : ℝ) / (mDen : ℝ)) ^ 2 * (1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)) -
        2 * a * (1 - ((x0 : ℝ) + (x1 : ℝ) * a) / (xDen : ℝ)))
    (hmargin : 0 < originMarginGen n cNum cDen x0 x1 xDen mNum mDen a) :
    False := by
  set m := n - 1
  set R : ℝ := 1 - ((cNum : ℝ) / (cDen : ℝ)) * a * (1 - a)
  set xCut : ℝ := ((x0 : ℝ) + (x1 : ℝ) * a) / (xDen : ℝ)
  have hR : 0 < R := lt_trans ha0 haR
  have hcd_pos : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hxd_pos : (0 : ℝ) < (xDen : ℝ) := Nat.cast_pos.mpr hxDen
  have _hmn_pos : (0 : ℝ) < (mNum : ℝ) := Nat.cast_pos.mpr hmNum
  have hmd_pos : (0 : ℝ) < (mDen : ℝ) := Nat.cast_pos.mpr hmDen
  have hxCut_le1 : xCut ≤ 1 := hxt_ge.trans hxt_le1
  set A : ℝ := originA n a
  set BR : ℝ := a * ((n : ℝ) * R ^ 2 - (m : ℝ))
  set Dp : ℝ := R * A - BR
  have hDp_pos' : 0 < Dp := hDp_pos
  have hclear_step : (n : ℝ) * R ^ n * Dp ≤
      (Dp ^ 2 + R * A * BR * (1 - xCut)) +
      (n : ℝ) * (m : ℝ) * a ^ 2 * Dp *
        ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2) :=
    origin_clear_step hn ha0 haR hxy hP0 hP1 hxt_ge hxt_le1 hnR2m hDp_pos hgrow_pos horig
  -- Now link `originMarginGen` over `ℝ` to `hclear_step`:
  set rVal : ℝ := (cDen : ℝ) - (cNum : ℝ) * a + (cNum : ℝ) * a ^ 2
  set xVal : ℝ := (x0 : ℝ) + (x1 : ℝ) * a
  set omx : ℝ := (xDen : ℝ) - xVal
  set aBig : ℝ := 1 + (m : ℝ) * a ^ 2
  set brVal : ℝ := a * ((n : ℝ) * rVal ^ 2 - (m : ℝ) * (cDen : ℝ) ^ 2)
  set dpVal : ℝ := (cDen : ℝ) * rVal * aBig - brVal
  set krVal : ℝ := (xDen : ℝ) * dpVal ^ 2 + (cDen : ℝ) * rVal * aBig * brVal * omx
  set oq0 : ℝ := (xDen : ℝ) * rVal ^ 2
  set oq1 : ℝ := -(2 * (cDen : ℝ) * a * rVal * xVal)
  set oq2 : ℝ := (cDen : ℝ) ^ 2 * (xDen : ℝ) * a ^ 2
  set S : ℝ := (cDen : ℝ) ^ 2 * (xDen : ℝ)
  have hrVal_eq : rVal = (cDen : ℝ) * R := by
    simp only [rVal, R]; field_simp [hcd_pos.ne'] <;> ring
  have hxVal_eq : xVal = (xDen : ℝ) * xCut := by
    simp only [xVal, xCut]; field_simp [hxd_pos.ne'] <;> ring
  have homx_eq : omx = (xDen : ℝ) * (1 - xCut) := by
    simp only [omx, hxVal_eq]; ring
  have haBig_eq : aBig = A := by simp only [aBig, A, originA, m]; ring
  have hbrVal_eq : brVal = (cDen : ℝ) ^ 2 * BR := by
    simp only [brVal, BR, hrVal_eq]; ring
  have hdpVal_eq : dpVal = (cDen : ℝ) ^ 2 * Dp := by
    simp only [dpVal, Dp, hrVal_eq, haBig_eq, hbrVal_eq]; ring
  have hkrVal_eq : krVal = (cDen : ℝ) ^ 4 * (xDen : ℝ) * (Dp ^ 2 + R * A * BR * (1 - xCut)) := by
    simp only [krVal, hdpVal_eq, hrVal_eq, haBig_eq, hbrVal_eq, homx_eq]; ring
  have hoq_eq : ∀ t : ℝ, oq0 + oq1 * t + oq2 * t ^ 2 = S * (R ^ 2 * originQuad a R xCut t) := by
    intro t
    simp only [oq0, oq1, oq2, S, hrVal_eq, hxVal_eq, originQuad]
    field_simp [hR.ne'] <;> ring
  unfold originMarginGen at hmargin
  dsimp only at hmargin
  by_cases hn2_even : (n - 2) % 2 = 0
  · simp only [hn2_even, ↓reduceIte] at hmargin
    set k := (n - 2) / 2
    have hk1 : 1 ≤ k := by omega
    set L := lcmUpTo (2 * k + 2)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos _)
    change 0 < (L : ℝ) * (n : ℝ) * (xDen : ℝ) ^ k * dpVal * rVal ^ n -
      ((L : ℝ) * (cDen : ℝ) ^ (2 * k) * (xDen : ℝ) ^ (k - 1) * krVal +
        (n : ℝ) * (m : ℝ) * (cDen : ℝ) ^ 2 * a ^ 2 * dpVal *
          lIntWeighted L 1 (convQuad oq0 oq1 oq2 k)) at hmargin
    set SF : ℝ := (L : ℝ) * (cDen : ℝ) ^ (n + 2) * (xDen : ℝ) ^ k
    have hSF_pos : 0 < SF := by positivity
    have hint_eq : lIntWeighted L 1 (convQuad oq0 oq1 oq2 k) =
        (L : ℝ) * S ^ k *
          ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
      rw [lIntWeighted_eq_integral L (convQuad oq0 oq1 oq2 k) 1]
      · rw [mul_assoc]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        have hexp : (((n - 2 : ℕ) : ℝ) / 2) = (k : ℝ) := by
          have : n - 2 = 2 * k := by omega
          rw [this]; push_cast; ring
        rw [pow_one, lEval_convQuad, hoq_eq t, hexp, Real.rpow_natCast,
          mul_pow S (R ^ 2 * originQuad a R xCut t) k]
        ring
      · intro j hj
        have hlen := convQuad_length_le oq0 oq1 oq2 k
        exact dvd_lcmUpTo (by omega) (by omega)
    have hscale_lhs : (L : ℝ) * (n : ℝ) * (xDen : ℝ) ^ k * dpVal * rVal ^ n =
        SF * ((n : ℝ) * R ^ n * Dp) := by
      simp only [SF, hdpVal_eq, hrVal_eq, mul_pow]
      rw [pow_add]; ring
    have hscale_kr : (L : ℝ) * (cDen : ℝ) ^ (2 * k) * (xDen : ℝ) ^ (k - 1) * krVal =
        SF * (Dp ^ 2 + R * A * BR * (1 - xCut)) := by
      simp only [SF, hkrVal_eq]
      have hxd_split : (xDen : ℝ) ^ k = (xDen : ℝ) ^ (k - 1) * (xDen : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]
      have hcd_split : (cDen : ℝ) ^ (n + 2) = (cDen : ℝ) ^ (2 * k) * (cDen : ℝ) ^ 4 := by
        rw [show n + 2 = 2 * k + 4 by omega, pow_add]
      rw [hcd_split, hxd_split]
      ring
    have hscale_t2 : (n : ℝ) * (m : ℝ) * (cDen : ℝ) ^ 2 * a ^ 2 * dpVal *
        lIntWeighted L 1 (convQuad oq0 oq1 oq2 k) =
        SF * ((n : ℝ) * (m : ℝ) * a ^ 2 * Dp *
          ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2)) := by
      rw [hint_eq]
      simp only [SF, hdpVal_eq, S, mul_pow, ← pow_mul]
      have hcd_split : (cDen : ℝ) ^ (n + 2) =
          (cDen : ℝ) ^ 2 * (cDen : ℝ) ^ 2 * (cDen : ℝ) ^ (2 * k) := by
        rw [show n + 2 = 2 + 2 + 2 * k by omega, pow_add, pow_add]
      rw [hcd_split]
      ring
    have hmul := mul_le_mul_of_nonneg_left hclear_step hSF_pos.le
    rw [mul_add, ← hscale_lhs, ← hscale_kr, ← hscale_t2] at hmul
    linarith
  · simp only [hn2_even, ↓reduceIte] at hmargin
    set k := (n - 3) / 2
    have hk1 : 1 ≤ k := by omega
    set L := lcmUpTo (2 * k + 3)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos _)
    have hcap_pos : 0 < ((mNum : ℝ) / (mDen : ℝ)) ^ 2 * R - 2 * a * (1 - xCut) := hcap hn2_even
    set b0 : ℝ := (xDen : ℝ) * (mDen : ℝ) * rVal ^ 3
    set b1 : ℝ := (cDen : ℝ) * rVal ^ 2 * a *
      (-(3 * (xDen : ℝ) * (mDen : ℝ)) + (3 * (mDen : ℝ) + 2 * (mNum : ℝ)) * omx)
    set b2 : ℝ := 3 * (cDen : ℝ) ^ 2 * (mDen : ℝ) * rVal * a ^ 2 * xVal
    set b3 : ℝ := -((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) * a ^ 3)
    change 0 < (L : ℝ) * (n : ℝ) * (xDen : ℝ) ^ k * (mDen : ℝ) * dpVal * rVal ^ n -
      ((L : ℝ) * (cDen : ℝ) ^ (2 * k + 1) * (xDen : ℝ) ^ (k - 1) * (mDen : ℝ) * krVal +
        (n : ℝ) * (m : ℝ) * (cDen : ℝ) ^ 2 * a ^ 2 * dpVal *
          lIntWeighted L 1 (convCubic b0 b1 b2 b3 (convQuad oq0 oq1 oq2 (k - 1)))) at hmargin
    set SF : ℝ := (L : ℝ) * (cDen : ℝ) ^ (n + 2) * (xDen : ℝ) ^ k * (mDen : ℝ)
    have hSF_pos : 0 < SF := by positivity
    have hint_le : (L : ℝ) * ((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) * S ^ (k - 1)) *
        ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2) ≤
        lIntWeighted L 1 (convCubic b0 b1 b2 b3 (convQuad oq0 oq1 oq2 (k - 1))) := by
      rw [lIntWeighted_eq_integral L (convCubic b0 b1 b2 b3 (convQuad oq0 oq1 oq2 (k - 1))) 1]
      · rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hL_pos.le
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht => ?_
        · have hc : Continuous (fun t : ℝ => R ^ 2 * originQuad a R xCut t) := by
            unfold originQuad; fun_prop
          exact (continuous_const.mul (continuous_id.mul
            (hc.rpow_const fun _ => Or.inr (by positivity)))).intervalIntegrable 0 1
        · exact ((continuous_pow 1).mul (continuous_lEval _)).intervalIntegrable 0 1
        · rw [pow_one]
          exact origin_cut_odd_pt hn hn2_even hmd_pos ha0 haR hxCut_le1 hcap_pos
            hrVal_eq hxVal_eq homx_eq ht
      · intro j hj
        have h1 := convCubic_length_le b0 b1 b2 b3 (convQuad oq0 oq1 oq2 (k - 1))
        have h2 := convQuad_length_le oq0 oq1 oq2 (k - 1)
        exact dvd_lcmUpTo (by omega) (by omega)
    have hscale_lhs : (L : ℝ) * (n : ℝ) * (xDen : ℝ) ^ k * (mDen : ℝ) * dpVal * rVal ^ n =
        SF * ((n : ℝ) * R ^ n * Dp) := by
      simp only [SF, hdpVal_eq, hrVal_eq, mul_pow]
      rw [pow_add]; ring
    have hscale_kr : (L : ℝ) * (cDen : ℝ) ^ (2 * k + 1) * (xDen : ℝ) ^ (k - 1) * (mDen : ℝ) * krVal =
        SF * (Dp ^ 2 + R * A * BR * (1 - xCut)) := by
      simp only [SF, hkrVal_eq]
      have hxd_split : (xDen : ℝ) ^ k = (xDen : ℝ) ^ (k - 1) * (xDen : ℝ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]
      have hcd_split : (cDen : ℝ) ^ (n + 2) = (cDen : ℝ) ^ (2 * k + 1) * (cDen : ℝ) ^ 4 := by
        rw [show n + 2 = (2 * k + 1) + 4 by omega, pow_add]
      rw [hcd_split, hxd_split]
      ring
    have hscale_t2_le : SF * ((n : ℝ) * (m : ℝ) * a ^ 2 * Dp *
        ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2)) ≤
        (n : ℝ) * (m : ℝ) * (cDen : ℝ) ^ 2 * a ^ 2 * dpVal *
          lIntWeighted L 1 (convCubic b0 b1 b2 b3 (convQuad oq0 oq1 oq2 (k - 1))) := by
      have hcoeff_nn : 0 ≤ (n : ℝ) * (m : ℝ) * (cDen : ℝ) ^ 2 * a ^ 2 * dpVal := by
        rw [hdpVal_eq]; positivity
      have hmul := mul_le_mul_of_nonneg_left hint_le hcoeff_nn
      have heq_l : (n : ℝ) * (m : ℝ) * (cDen : ℝ) ^ 2 * a ^ 2 * dpVal *
          ((L : ℝ) * ((cDen : ℝ) ^ 3 * (xDen : ℝ) * (mDen : ℝ) * S ^ (k - 1)) *
            ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2)) =
          SF * ((n : ℝ) * (m : ℝ) * a ^ 2 * Dp *
            ∫ t in (0 : ℝ)..1, t * (R ^ 2 * originQuad a R xCut t) ^ (((n - 2 : ℕ) : ℝ) / 2)) := by
        simp only [SF, hdpVal_eq, S, mul_pow, ← pow_mul]
        have hxd_split : (xDen : ℝ) ^ k = (xDen : ℝ) ^ (k - 1) * (xDen : ℝ) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
        have hcd_split : (cDen : ℝ) ^ (n + 2) =
            (cDen : ℝ) ^ 2 * (cDen : ℝ) ^ 2 * (cDen : ℝ) ^ 3 * (cDen : ℝ) ^ (2 * (k - 1)) := by
          rw [show n + 2 = 2 + 2 + 3 + 2 * (k - 1) by omega, pow_add, pow_add, pow_add]
        rw [hcd_split, hxd_split]
        ring
      rw [heq_l] at hmul
      exact hmul
    have hmul := mul_le_mul_of_nonneg_left hclear_step hSF_pos.le
    rw [mul_add, ← hscale_lhs, ← hscale_kr] at hmul
    linarith [hmul, hscale_t2_le, hmargin]

/-! ## Section 6: Pure-Kernel Certificate Checkers & Assembly Theorem -/

/-- Certificate mode for a sub-interval `[loN / loD, hiN / hiD]`. -/
inductive CutMode where
  | polarOnly
  | interiorAffine
  | bdryAffine
  deriving Repr, DecidableEq

/-- Complete pure-kernel certificate payload for one interval piece. -/
structure CutSpec where
  loN : ℕ
  loD : ℕ
  hiN : ℕ
  hiD : ℕ
  mode : CutMode
  x0 : ℤ
  x1 : ℤ
  xDen : ℕ
  mNum : ℕ
  mDen : ℕ
  pScale : ℕ
  pCert : List ℤ
  pBoxes : List BoxSpec
  oScale : ℕ
  oCert : List ℤ
  oBoxes : List BoxSpec
  cBoxes : List BoxSpec
  deriving Repr, DecidableEq

/-- Check the three global side conditions `nR2m > 0`, `Dp > 0`, `grow > 0` on `[0, 1]`. -/
def checkGlobal (n cNum cDen : ℕ) (b1 b2 b3 : List BoxSpec) : Bool :=
  (4 ≤ n) && (0 < cNum) && (cNum < cDen) &&
  checkBoxesCover (nR2mList n cNum cDen) 0 1 1 1 b1 &&
  checkBoxesCover (dpList n cNum cDen) 0 1 1 1 b2 &&
  checkBoxesCover (growList n cNum cDen) 0 1 1 1 b3

/-- Check that the upper endpoint of each cut equals the lower endpoint of the next and that the last upper endpoint is `1`, with positive denominators in these comparisons. -/
def checkPartitionChain : CutSpec → List CutSpec → Bool
  | cur, [] => (0 < cur.hiD) && (cur.hiN == cur.hiD)
  | cur, nxt :: rest =>
    (0 < cur.hiD) && (0 < nxt.loD) &&
    (cur.hiN * nxt.loD == nxt.loN * cur.hiD) &&
    checkPartitionChain nxt rest

/-- Check that `cuts` is non-empty, starts at `0`, abuts consecutively, and ends at `1`. -/
def checkPartition (cuts : List CutSpec) : Bool :=
  match cuts with
  | [] => false
  | c0 :: rest =>
    (0 < c0.loD) && (c0.loN == 0) && checkPartitionChain c0 rest

/-- Pure-kernel checker for a single interval cut (Kronecker polynomial identity + `goodBox`). -/
def checkCut (n cNum cDen : ℕ) (cut : CutSpec) : Bool :=
  let loOk := (0 < cut.loD) && (0 < cut.hiD) && (0 < cut.xDen) && (0 < cut.pScale)
  let xLo := cut.x0 * (cut.loD : ℤ) + cut.x1 * (cut.loN : ℤ)
  let xHi := cut.x0 * (cut.hiD : ℤ) + cut.x1 * (cut.hiN : ℤ)
  let xRangeOk :=
    (-(cut.xDen : ℤ) * (cut.loD : ℤ) ≤ xLo) && (xLo ≤ (cut.xDen : ℤ) * (cut.loD : ℤ)) &&
    (-(cut.xDen : ℤ) * (cut.hiD : ℤ) ≤ xHi) && (xHi ≤ (cut.xDen : ℤ) * (cut.hiD : ℤ))
  let rp : ℕ := match cut.mode with | .bdryAffine => 2 | _ => 0
  let mp : ℕ := polarMarginBound n cNum cDen cut.x0 cut.x1 cut.xDen +
    cut.pScale * 2 ^ rp * listNorm1 cut.pCert
  let bp : ℤ := (mp : ℤ) + 2
  let pIdOk :=
    polarMarginEvalZ n cNum cDen cut.x0 cut.x1 cut.xDen bp ==
      (cut.pScale : ℤ) * (1 - bp) ^ rp * evalDescZ cut.pCert bp
  let pBoxOk := checkBoxesCover cut.pCert cut.loN cut.loD cut.hiN cut.hiD cut.pBoxes
  loOk && xRangeOk && pIdOk && pBoxOk &&
    match cut.mode with
    | .polarOnly => (cut.x0 == (cut.xDen : ℤ)) && (cut.x1 == 0)
    | .interiorAffine | .bdryAffine =>
      let ro : ℕ := match cut.mode with | .bdryAffine => 1 | _ => 0
      let oPosOk := (0 < cut.oScale) && (0 < cut.mNum) && (0 < cut.mDen)
      let mo : ℕ := originMarginBound n cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen +
        cut.oScale * 2 ^ ro * listNorm1 cut.oCert
      let bo : ℤ := (mo : ℤ) + 2
      let oIdOk :=
        originMarginEvalZ n cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen bo ==
          (cut.oScale : ℤ) * (1 - bo) ^ ro * evalDescZ cut.oCert bo
      let oBoxOk := checkBoxesCover cut.oCert cut.loN cut.loD cut.hiN cut.hiD cut.oBoxes
      let capOk :=
        if (n - 2) % 2 == 0 then true
        else checkBoxesCover
          (capList cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen)
          cut.loN cut.loD cut.hiN cut.hiD cut.cBoxes
      oPosOk && oIdOk && oBoxOk && capOk

private theorem polyNorm1_one_sub_X_pow (r : ℕ) :
    polyNorm1 (((1 : Polynomial ℤ) - X) ^ r) ≤ 2 ^ r := by
  have h1 : polyNorm1 ((1 : Polynomial ℤ) - X) ≤ 2 := by
    have h := polyNorm1_sub_le (1 : Polynomial ℤ) X
    rw [polyNorm1_one, polyNorm1_X] at h
    exact h
  exact (polyNorm1_pow_le _ r).trans (Nat.pow_le_pow_left h1 r)

private theorem polyNorm1_scaled_factor_le (sc r : ℕ) (p : List ℤ) :
    polyNorm1 (C (sc : ℤ) * ((1 : Polynomial ℤ) - X) ^ r * toPolyDesc p) ≤
      sc * 2 ^ r * listNorm1 p := by
  have h1 : polyNorm1 (C (sc : ℤ) * ((1 : Polynomial ℤ) - X) ^ r) ≤ sc * 2 ^ r := by
    rw [polyNorm1_C_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left sc (polyNorm1_one_sub_X_pow r)
  exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul h1 (polyNorm1_toPolyDesc_le p))

private theorem checkPartitionChain_mem :
    ∀ (rest : List CutSpec) (cur : CutSpec),
      checkPartitionChain cur rest = true →
      ∀ {a : ℝ}, (cur.loN : ℝ) / (cur.loD : ℝ) ≤ a → a ≤ 1 →
        ∃ cut ∈ cur :: rest,
          (cut.loN : ℝ) / (cut.loD : ℝ) ≤ a ∧ a ≤ (cut.hiN : ℝ) / (cut.hiD : ℝ) := by
  intro rest
  induction rest with
  | nil =>
    intro cur hcert a hlo hhi
    simp only [checkPartitionChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨hhiD, hhi1⟩
    have h1 : (cur.hiN : ℝ) / (cur.hiD : ℝ) = 1 := by
      rw [hhi1, div_self (Nat.cast_ne_zero.mpr hhiD.ne')]
    exact ⟨cur, List.mem_cons_self, hlo, h1.symm ▸ hhi⟩
  | cons nxt rest ih =>
    intro cur hcert a hlo hhi
    simp only [checkPartitionChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨⟨hhiD, hloD⟩, habut⟩, hrest⟩
    by_cases ha_cur : a ≤ (cur.hiN : ℝ) / (cur.hiD : ℝ)
    · exact ⟨cur, List.mem_cons_self, hlo, ha_cur⟩
    · push Not at ha_cur
      have hmid : (cur.hiN : ℝ) / (cur.hiD : ℝ) = (nxt.loN : ℝ) / (nxt.loD : ℝ) := by
        have h1 : (cur.hiN : ℝ) * (nxt.loD : ℝ) = (nxt.loN : ℝ) * (cur.hiD : ℝ) := by
          exact_mod_cast habut
        rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hhiD.ne') (Nat.cast_ne_zero.mpr hloD.ne')]
        exact h1
      obtain ⟨cut, hmem, hc_lo, hc_hi⟩ := ih nxt hrest (hmid ▸ ha_cur.le) hhi
      exact ⟨cut, List.mem_cons_of_mem cur hmem, hc_lo, hc_hi⟩

private theorem checkPartition_mem (cuts : List CutSpec)
    (hpart : checkPartition cuts = true) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ cut ∈ cuts,
      (cut.loN : ℝ) / (cut.loD : ℝ) ≤ a ∧ a ≤ (cut.hiN : ℝ) / (cut.hiD : ℝ) := by
  cases cuts with
  | nil => simp [checkPartition] at hpart
  | cons c0 rest =>
    simp only [checkPartition, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
    rcases hpart with ⟨⟨_, hc0⟩, hchain⟩
    have h0 : (c0.loN : ℝ) / (c0.loD : ℝ) = 0 := by rw [hc0]; simp
    exact checkPartitionChain_mem rest c0 hchain (h0.symm ▸ ha0) ha1

/-- **Main Pure-Kernel Certification Assembly Theorem:**
for any degree `n` and rational constant `cNum / cDen`, if `checkGlobal`, `checkPartition`,
and `checkCut` pass on every cut in `cuts`, then `IsValidSendovGapConst n (cNum / cDen)`. -/
theorem isValidSendovGapConst_of_cuts (n cNum cDen : ℕ)
    (b1 b2 b3 : List BoxSpec) (cuts : List CutSpec)
    (hGlob : checkGlobal n cNum cDen b1 b2 b3 = true)
    (hPart : checkPartition cuts = true)
    (hCuts : ∀ cut ∈ cuts, checkCut n cNum cDen cut = true) :
    IsValidSendovGapConst n ((cNum : ℝ) / (cDen : ℝ)) := by
  simp only [checkGlobal, Bool.and_eq_true, decide_eq_true_eq] at hGlob
  rcases hGlob with ⟨⟨⟨⟨⟨hn4, hcNum⟩, hcLt⟩, hb1⟩, hb2⟩, hb3⟩
  have hcDen : 0 < cDen := lt_trans hcNum hcLt
  have hcd_pos : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have hc_pos : (0 : ℝ) < (cNum : ℝ) / (cDen : ℝ) := div_pos (Nat.cast_pos.mpr hcNum) hcd_pos
  have hc_lt1 : (cNum : ℝ) / (cDen : ℝ) < 1 := by
    rw [div_lt_one hcd_pos]; exact_mod_cast hcLt
  intro p a hp
  have ha0 : 0 ≤ a := hp.2.2.2.1
  have ha1 : a ≤ 1 := hp.2.2.2.2.1
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · simpa using satisfiesSendovGap_zero hp
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · simpa using satisfiesSendovGap_one hp
  set c : ℝ := (cNum : ℝ) / (cDen : ℝ)
  set R : ℝ := 1 - c * a * (1 - a)
  have haR : a < R := by
    have hdiff : R - a = (1 - a) * (1 - c * a) := by simp only [R]; ring
    have h1a : 0 < 1 - a := by linarith
    have hca : c * a < 1 := by nlinarith
    nlinarith
  have hR : 0 < R := lt_trans ha0' haR
  have hR1 : R ≤ 1 := by
    have : 0 < c * a * (1 - a) := mul_pos (mul_pos hc_pos ha0') (by linarith)
    dsimp only [R]; linarith
  by_contra hno
  simp only [SatisfiesSendovGap, not_exists, not_and, not_le] at hno
  -- Extract root and critical-point tuples via `exists_roots_and_crit_tuples`:
  set m := n - 1
  have hnm : n = m + 1 := by omega
  have hm2 : 2 ≤ m := by omega
  have hp' : HasUnitDiskRoots p (m + 1) a := by rwa [← hnm]
  obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, _, _⟩ :=
    exists_roots_and_crit_tuples (by omega : 1 ≤ m) hp'
  have hd : ∀ j : Fin m, R ≤ ‖w j - (a : ℂ)‖ := by
    intro j
    have hw_root : p.derivative.IsRoot (w j) := by
      rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    exact (hno (w j) hw_root).le
  -- Set up shared `qt`, `mu`, `xt`, `yt`, `Jt` for both Polar and Origin channels:
  set qt : Fin m → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
  set mu : ℂ := ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ j : Fin m, qt j
  set xt : ℝ := mu.re
  set yt : ℝ := mu.im
  set Jt : ℂ := (∏ j : Fin m, qt j) * (∏ k : Fin m, z k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_norm : ∀ j : Fin m, ‖qt j‖ ≤ 1 := by
    intro j
    simp only [qt, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [div_le_one (by rw [norm_sub_rev]; linarith [hd j]), norm_sub_rev]
    exact hd j
  have hmu_norm : ‖mu‖ ≤ 1 := by
    simp only [mu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
    have hsum : ‖∑ j : Fin m, qt j‖ ≤ (m : ℝ) :=
      (norm_sum_le _ _).trans
        (by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hq_norm j)
    rw [one_div, inv_mul_le_iff₀ hm_pos]
    linarith
  have hxy : xt ^ 2 + yt ^ 2 ≤ 1 := by
    have h1 := Complex.normSq_eq_norm_sq mu
    rw [Complex.normSq_apply] at h1
    change xt * xt + yt * yt = ‖mu‖ ^ 2 at h1
    nlinarith [hmu_norm, norm_nonneg mu]
  have hxt_ge : -1 ≤ xt := by nlinarith [sq_nonneg yt]
  have hxt_le1 : xt ≤ 1 := by nlinarith [sq_nonneg yt]
  have hJ1 : ‖Jt‖ ≤ 1 := by
    simp only [Jt, norm_mul, norm_prod]
    have h1 : ∏ j : Fin m, ‖qt j‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hq_norm j)
    have h2 : ∏ k : Fin m, ‖z k‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hz_norm k)
    nlinarith [Finset.prod_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => norm_nonneg (qt j),
      Finset.prod_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => norm_nonneg (z k)]
  have hxt_eq : (1 / (m : ℝ)) * ∑ j : Fin m, (qt j).re = xt := by
    simp only [xt, mu, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
  -- Channel 1: Polar channel inequality
  have hpol_raw := polar_channel_P_R (by omega : 1 ≤ m) ha0' ha1' hR hp_fac hp'_fac hz_norm hd
  dsimp only at hpol_raw
  have hpol : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ (((n - 1 : ℕ) : ℝ) / 2) := by
    have h1 : (1 / (m : ℝ)) * ∑ j : Fin m, ((R : ℂ) / ((a : ℂ) - w j)).re = xt := hxt_eq
    change 1 ≤ ∫ t in (0 : ℝ)..1,
      (polarQuad a R ((1 / (m : ℝ)) * ∑ j : Fin m, ((R : ℂ) / ((a : ℂ) - w j)).re) t) ^
        ((m : ℝ) / 2) at hpol_raw
    rw [h1] at hpol_raw
    exact hpol_raw
  -- Channel 2: Origin channel inequality
  have horig_raw := origin_channel_exact hm2 ha0' haR hR1 hp_fac hp'_fac hz_norm hd
  dsimp only at horig_raw
  have hW_norm : ‖((originA n a : ℝ) : ℂ) - ((originB n a R : ℝ) : ℂ) * mu‖ =
      Real.sqrt ((originA n a - originB n a R * xt) ^ 2 + (originB n a R * yt) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_sub, xt, yt]
    congr 1; ring
  have horig : (n : ℝ) * R ^ (n - 1) ≤
      ‖Jt‖ * Real.sqrt ((originA n a - originB n a R * xt) ^ 2 + (originB n a R * yt) ^ 2) +
      (a * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (1 - ‖Jt‖ ^ 2) +
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * R ^ (n - 1) * (a / R) ^ 2 *
        ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
    have hm1_eq : m - 1 = n - 2 := by omega
    have hmp1_eq : m + 1 = n := hnm.symm
    change ((m + 1 : ℕ) : ℝ) * R ^ m ≤
      ‖Jt‖ * ‖((originA (m + 1) a : ℝ) : ℂ) - ((originB (m + 1) a R : ℝ) : ℂ) * mu‖ +
      (a * ((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2) +
      ((m + 1 : ℕ) : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 *
        ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2) at horig_raw
    rw [hmp1_eq, hm1_eq, hW_norm] at horig_raw
    exact horig_raw
  -- Global positivities at `a ∈ [0, 1]` from `checkGlobal`:
  have h01_lo : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ a := by simpa using ha0
  have h01_hi : a ≤ ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by simpa using ha1
  have hnR2m : 0 < (n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ) := by
    have h := checkBoxesCover_sound _ 0 1 1 1 b1 hb1 h01_lo h01_hi
    rw [nR2mList_eval n cNum cDen hcDen a] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hDp_pos : 0 < R * originA n a - a * ((n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ)) := by
    have h := checkBoxesCover_sound _ 0 1 1 1 b2 hb2 h01_lo h01_hi
    rw [dpList_eval n cNum cDen hcDen a] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hgrow_pos : 0 < ((n - 1 : ℕ) : ℝ) *
      (R * originA n a - a * ((n : ℝ) * R ^ 2 - ((n - 1 : ℕ) : ℝ))) - 2 * (n : ℝ) * a * R := by
    have h := checkBoxesCover_sound _ 0 1 1 1 b3 hb3 h01_lo h01_hi
    rw [growList_eval n cNum cDen hcDen a] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  -- Locate the cut containing `a`:
  obtain ⟨cut, hcut_mem, hcut_lo, hcut_hi⟩ := checkPartition_mem cuts hPart ha0 ha1
  have hcut := hCuts cut hcut_mem
  simp only [checkCut] at hcut
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcut
  rcases hcut with ⟨⟨⟨⟨hloOk, _hxRange⟩, hpIdOk⟩, hpBoxOk⟩, hbranch⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hloOk
  rcases hloOk with ⟨⟨⟨_, _⟩, hxDen⟩, hpScale⟩
  rw [beq_iff_eq] at hpIdOk
  -- Prove `0 < polarMarginGen n cNum cDen cut.x0 cut.x1 cut.xDen a` via Kronecker + `goodBox`:
  set rp : ℕ := match cut.mode with | .bdryAffine => 2 | _ => 0
  have hp_poly_eq : polarMarginPoly n cNum cDen cut.x0 cut.x1 cut.xDen =
      C (cut.pScale : ℤ) * ((1 : Polynomial ℤ) - X) ^ rp * toPolyDesc cut.pCert := by
    apply poly_eq_of_eval_big _ _
      (polarMarginBound n cNum cDen cut.x0 cut.x1 cut.xDen)
      (cut.pScale * 2 ^ rp * listNorm1 cut.pCert)
      (polyNorm1_polarMarginPoly_le n cNum cDen cut.x0 cut.x1 cut.xDen)
      (polyNorm1_scaled_factor_le cut.pScale rp cut.pCert)
    rw [polarMarginPoly_eval]
    have hpId' : polarMarginEvalZ n cNum cDen cut.x0 cut.x1 cut.xDen
        (((polarMarginBound n cNum cDen cut.x0 cut.x1 cut.xDen +
            cut.pScale * 2 ^ rp * listNorm1 cut.pCert : ℕ) : ℤ) + 2) =
        (cut.pScale : ℤ) * (1 - (((polarMarginBound n cNum cDen cut.x0 cut.x1 cut.xDen +
            cut.pScale * 2 ^ rp * listNorm1 cut.pCert : ℕ) : ℤ) + 2)) ^ rp *
          evalDescZ cut.pCert (((polarMarginBound n cNum cDen cut.x0 cut.x1 cut.xDen +
            cut.pScale * 2 ^ rp * listNorm1 cut.pCert : ℕ) : ℤ) + 2) := by
      cases hmode : cut.mode <;> simpa [rp, hmode] using hpIdOk
    rw [hpId']
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, toPolyDesc_eval]
  have hp_margin : 0 < polarMarginGen n cNum cDen cut.x0 cut.x1 cut.xDen a := by
    rw [← polarMarginPoly_aeval, hp_poly_eq]
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
      eq_intCast, Int.cast_natCast, map_natCast, toPolyDesc_aeval]
    have hsc_pos : (0 : ℝ) < (cut.pScale : ℝ) := Nat.cast_pos.mpr hpScale
    have h1a_pos : 0 < (1 - a) ^ rp := pow_pos (by linarith) rp
    have hcert_pos : 0 < evalDescReal cut.pCert a :=
      checkBoxesCover_sound cut.pCert cut.loN cut.loD cut.hiN cut.hiD cut.pBoxes hpBoxOk
        hcut_lo hcut_hi
    positivity
  -- Shared closure helper for `.interiorAffine` (`ro = 0`) and `.bdryAffine` (`ro = 1`):
  have hclose_affine : ∀ (ro : ℕ),
      let mo : ℕ := originMarginBound n cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen +
        cut.oScale * 2 ^ ro * listNorm1 cut.oCert
      let bo : ℤ := (mo : ℤ) + 2
      (((0 < cut.oScale) && (0 < cut.mNum) && (0 < cut.mDen)) &&
        (originMarginEvalZ n cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen bo ==
          (cut.oScale : ℤ) * (1 - bo) ^ ro * evalDescZ cut.oCert bo) &&
        checkBoxesCover cut.oCert cut.loN cut.loD cut.hiN cut.hiD cut.oBoxes &&
        (if (n - 2) % 2 == 0 then true
         else checkBoxesCover
           (capList cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen)
           cut.loN cut.loD cut.hiN cut.hiD cut.cBoxes)) = true → False := by
    intro ro
    dsimp only
    intro haff
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at haff
    rcases haff with ⟨⟨⟨hoPos, hoIdOk⟩, hoBoxOk⟩, hcapOk⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hoPos
    rcases hoPos with ⟨⟨hoScale, hmNum⟩, hmDen⟩
    rw [beq_iff_eq] at hoIdOk
    by_cases hxt_cut : xt ≤ ((cut.x0 : ℝ) + (cut.x1 : ℝ) * a) / (cut.xDen : ℝ)
    · exact polar_cut_contradiction hn4 hcDen hxDen ha0' ha1' hR hxt_ge hxt_cut hpol hp_margin
    · push Not at hxt_cut
      have ho_poly_eq : originMarginPoly n cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen =
          C (cut.oScale : ℤ) * ((1 : Polynomial ℤ) - X) ^ ro * toPolyDesc cut.oCert := by
        apply poly_eq_of_eval_big _ _
          (originMarginBound n cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen)
          (cut.oScale * 2 ^ ro * listNorm1 cut.oCert)
          (polyNorm1_originMarginPoly_le n cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen)
          (polyNorm1_scaled_factor_le cut.oScale ro cut.oCert)
        rw [originMarginPoly_eval, hoIdOk]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_C, toPolyDesc_eval]
      have ho_margin : 0 < originMarginGen n cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen a := by
        rw [← originMarginPoly_aeval, ho_poly_eq]
        simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
          eq_intCast, Int.cast_natCast, map_natCast, toPolyDesc_aeval]
        have hsc_pos : (0 : ℝ) < (cut.oScale : ℝ) := Nat.cast_pos.mpr hoScale
        have h1a_pos : 0 < (1 - a) ^ ro := pow_pos (by linarith) ro
        have hcert_pos : 0 < evalDescReal cut.oCert a :=
          checkBoxesCover_sound cut.oCert cut.loN cut.loD cut.hiN cut.hiD cut.oBoxes hoBoxOk
            hcut_lo hcut_hi
        positivity
      have hcap_cond : (n - 2) % 2 ≠ 0 →
          0 < ((cut.mNum : ℝ) / (cut.mDen : ℝ)) ^ 2 * R -
            2 * a * (1 - ((cut.x0 : ℝ) + (cut.x1 : ℝ) * a) / (cut.xDen : ℝ)) := by
        intro hodd
        have hbe : ((n - 2) % 2 == 0) = false := by simp [hodd]
        rw [hbe] at hcapOk
        simp only [Bool.false_eq_true, ↓reduceIte] at hcapOk
        have hc_pos_eval := checkBoxesCover_sound _ cut.loN cut.loD cut.hiN cut.hiD cut.cBoxes
          hcapOk hcut_lo hcut_hi
        rw [capList_eval cNum cDen cut.x0 cut.x1 cut.xDen cut.mNum cut.mDen hcDen hxDen hmDen a] at hc_pos_eval
        exact pos_of_mul_pos_right hc_pos_eval (by positivity)
      exact origin_cut_contradiction hn4 hcDen hxDen hmNum hmDen ha0' haR hxy
        (norm_nonneg Jt) hJ1 hxt_cut.le hxt_le1 hnR2m hDp_pos hgrow_pos horig hcap_cond ho_margin
  -- Branch on `cut.mode`:
  cases hmode : cut.mode with
  | polarOnly =>
    rw [hmode] at hbranch
    dsimp only at hbranch
    simp only [Bool.and_eq_true, beq_iff_eq] at hbranch
    rcases hbranch with ⟨hx0_eq, hx1_eq⟩
    have hxCut_eq1 : ((cut.x0 : ℝ) + (cut.x1 : ℝ) * a) / (cut.xDen : ℝ) = 1 := by
      rw [hx0_eq, hx1_eq]
      push_cast
      simp [Nat.cast_ne_zero.mpr hxDen.ne']
    exact polar_cut_contradiction hn4 hcDen hxDen ha0' ha1' hR hxt_ge
      (hxCut_eq1.symm ▸ hxt_le1) hpol hp_margin
  | interiorAffine =>
    rw [hmode] at hbranch
    dsimp only at hbranch
    exact hclose_affine 0 hbranch
  | bdryAffine =>
    rw [hmode] at hbranch
    dsimp only at hbranch
    exact hclose_affine 1 hbranch

end SendovGap
