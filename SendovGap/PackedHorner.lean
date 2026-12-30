/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap.Defs

public import Mathlib.Tactic.Linarith

/-!
# SendovGap.PackedHorner

Pure-kernel Kronecker-packed homogeneous Horner positivity engine (`goodBox`),
box-chain interval tiling (`checkBoxesCover`), and Kronecker polynomial-identity
soundness (`poly_eq_zero_of_eval_big`).

All computations execute strictly inside the Lean 4 kernel using GMP-backed `ℕ`/`ℤ`
arithmetic (`0 sorry`, `0 native_decide`, standard axioms only).

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial

namespace SendovGap

/-! ## Descending-Power `List ℤ` Evaluation & `Polynomial ℤ` Conversion -/

/-- `L¹` norm of an integer coefficient list. -/
def listNorm1 : List ℤ → ℕ
  | [] => 0
  | c :: rest => c.natAbs + listNorm1 rest

/-- Auxiliary Horner evaluation in `ℤ` for descending-power coefficient lists. -/
def evalDescZAux (x : ℤ) : ℤ → List ℤ → ℤ
  | acc, [] => acc
  | acc, c :: rest => evalDescZAux x (acc * x + c) rest

/-- Integer evaluation of a descending-power polynomial `p : List ℤ` at `x : ℤ`. -/
def evalDescZ (p : List ℤ) (x : ℤ) : ℤ :=
  evalDescZAux x 0 p

/-- Auxiliary Horner evaluation in `ℝ` for descending-power coefficient lists. -/
def evalDescRealAux (x : ℝ) : ℝ → List ℤ → ℝ
  | acc, [] => acc
  | acc, c :: rest => evalDescRealAux x (acc * x + (c : ℝ)) rest

/-- Real evaluation of a descending-power polynomial `p : List ℤ` at `x : ℝ`. -/
def evalDescReal (p : List ℤ) (x : ℝ) : ℝ :=
  evalDescRealAux x 0 p

/-- Auxiliary conversion from a descending-power `List ℤ` to `Polynomial ℤ`. -/
noncomputable def toPolyDescAux : Polynomial ℤ → List ℤ → Polynomial ℤ
  | acc, [] => acc
  | acc, c :: rest => toPolyDescAux (acc * X + C c) rest

/-- Convert a descending-power `List ℤ` to `Polynomial ℤ`. -/
noncomputable def toPolyDesc (p : List ℤ) : Polynomial ℤ :=
  toPolyDescAux 0 p

theorem toPolyDescAux_eval (acc : Polynomial ℤ) (p : List ℤ) (x : ℤ) :
    (toPolyDescAux acc p).eval x = evalDescZAux x (acc.eval x) p := by
  induction p generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    simp only [toPolyDescAux, evalDescZAux, ih, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]

theorem toPolyDesc_eval (p : List ℤ) (x : ℤ) :
    (toPolyDesc p).eval x = evalDescZ p x := by
  simpa [toPolyDesc, evalDescZ] using toPolyDescAux_eval 0 p x

theorem toPolyDescAux_aeval (acc : Polynomial ℤ) (p : List ℤ) (x : ℝ) :
    Polynomial.aeval x (toPolyDescAux acc p) = evalDescRealAux x (Polynomial.aeval x acc) p := by
  induction p generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    simp only [toPolyDescAux, evalDescRealAux, ih, map_add, map_mul, Polynomial.aeval_X,
      eq_intCast, map_intCast]

theorem toPolyDesc_aeval (p : List ℤ) (x : ℝ) :
    Polynomial.aeval x (toPolyDesc p) = evalDescReal p x := by
  simpa [toPolyDesc, evalDescReal] using toPolyDescAux_aeval 0 p x

/-! ## `L¹` Norm on `Polynomial ℤ` & Kronecker Polynomial Identity Soundness -/

/-- `L¹` coefficient norm `∑_i |P.coeff i|` on `Polynomial ℤ`. -/
noncomputable def polyNorm1 (P : Polynomial ℤ) : ℕ :=
  P.support.sum (fun i => (P.coeff i).natAbs)

private theorem natAbs_finset_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem polyNorm1_eq_sum_range (P : Polynomial ℤ) {N : ℕ} (hN : ∀ i ≥ N, P.coeff i = 0) :
    polyNorm1 P = ∑ i ∈ Finset.range N, (P.coeff i).natAbs := by
  unfold polyNorm1
  refine Finset.sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
  · rw [Polynomial.mem_support_iff] at hi
    rw [Finset.mem_range]
    by_contra hge
    exact hi (hN i (by omega))
  · have h0 : P.coeff i = 0 := by
      by_contra hne
      exact hi (Polynomial.mem_support_iff.mpr hne)
    simp [h0]

theorem polyNorm1_coeff_le (P : Polynomial ℤ) (i : ℕ) :
    (P.coeff i).natAbs ≤ polyNorm1 P := by
  by_cases h0 : P.coeff i = 0
  · simp [h0]
  · exact Finset.single_le_sum (f := fun j => (P.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Polynomial.mem_support_iff.mpr h0)

theorem polyNorm1_sum_range_le (P : Polynomial ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (P.coeff i).natAbs ≤ polyNorm1 P := by
  have hM : ∀ i ≥ max N (P.natDegree + 1), P.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [polyNorm1_eq_sum_range P hM]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
    (fun _ _ _ => Nat.zero_le _)

theorem polyNorm1_zero : polyNorm1 0 = 0 := by
  simp [polyNorm1]

theorem polyNorm1_C (c : ℤ) : polyNorm1 (C c) = c.natAbs := by
  rw [polyNorm1_eq_sum_range (C c) (N := 1) (fun i hi => by
    rw [Polynomial.coeff_C]; simp [show i ≠ 0 by omega])]
  simp

theorem polyNorm1_one : polyNorm1 (1 : Polynomial ℤ) = 1 := by
  simpa using polyNorm1_C 1

theorem polyNorm1_X : polyNorm1 (X : Polynomial ℤ) = 1 := by
  rw [polyNorm1_eq_sum_range X (N := 2) (fun i hi => by
    rw [Polynomial.coeff_X]; simp [show 1 ≠ i by omega])]
  simp [Finset.sum_range_succ]

theorem polyNorm1_neg (P : Polynomial ℤ) : polyNorm1 (-P) = polyNorm1 P := by
  have h1 : ∀ i ≥ P.natDegree + 1, (-P).coeff i = 0 := fun i hi => by
    rw [Polynomial.coeff_neg, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]
  have h2 : ∀ i ≥ P.natDegree + 1, P.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [polyNorm1_eq_sum_range (-P) h1, polyNorm1_eq_sum_range P h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_neg, Int.natAbs_neg]

theorem polyNorm1_add_le (P Q : Polynomial ℤ) :
    polyNorm1 (P + Q) ≤ polyNorm1 P + polyNorm1 Q := by
  set N := max P.natDegree Q.natDegree + 1
  have hP : ∀ i ≥ N, P.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ : ∀ i ≥ N, Q.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hPQ : ∀ i ≥ N, (P + Q).coeff i = 0 := fun i hi => by
    rw [Polynomial.coeff_add, hP i hi, hQ i hi, add_zero]
  rw [polyNorm1_eq_sum_range (P + Q) hPQ, polyNorm1_eq_sum_range P hP,
    polyNorm1_eq_sum_range Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem polyNorm1_sub_le (P Q : Polynomial ℤ) :
    polyNorm1 (P - Q) ≤ polyNorm1 P + polyNorm1 Q := by
  rw [sub_eq_add_neg]
  exact (polyNorm1_add_le P (-Q)).trans (by rw [polyNorm1_neg])

theorem polyNorm1_finset_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℤ) :
    polyNorm1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyNorm1 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [polyNorm1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyNorm1_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem polyNorm1_C_mul (c : ℤ) (Q : Polynomial ℤ) :
    polyNorm1 (C c * Q) = c.natAbs * polyNorm1 Q := by
  set N := Q.natDegree + 1
  have hQ : ∀ i ≥ N, Q.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcQ : ∀ i ≥ N, (C c * Q).coeff i = 0 := fun i hi => by
    rw [Polynomial.coeff_C_mul, hQ i hi, mul_zero]
  rw [polyNorm1_eq_sum_range (C c * Q) hcQ, polyNorm1_eq_sum_range Q hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, Int.natAbs_mul]

theorem polyNorm1_X_mul (Q : Polynomial ℤ) : polyNorm1 (X * Q) = polyNorm1 Q := by
  set N := Q.natDegree + 1
  have hQ : ∀ i ≥ N, Q.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hXQ : ∀ i ≥ N + 1, (X * Q).coeff i = 0 := fun i hi => by
    cases i with
    | zero => omega
    | succ j => rw [Polynomial.coeff_X_mul, hQ j (by omega)]
  rw [polyNorm1_eq_sum_range (X * Q) hXQ, Finset.sum_range_succ', Polynomial.coeff_X_mul_zero,
    Int.natAbs_zero, add_zero, polyNorm1_eq_sum_range Q hQ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_X_mul]

theorem polyNorm1_X_pow_mul (k : ℕ) (Q : Polynomial ℤ) :
    polyNorm1 (X ^ k * Q) = polyNorm1 Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, polyNorm1_X_mul, ih]

private theorem poly_eq_sum_range_C_mul_X_pow (P : Polynomial ℤ) :
    P = ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hjk
      simp [Polynomial.coeff_X_pow, hjk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [Polynomial.coeff_X_pow, show k ≠ j by omega]

theorem polyNorm1_mul_le (P Q : Polynomial ℤ) :
    polyNorm1 (P * Q) ≤ polyNorm1 P * polyNorm1 Q := by
  conv_lhs => rw [poly_eq_sum_range_C_mul_X_pow P, Finset.sum_mul]
  calc polyNorm1 (∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i * Q)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), polyNorm1 (C (P.coeff i) * X ^ i * Q) :=
        polyNorm1_finset_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs * polyNorm1 Q := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, polyNorm1_C_mul, polyNorm1_X_pow_mul]
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs) * polyNorm1 Q := by
        rw [Finset.sum_mul]
    _ = polyNorm1 P * polyNorm1 Q := by
        rw [← polyNorm1_eq_sum_range P (fun i hi =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))]

theorem polyNorm1_pow_le (P : Polynomial ℤ) (k : ℕ) :
    polyNorm1 (P ^ k) ≤ (polyNorm1 P) ^ k := by
  induction k with
  | zero => simp [polyNorm1_one]
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (polyNorm1_mul_le P (P ^ k)).trans (Nat.mul_le_mul_left _ ih)

theorem polyNorm1_toPolyDescAux_le (acc : Polynomial ℤ) (p : List ℤ) :
    polyNorm1 (toPolyDescAux acc p) ≤ polyNorm1 acc + listNorm1 p := by
  induction p generalizing acc with
  | nil => simp [toPolyDescAux, listNorm1]
  | cons c rest ih =>
    simp only [toPolyDescAux, listNorm1]
    have hstep : polyNorm1 (acc * X + C c) ≤ polyNorm1 acc + c.natAbs := by
      have h1 := polyNorm1_add_le (acc * X) (C c)
      have h2 : polyNorm1 (acc * X) ≤ polyNorm1 acc := by
        simpa [polyNorm1_X] using polyNorm1_mul_le acc X
      rw [polyNorm1_C] at h1
      omega
    exact (ih _).trans (by omega)

theorem polyNorm1_toPolyDesc_le (p : List ℤ) :
    polyNorm1 (toPolyDesc p) ≤ listNorm1 p := by
  simpa [toPolyDesc, polyNorm1_zero] using polyNorm1_toPolyDescAux_le 0 p

/-- **Kronecker Polynomial Identity Soundness:**
if `H : Polynomial ℤ` has `L¹` norm at most `M` and vanishes at `B = M + 2`, then `H = 0`. -/
theorem poly_eq_zero_of_eval_big (H : Polynomial ℤ) (M : ℕ)
    (hM : polyNorm1 H ≤ M) (heval : H.eval ((M : ℤ) + 2) = 0) : H = 0 := by
  by_contra hne
  set k := H.natDegree
  set B : ℤ := (M : ℤ) + 2
  have hB_eq : B = ((M + 2 : ℕ) : ℤ) := by dsimp only [B]; push_cast; ring
  have hev : H.eval B = H.coeff k * B ^ k + ∑ i ∈ Finset.range k, H.coeff i * B ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self k), Finset.sum_range_succ, add_comm]
  rw [heval] at hev
  have hlead_eq : H.coeff k * B ^ k = -(∑ i ∈ Finset.range k, H.coeff i * B ^ i) :=
    eq_neg_of_add_eq_zero_left hev.symm
  have hck_ne : H.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hck_pos : 1 ≤ (H.coeff k).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hck_ne)
  have hlhs_ge : (M + 2) ^ k ≤ (H.coeff k * B ^ k).natAbs := by
    rw [hB_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_right ((M + 2) ^ k) hck_pos
  have hrhs_eq : (H.coeff k * B ^ k).natAbs = (∑ i ∈ Finset.range k, H.coeff i * B ^ i).natAbs := by
    rw [hlead_eq, Int.natAbs_neg]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0] at hlhs_ge hrhs_eq
    simp at hlhs_ge hrhs_eq
    omega
  · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk'] at hlhs_ge hrhs_eq
    have htail_le : (∑ i ∈ Finset.range (k' + 1), H.coeff i * B ^ i).natAbs ≤ M * (M + 2) ^ k' := by
      calc (∑ i ∈ Finset.range (k' + 1), H.coeff i * B ^ i).natAbs
          ≤ ∑ i ∈ Finset.range (k' + 1), (H.coeff i * B ^ i).natAbs :=
            natAbs_finset_sum_le _ _
        _ = ∑ i ∈ Finset.range (k' + 1), (H.coeff i).natAbs * (M + 2) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hB_eq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        _ ≤ ∑ i ∈ Finset.range (k' + 1), (H.coeff i).natAbs * (M + 2) ^ k' := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hile : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hile)
        _ = (∑ i ∈ Finset.range (k' + 1), (H.coeff i).natAbs) * (M + 2) ^ k' := by
            rw [Finset.sum_mul]
        _ ≤ polyNorm1 H * (M + 2) ^ k' :=
            Nat.mul_le_mul_right _ (polyNorm1_sum_range_le H (k' + 1))
        _ ≤ M * (M + 2) ^ k' := Nat.mul_le_mul_right _ hM
    have hpow_pos : 0 < (M + 2) ^ k' := Nat.pow_pos (by omega)
    have hlt : M * (M + 2) ^ k' < (M + 2) ^ (k' + 1) := by
      rw [pow_succ']
      nlinarith
    omega

/-- Corollary: two `Polynomial ℤ` values with `L¹` norms bounded by `M₁, M₂` that agree at
`B = (M₁ + M₂) + 2` are identically equal. -/
theorem poly_eq_of_eval_big (P Q : Polynomial ℤ) (M₁ M₂ : ℕ)
    (h1 : polyNorm1 P ≤ M₁) (h2 : polyNorm1 Q ≤ M₂)
    (heq : P.eval (((M₁ + M₂ : ℕ) : ℤ) + 2) = Q.eval (((M₁ + M₂ : ℕ) : ℤ) + 2)) :
    P = Q := by
  have hsub : P - Q = 0 := by
    apply poly_eq_zero_of_eval_big (P - Q) (M₁ + M₂)
    · exact (polyNorm1_sub_le P Q).trans (Nat.add_le_add h1 h2)
    · rw [Polynomial.eval_sub, heq, sub_self]
  exact sub_eq_zero.mp hsub

/-! ## Kronecker-Packed Homogeneous Horner Positivity Engine (`goodBox`) -/

/-- Auxiliary integer homogeneous Horner evaluator. -/
def packedHornerAux (u v : ℤ) : ℤ → ℤ → List ℤ → ℤ
  | acc, _, [] => acc
  | acc, vp, c :: rest => packedHornerAux u v (acc * u + c * vp) (vp * v) rest

/-- Integer homogeneous Horner evaluation of `p` (descending powers) at `(u, v)`. -/
def packedHorner (p : List ℤ) (u v : ℤ) : ℤ :=
  match p with
  | [] => 0
  | a :: rest => packedHornerAux u v a v rest

/-- Check that `z` has `n` base-`b` digits all strictly in `(0, half)` and no higher digits. -/
def posDigits (b half : ℕ) : ℕ → ℕ → Bool
  | 0, z => z == 0
  | d + 1, z =>
    let a := z % b
    (0 < a) && (a < half) && posDigits b half d (z / b)

/-- Pure-kernel Kronecker-packed Möbius positivity certificate for `p` on `[l/s, h/s]`.
Uses balanced base `b = 2 * (bound + 1)` with GMP-accelerated `%` and `/`. -/
def goodBox (p : List ℤ) (l h s : ℕ) : Bool :=
  match p with
  | [] => false
  | _ :: rest =>
    if s == 0 || h ≤ l then false
    else
      let d := rest.length
      let bound := listNorm1 p * (max (l + h) (2 * s)) ^ d
      let half := bound + 1
      let b := 2 * half
      let z := packedHorner p ((l : ℤ) + (h : ℤ) * (b : ℤ)) ((s : ℤ) * (1 + (b : ℤ)))
      (0 < z) && posDigits b half (d + 1) z.toNat

/-- Real homogeneous Horner auxiliary evaluator (mirrors `packedHornerAux`). -/
def evalHomogRealAux (u v : ℝ) : ℝ → ℝ → List ℤ → ℝ
  | acc, _, [] => acc
  | acc, vp, c :: rest => evalHomogRealAux u v (acc * u + (c : ℝ) * vp) (vp * v) rest

/-- Polynomial homogeneous Horner auxiliary builder (mirrors `packedHornerAux`). -/
noncomputable def packedPolyAux (U V : Polynomial ℤ) :
    Polynomial ℤ → Polynomial ℤ → List ℤ → Polynomial ℤ
  | acc, _, [] => acc
  | acc, vp, c :: rest => packedPolyAux U V (acc * U + C c * vp) (vp * V) rest

/-- Homogenized Möbius polynomial `Q(X) = ∑ c_j U(X)^j V(X)^{d - j}`. -/
noncomputable def packedPoly (p : List ℤ) (U V : Polynomial ℤ) : Polynomial ℤ :=
  match p with
  | [] => 0
  | a :: rest => packedPolyAux U V (C a) V rest

private theorem evalHomogRealAux_cast (u v : ℤ) (acc vp : ℤ) (rest : List ℤ) :
    ((packedHornerAux u v acc vp rest : ℤ) : ℝ) =
      evalHomogRealAux (u : ℝ) (v : ℝ) (acc : ℝ) (vp : ℝ) rest := by
  induction rest generalizing acc vp with
  | nil => rfl
  | cons c rest ih =>
    simp only [packedHornerAux, evalHomogRealAux]
    rw [ih]
    push_cast
    rfl

private theorem evalHomogRealAux_eq_pow_mul_evalDescRealAux (u v : ℝ) (hv : v ≠ 0)
    (acc : ℝ) (k : ℕ) (rest : List ℤ) :
    evalHomogRealAux u v (acc * v ^ k) (v ^ (k + 1)) rest =
      v ^ (k + rest.length) * evalDescRealAux (u / v) acc rest := by
  induction rest generalizing acc k with
  | nil =>
    simp only [evalHomogRealAux, evalDescRealAux, List.length_nil, add_zero]
    ring
  | cons c rest ih =>
    simp only [evalHomogRealAux, evalDescRealAux, List.length_cons]
    have hacc : acc * v ^ k * u + (c : ℝ) * v ^ (k + 1) =
        (acc * (u / v) + (c : ℝ)) * v ^ (k + 1) := by
      rw [pow_succ]; field_simp [hv]
    have hvp : v ^ (k + 1) * v = v ^ (k + 2) := by ring
    have hlen : k + 1 + rest.length = k + (rest.length + 1) := by omega
    rw [hacc, hvp, ih (acc * (u / v) + (c : ℝ)) (k + 1), hlen]

private theorem packedPolyAux_eval (U V acc vp : Polynomial ℤ) (rest : List ℤ) (x : ℤ) :
    (packedPolyAux U V acc vp rest).eval x =
      packedHornerAux (U.eval x) (V.eval x) (acc.eval x) (vp.eval x) rest := by
  induction rest generalizing acc vp with
  | nil => rfl
  | cons c rest ih =>
    simp only [packedPolyAux, packedHornerAux, ih, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]

private theorem packedPolyAux_aeval (U V acc vp : Polynomial ℤ) (rest : List ℤ) (t : ℝ) :
    Polynomial.aeval t (packedPolyAux U V acc vp rest) =
      evalHomogRealAux (Polynomial.aeval t U) (Polynomial.aeval t V)
        (Polynomial.aeval t acc) (Polynomial.aeval t vp) rest := by
  induction rest generalizing acc vp with
  | nil => rfl
  | cons c rest ih =>
    simp only [packedPolyAux, evalHomogRealAux, ih, map_add, map_mul, eq_intCast, map_intCast]

private theorem coeff_mul_linear_top (P : Polynomial ℤ) (c₀ c₁ : ℤ) (k : ℕ)
    (hdeg : ∀ i > k, P.coeff i = 0) :
    (∀ i > k + 1, (P * (C c₀ + C c₁ * X)).coeff i = 0) ∧
    (P * (C c₀ + C c₁ * X)).coeff (k + 1) = P.coeff k * c₁ := by
  have hexp : P * (C c₀ + C c₁ * X) = C c₀ * P + X * (C c₁ * P) := by ring
  rw [hexp]
  refine ⟨fun i hi => ?_, ?_⟩
  · cases i with
    | zero => omega
    | succ j =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, hdeg (j + 1) (by omega), hdeg j (by omega)]
      ring
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, hdeg (k + 1) (by omega)]
    ring

private theorem packedPolyAux_bounds_and_top (l h s : ℕ) :
    let U : Polynomial ℤ := C (l : ℤ) + C (h : ℤ) * X
    let V : Polynomial ℤ := C (s : ℤ) + C (s : ℤ) * X
    let M : ℕ := max (l + h) (2 * s)
    ∀ (rest : List ℤ) (acc vp : Polynomial ℤ) (k A : ℕ),
      (∀ i > k, acc.coeff i = 0) →
      (∀ i > k + 1, vp.coeff i = 0) →
      polyNorm1 acc ≤ A * M ^ k →
      polyNorm1 vp ≤ M ^ (k + 1) →
      vp.coeff (k + 1) = (s : ℤ) ^ (k + 1) →
      (∀ i > k + rest.length, (packedPolyAux U V acc vp rest).coeff i = 0) ∧
      polyNorm1 (packedPolyAux U V acc vp rest) ≤ (A + listNorm1 rest) * M ^ (k + rest.length) ∧
      (packedPolyAux U V acc vp rest).coeff (k + rest.length) =
        packedHornerAux (h : ℤ) (s : ℤ) (acc.coeff k) ((s : ℤ) ^ (k + 1)) rest := by
  intro U V M rest
  have hU_norm : polyNorm1 U ≤ M := by
    have h1 := polyNorm1_add_le (C (l : ℤ)) (C (h : ℤ) * X)
    rw [polyNorm1_C, polyNorm1_C_mul, polyNorm1_X, mul_one, Int.natAbs_natCast,
      Int.natAbs_natCast] at h1
    exact h1.trans (le_max_left _ _)
  have hV_norm : polyNorm1 V ≤ M := by
    have h1 := polyNorm1_add_le (C (s : ℤ)) (C (s : ℤ) * X)
    rw [polyNorm1_C, polyNorm1_C_mul, polyNorm1_X, mul_one, Int.natAbs_natCast] at h1
    have h2 : s + s = 2 * s := by omega
    rw [h2] at h1
    exact h1.trans (le_max_right _ _)
  induction rest with
  | nil =>
    intro acc vp k A hdeg_acc _ hnorm_acc _ _
    refine ⟨by simpa [packedPolyAux] using hdeg_acc,
      by simpa [packedPolyAux, listNorm1] using hnorm_acc, ?_⟩
    simp [packedPolyAux, packedHornerAux]
  | cons c rest ih =>
    intro acc vp k A hdeg_acc hdeg_vp hnorm_acc hnorm_vp htop_vp
    have haccU := coeff_mul_linear_top acc (l : ℤ) (h : ℤ) k hdeg_acc
    have hvpV := coeff_mul_linear_top vp (s : ℤ) (s : ℤ) (k + 1) hdeg_vp
    have hdeg_acc' : ∀ i > k + 1, (acc * U + C c * vp).coeff i = 0 := fun i hi => by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, haccU.1 i hi, hdeg_vp i hi]
      ring
    have hdeg_vp' : ∀ i > k + 2, (vp * V).coeff i = 0 := hvpV.1
    have hnorm_acc' : polyNorm1 (acc * U + C c * vp) ≤ (A + c.natAbs) * M ^ (k + 1) := by
      have h1 := polyNorm1_add_le (acc * U) (C c * vp)
      have h2 : polyNorm1 (acc * U) ≤ A * M ^ (k + 1) := by
        calc polyNorm1 (acc * U) ≤ polyNorm1 acc * polyNorm1 U := polyNorm1_mul_le _ _
          _ ≤ (A * M ^ k) * M := Nat.mul_le_mul hnorm_acc hU_norm
          _ = A * M ^ (k + 1) := by rw [pow_succ, mul_assoc]
      have h3 : polyNorm1 (C c * vp) ≤ c.natAbs * M ^ (k + 1) := by
        rw [polyNorm1_C_mul]
        exact Nat.mul_le_mul_left _ hnorm_vp
      rw [Nat.add_mul]
      omega
    have hnorm_vp' : polyNorm1 (vp * V) ≤ M ^ (k + 2) := by
      calc polyNorm1 (vp * V) ≤ polyNorm1 vp * polyNorm1 V := polyNorm1_mul_le _ _
        _ ≤ M ^ (k + 1) * M := Nat.mul_le_mul hnorm_vp hV_norm
        _ = M ^ (k + 2) := by ring
    have htop_vp' : (vp * V).coeff (k + 2) = (s : ℤ) ^ (k + 2) := by
      rw [hvpV.2, htop_vp]; ring
    have htop_acc' : (acc * U + C c * vp).coeff (k + 1) =
        acc.coeff k * (h : ℤ) + c * (s : ℤ) ^ (k + 1) := by
      rw [Polynomial.coeff_add, haccU.2, Polynomial.coeff_C_mul, htop_vp]
    obtain ⟨h1, h2, h3⟩ := ih (acc * U + C c * vp) (vp * V) (k + 1) (A + c.natAbs)
      hdeg_acc' hdeg_vp' hnorm_acc' hnorm_vp' htop_vp'
    have hlen : k + (c :: rest).length = k + 1 + rest.length := by simp; omega
    have hnorm_eq : A + listNorm1 (c :: rest) = A + c.natAbs + listNorm1 rest := by
      simp [listNorm1]; omega
    refine ⟨?_, ?_, ?_⟩
    · simpa only [packedPolyAux, hlen] using h1
    · simpa only [packedPolyAux, hlen, hnorm_eq] using h2
    · simp only [packedPolyAux, packedHornerAux, hlen]
      have hs : (s : ℤ) ^ (k + 1) * (s : ℤ) = (s : ℤ) ^ (k + 1 + 1) := by ring
      rw [h3, htop_acc', hs]

/-- Balanced base-`b` digit-uniqueness theorem: if `b = 2 * half`, every `|q i| < half`,
and `∑_{i < n} q i * b^i = z` with `posDigits b half n z = true`, then every `q i > 0`. -/
private theorem posDigits_sound (half : ℕ) (_hhalf : 0 < half) :
    ∀ (n : ℕ) (q : ℕ → ℤ) (z : ℕ),
      (∀ i < n, (q i).natAbs < half) →
      (∑ i ∈ Finset.range n, q i * ((2 * half : ℕ) : ℤ) ^ i) = (z : ℤ) →
      posDigits (2 * half) half n z = true →
      ∀ i < n, (0 : ℤ) < q i := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ n ih =>
    intro q z hq_bd hsum hdig
    simp only [posDigits, Bool.and_eq_true, decide_eq_true_eq] at hdig
    rcases hdig with ⟨⟨ha_pos, ha_lt⟩, hdig_rest⟩
    set b : ℕ := 2 * half
    rw [Finset.sum_range_succ'] at hsum
    have hsum' : q 0 + (b : ℤ) * (∑ i ∈ Finset.range n, q (i + 1) * (b : ℤ) ^ i) = (z : ℤ) := by
      have hfactor : ∑ i ∈ Finset.range n, q (i + 1) * (b : ℤ) ^ (i + 1) =
          (b : ℤ) * ∑ i ∈ Finset.range n, q (i + 1) * (b : ℤ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]; ring
      change (∑ i ∈ Finset.range n, q (i + 1) * (b : ℤ) ^ (i + 1)) + q 0 * (b : ℤ) ^ 0 = (z : ℤ)
        at hsum
      rw [hfactor, pow_zero, mul_one, add_comm] at hsum
      exact hsum
    have hmod_div : ((z % b : ℕ) : ℤ) + (b : ℤ) * ((z / b : ℕ) : ℤ) = (z : ℤ) := by
      have h := Nat.mod_add_div z b
      exact_mod_cast h
    set S : ℤ := ∑ i ∈ Finset.range n, q (i + 1) * (b : ℤ) ^ i
    set k : ℤ := ((z / b : ℕ) : ℤ) - S
    have hdiff : q 0 - ((z % b : ℕ) : ℤ) = (b : ℤ) * k := by
      dsimp only [k, S]; linarith
    have hq0_abs : -(half : ℤ) < q 0 ∧ q 0 < (half : ℤ) := by
      have hlt : (q 0).natAbs < half := hq_bd 0 (by omega)
      cases hq0 : q 0 with
      | ofNat m =>
        rw [hq0] at hlt
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hlt ⊢
        omega
      | negSucc m =>
        rw [hq0] at hlt
        simp only [Int.natAbs_negSucc] at hlt
        rw [Int.negSucc_eq]
        omega
    have ha_gt0 : (0 : ℤ) < ((z % b : ℕ) : ℤ) := by exact_mod_cast ha_pos
    have ha_lt_h : ((z % b : ℕ) : ℤ) < (half : ℤ) := by exact_mod_cast ha_lt
    have hb_eq : (b : ℤ) = 2 * (half : ℤ) := by dsimp only [b]; push_cast; ring
    have hb_posZ : (0 : ℤ) < (b : ℤ) := by linarith
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : k ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ k := by omega
        nlinarith
    have hq0_eq : q 0 = ((z % b : ℕ) : ℤ) := by
      rw [hk0, mul_zero] at hdiff; linarith
    have hS_eq : S = ((z / b : ℕ) : ℤ) := by
      dsimp only [k] at hk0; linarith
    have hrest := ih (fun i => q (i + 1)) (z / b)
      (fun i hi => hq_bd (i + 1) (by omega)) hS_eq hdig_rest
    intro i hi
    cases i with
    | zero => linarith
    | succ j => exact hrest j (by omega)

/-- **Soundness of `goodBox`:** if `goodBox p l h s = true`, then `0 < evalDescReal p a`
for EVERY `a ∈ [l / s, h / s]`. -/
theorem goodBox_sound (p : List ℤ) (l h s : ℕ) (hcert : goodBox p l h s = true)
    {a : ℝ} (hlo : (l : ℝ) / (s : ℝ) ≤ a) (hhi : a ≤ (h : ℝ) / (s : ℝ)) :
    0 < evalDescReal p a := by
  cases p with
  | nil => simp [goodBox] at hcert
  | cons c₀ rest =>
    unfold goodBox at hcert
    dsimp only at hcert
    by_cases hbad : (s == 0 || decide (h ≤ l)) = true
    · rw [ite_eq_left hbad] at hcert
      cases hcert
    · rw [ite_eq_right hbad] at hcert
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at hbad
      rcases hbad with ⟨hs_ne, _hlh⟩
      have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
      have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      set d := rest.length
      set M := max (l + h) (2 * s)
      set bound := listNorm1 (c₀ :: rest) * M ^ d
      set half := bound + 1
      set b := 2 * half
      set U : Polynomial ℤ := C (l : ℤ) + C (h : ℤ) * X
      set V : Polynomial ℤ := C (s : ℤ) + C (s : ℤ) * X
      set Q : Polynomial ℤ := packedPoly (c₀ :: rest) U V
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      rcases hcert with ⟨hz_pos, hdig⟩
      have hz_pos' : 0 < packedHorner (c₀ :: rest) ((l : ℤ) + (h : ℤ) * (b : ℤ))
          ((s : ℤ) * (1 + (b : ℤ))) := hz_pos
      have hdig' : posDigits b half (d + 1)
          (packedHorner (c₀ :: rest) ((l : ℤ) + (h : ℤ) * (b : ℤ))
            ((s : ℤ) * (1 + (b : ℤ)))).toNat = true := hdig
      -- Apply degree, L¹ norm, and top-coefficient bounds to `Q`:
      have hV_deg : ∀ i > 1, V.coeff i = 0 := fun i hi => by
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
        simp [show i ≠ 0 by omega, show 1 ≠ i by omega]
      have hV_norm : polyNorm1 V ≤ M ^ 1 := by
        rw [pow_one]
        have h1 := polyNorm1_add_le (C (s : ℤ)) (C (s : ℤ) * X)
        rw [polyNorm1_C, polyNorm1_C_mul, polyNorm1_X, mul_one, Int.natAbs_natCast] at h1
        have h2 : s + s = 2 * s := by omega
        rw [h2] at h1
        exact h1.trans (le_max_right _ _)
      have hV_top : V.coeff 1 = (s : ℤ) ^ 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
        simp
      have hC_deg : ∀ i > 0, (C c₀).coeff i = 0 := fun i hi => by
        rw [Polynomial.coeff_C]; simp [show i ≠ 0 by omega]
      have hC_norm : polyNorm1 (C c₀) ≤ c₀.natAbs * M ^ 0 := by
        rw [polyNorm1_C, pow_zero, mul_one]
      obtain ⟨hQ_deg, hQ_norm, hQ_top⟩ :=
        packedPolyAux_bounds_and_top l h s rest (C c₀) V 0 c₀.natAbs
          hC_deg hV_deg hC_norm hV_norm hV_top
      simp only [zero_add] at hQ_deg hQ_norm hQ_top
      change ∀ i > d, Q.coeff i = 0 at hQ_deg
      have hQ_norm' : polyNorm1 Q ≤ bound := by
        simpa only [Q, packedPoly, listNorm1, bound] using hQ_norm
      have hQ_top' : Q.coeff d = packedHorner (c₀ :: rest) (h : ℤ) (s : ℤ) := by
        simpa only [Q, packedPoly, packedHorner, Polynomial.coeff_C_zero, pow_one] using hQ_top
      -- Evaluate `Q` at `b` and match `packedHorner`:
      have hU_eval : U.eval (b : ℤ) = (l : ℤ) + (h : ℤ) * (b : ℤ) := by
        simp [U]
      have hV_eval : V.eval (b : ℤ) = (s : ℤ) * (1 + (b : ℤ)) := by
        simp [V]; ring
      have hQ_eval_b : Q.eval (b : ℤ) =
          packedHorner (c₀ :: rest) ((l : ℤ) + (h : ℤ) * (b : ℤ)) ((s : ℤ) * (1 + (b : ℤ))) := by
        simpa only [Q, packedPoly, packedHorner, hU_eval, hV_eval, Polynomial.eval_C] using
          packedPolyAux_eval U V (C c₀) V rest (b : ℤ)
      have hQ_sum : ∑ i ∈ Finset.range (d + 1), Q.coeff i * (b : ℤ) ^ i =
          ((Q.eval (b : ℤ)).toNat : ℤ) := by
        have hnatDeg : Q.natDegree ≤ d := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          exact fun i hi => hQ_deg i hi
        rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hnatDeg), hQ_eval_b]
        exact (Int.toNat_of_nonneg (le_of_lt hz_pos')).symm
      -- Conclude EVERY coefficient `Q.coeff i > 0` for `0 ≤ i ≤ d`!
      have hQ_pos : ∀ i < d + 1, (0 : ℤ) < Q.coeff i := by
        apply posDigits_sound half (by omega) (d + 1) (fun i => Q.coeff i) _
        · intro i _
          exact lt_of_le_of_lt ((polyNorm1_coeff_le Q i).trans hQ_norm') (Nat.lt_succ_self bound)
        · exact hQ_sum
        · rw [hQ_eval_b]; exact hdig'
      -- Helper linking `evalDescReal (c₀ :: rest)` to `evalHomogRealAux`:
      have heval_homog : ∀ u v : ℝ, v ≠ 0 →
          evalHomogRealAux u v (c₀ : ℝ) v rest = v ^ d * evalDescReal (c₀ :: rest) (u / v) := by
        intro u v hv
        have h1 := evalHomogRealAux_eq_pow_mul_evalDescRealAux u v hv (c₀ : ℝ) 0 rest
        simp only [pow_zero, mul_one, pow_one, zero_add] at h1
        rw [h1]
        congr 1
        simp [evalDescReal, evalDescRealAux]
      -- Split on `a = h / s` vs `a < h / s`:
      rcases eq_or_lt_of_le hhi with rfl | ha_lt
      · have htop_pos : (0 : ℝ) < (Q.coeff d : ℝ) := by
          exact_mod_cast hQ_pos d (Nat.lt_succ_self d)
        rw [hQ_top', packedHorner, evalHomogRealAux_cast] at htop_pos
        push_cast at htop_pos
        rw [heval_homog _ _ hsR_pos.ne'] at htop_pos
        exact pos_of_mul_pos_right htop_pos (pow_nonneg hsR_pos.le d)
      · -- Set `t = (s * a - l) / (h - s * a) ≥ 0`:
        have hsa_lt_h : (s : ℝ) * a < (h : ℝ) := by
          have := (lt_div_iff₀ hsR_pos).mp ha_lt; linarith
        have hl_le_sa : (l : ℝ) ≤ (s : ℝ) * a := by
          have := (div_le_iff₀ hsR_pos).mp hlo; linarith
        have hden_pos : 0 < (h : ℝ) - (s : ℝ) * a := by linarith
        set t : ℝ := ((s : ℝ) * a - (l : ℝ)) / ((h : ℝ) - (s : ℝ) * a)
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) hden_pos.le
        have hU_t : Polynomial.aeval t U = (l : ℝ) + (h : ℝ) * t := by
          simp only [U, map_add, map_mul, Polynomial.aeval_X, eq_intCast, Int.cast_natCast,
            map_natCast]
        have hV_t : Polynomial.aeval t V = (s : ℝ) * (1 + t) := by
          simp only [V, map_add, map_mul, Polynomial.aeval_X, eq_intCast, Int.cast_natCast,
            map_natCast]
          ring
        have hV_t_pos : 0 < Polynomial.aeval t V := by
          rw [hV_t]; positivity
        have h1t : 1 + t = ((h : ℝ) - (l : ℝ)) / ((h : ℝ) - (s : ℝ) * a) := by
          simp only [t]; field_simp [hden_pos.ne'] <;> ring
        have hhl_ne : (h : ℝ) - (l : ℝ) ≠ 0 := by linarith
        have hratio : Polynomial.aeval t U / Polynomial.aeval t V = a := by
          rw [hU_t, hV_t, h1t]
          simp only [t]
          field_simp [hsR_pos.ne', hden_pos.ne', hhl_ne] <;> ring
        have hQ_t_eq : Polynomial.aeval t Q =
            (Polynomial.aeval t V) ^ d * evalDescReal (c₀ :: rest) a := by
          have h1 : Polynomial.aeval t Q =
              evalHomogRealAux (Polynomial.aeval t U) (Polynomial.aeval t V) (c₀ : ℝ)
                (Polynomial.aeval t V) rest := by
            simpa only [Q, packedPoly, eq_intCast, map_intCast] using
              packedPolyAux_aeval U V (C c₀) V rest t
          rw [h1, heval_homog _ _ hV_t_pos.ne', hratio]
        have hQ_t_pos : 0 < Polynomial.aeval t Q := by
          have hpoly_sum : Q = ∑ i ∈ Finset.range (d + 1), C (Q.coeff i) * X ^ i := by
            ext k
            rw [Polynomial.finsetSum_coeff]
            by_cases hk : k ≤ d
            · rw [Finset.sum_eq_single k]
              · simp [Polynomial.coeff_X_pow]
              · intro j _ hjk
                simp [Polynomial.coeff_X_pow, hjk.symm]
              · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
            · rw [hQ_deg k (by omega)]
              symm
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              simp [Polynomial.coeff_X_pow, show k ≠ j by omega]
          conv_rhs => rw [hpoly_sum]
          rw [map_sum]
          have hterm_nn : ∀ i ∈ Finset.range (d + 1),
              0 ≤ Polynomial.aeval t (C (Q.coeff i) * X ^ i) := by
            intro i hi
            simp only [map_mul, map_pow, Polynomial.aeval_X, eq_intCast, map_intCast]
            have hc_pos : (0 : ℝ) < (Q.coeff i : ℝ) := by
              exact_mod_cast hQ_pos i (Finset.mem_range.mp hi)
            positivity
          refine Finset.sum_pos' hterm_nn ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [pow_zero, mul_one, eq_intCast, map_intCast]
          exact_mod_cast hQ_pos 0 (by omega)
        rw [hQ_t_eq] at hQ_t_pos
        exact pos_of_mul_pos_right hQ_t_pos (pow_nonneg hV_t_pos.le d)

/-! ## Contiguous Box-Chain Interval Tiling (`checkBoxesCover`) -/

/-- A single rational sub-interval `[l / s, h / s]` for `goodBox`. -/
structure BoxSpec where
  l : ℕ
  h : ℕ
  s : ℕ
  deriving Repr, DecidableEq

/-- Verify a non-empty contiguous chain of `goodBox` sub-intervals ending at `hiN / hiD`. -/
def checkBoxesChain (p : List ℤ) (hiN hiD : ℕ) : BoxSpec → List BoxSpec → Bool
  | cur, [] =>
    goodBox p cur.l cur.h cur.s && (cur.h * hiD == hiN * cur.s)
  | cur, nxt :: rest =>
    goodBox p cur.l cur.h cur.s &&
    (0 < nxt.s) && (cur.h * nxt.s == nxt.l * cur.s) &&
    checkBoxesChain p hiN hiD nxt rest

/-- Verify that `boxes` tile `[loN / loD, hiN / hiD]` contiguously with `goodBox p = true`. -/
def checkBoxesCover (p : List ℤ) (loN loD hiN hiD : ℕ) (boxes : List BoxSpec) : Bool :=
  match boxes with
  | [] => false
  | b0 :: rest =>
    (0 < loD) && (0 < hiD) &&
    (0 < b0.s) && (b0.l * loD == loN * b0.s) &&
    checkBoxesChain p hiN hiD b0 rest

private theorem checkBoxesChain_sound (p : List ℤ) (hiN hiD : ℕ) (hhiD : 0 < hiD) :
    ∀ (rest : List BoxSpec) (cur : BoxSpec),
      0 < cur.s →
      checkBoxesChain p hiN hiD cur rest = true →
      ∀ (a : ℝ), (cur.l : ℝ) / (cur.s : ℝ) ≤ a → a ≤ (hiN : ℝ) / (hiD : ℝ) →
        0 < evalDescReal p a := by
  intro rest
  induction rest with
  | nil =>
    intro cur hcs hcert a hlo hhi
    simp only [checkBoxesChain, Bool.and_eq_true, beq_iff_eq] at hcert
    rcases hcert with ⟨hgb, hend⟩
    have hhi_eq : (cur.h : ℝ) / (cur.s : ℝ) = (hiN : ℝ) / (hiD : ℝ) := by
      have h1 : (cur.h : ℝ) * (hiD : ℝ) = (hiN : ℝ) * (cur.s : ℝ) := by exact_mod_cast hend
      have hcsR : (cur.s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcs.ne'
      have hhiR : (hiD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hhiD.ne'
      rw [div_eq_div_iff hcsR hhiR]; exact h1
    exact goodBox_sound p cur.l cur.h cur.s hgb hlo (hhi_eq ▸ hhi)
  | cons nxt rest ih =>
    intro cur hcs hcert a hlo hhi
    simp only [checkBoxesChain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨⟨hgb, hns⟩, habut⟩, hrest⟩
    by_cases ha_cur : a ≤ (cur.h : ℝ) / (cur.s : ℝ)
    · exact goodBox_sound p cur.l cur.h cur.s hgb hlo ha_cur
    · push Not at ha_cur
      have hmid_eq : (cur.h : ℝ) / (cur.s : ℝ) = (nxt.l : ℝ) / (nxt.s : ℝ) := by
        have h1 : (cur.h : ℝ) * (nxt.s : ℝ) = (nxt.l : ℝ) * (cur.s : ℝ) := by exact_mod_cast habut
        have hcsR : (cur.s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcs.ne'
        have hnsR : (nxt.s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hns.ne'
        rw [div_eq_div_iff hcsR hnsR]; exact h1
      exact ih nxt hns hrest a (hmid_eq ▸ ha_cur.le) hhi

/-- **Soundness of `checkBoxesCover`:** if `checkBoxesCover p loN loD hiN hiD boxes = true`,
then `0 < evalDescReal p a` for EVERY `a ∈ [loN / loD, hiN / hiD]`. -/
theorem checkBoxesCover_sound (p : List ℤ) (loN loD hiN hiD : ℕ) (boxes : List BoxSpec)
    (hcert : checkBoxesCover p loN loD hiN hiD boxes = true)
    {a : ℝ} (hlo : (loN : ℝ) / (loD : ℝ) ≤ a) (hhi : a ≤ (hiN : ℝ) / (hiD : ℝ)) :
    0 < evalDescReal p a := by
  cases boxes with
  | nil => simp [checkBoxesCover] at hcert
  | cons b0 rest =>
    simp only [checkBoxesCover, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨hloD, hhiD⟩, hb0s⟩, hstart⟩, hchain⟩
    have hstart_eq : (b0.l : ℝ) / (b0.s : ℝ) = (loN : ℝ) / (loD : ℝ) := by
      have h1 : (b0.l : ℝ) * (loD : ℝ) = (loN : ℝ) * (b0.s : ℝ) := by exact_mod_cast hstart
      have hbsR : (b0.s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0s.ne'
      have hloR : (loD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hloD.ne'
      rw [div_eq_div_iff hbsR hloR]; exact h1
    exact checkBoxesChain_sound p hiN hiD hhiD rest b0 hb0s hchain a (hstart_eq ▸ hlo) hhi

end SendovGap
