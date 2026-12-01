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

import Mathlib.Tactic

/-!
# SendovGap.Basic

Core definitions and shared analytical/algebraic infrastructure for quantitative
Sendov critical-gap bounds (`Pod 9` + `AS10`):
- `HasUnitDiskRoots p n a`, `SatisfiesSendovGap p a R`, `IsValidSendovGapConst n c`
- Endpoint theorems at `a = 0` and `a = 1` (Rubinstein 1968), Gauss–Lucas disk bound,
  and the logarithmic-derivative critical-point identity
- Universal unit-disk defect inequality and Cohn's first Schur–Cohn step `SC2`
- Lemma 1.1 (`R`-scaled Polar Channel) and Lemma 1.2 (`R`-scaled Origin Channel, all `n ≥ 3`)
- 3-line deduction of `c_n ≥ 1 / n` from the explicit Borcea 2-variance hypothesis
- Pure-kernel rational (`ℚ`) and integer (`ℤ`) Bernstein positivity/non-negativity engines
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

/-- Rational tangent majorant `K_R(a, xt)` for `|W_R|` in Lemma 1.2(2). -/
noncomputable def originK (n : ℕ) (a R xt : ℝ) : ℝ :=
  (originA n a - originB n a R) +
    originA n a * originB n a R * (1 - xt) / (originA n a - originB n a R)

/-! ## Root and Critical-Point Tuples & Gauss–Lucas -/

/-- Helper: product over a mapped list equals `Finset.prod` over `Fin l.length`. -/
theorem list_prod_map_eq_fin_prod {α β : Type*} [CommMonoid β] (l : List α) (f : α → β) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, Fin.prod_univ_succ]
    rfl

/-- Helper: sum over `(List.range n).map f` equals `∑ i ∈ Finset.range n, f i`. -/
theorem list_sum_map_range {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Every critical point of `p ∈ S_n(a)` (`HasUnitDiskRoots p n a`, `n ≥ 2`) lies in the
closed unit disk (immediate corollary of Mathlib's Gauss–Lucas theorem). -/
theorem gauss_lucas_unit_disk {p : Polynomial ℂ} {n : ℕ} {a : ℝ}
    (hp : HasUnitDiskRoots p n a) {w : ℂ} (hw : p.derivative.IsRoot w) :
    ‖w‖ ≤ 1 := by
  rcases hp with ⟨hmon, hdeg, hn, _, _, _, hroots⟩
  have hpos : (0 : WithBot ℕ) < p.degree := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast (show 0 < n by omega)
  have hmem : w ∈ p.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet_of_ne]
    · simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hw
    · intro hzero
      have hlc : p.derivative.leadingCoeff = (n : ℂ) := by
        rw [Polynomial.leadingCoeff_derivative, hmon.leadingCoeff, hdeg, one_mul]
      rw [hzero, Polynomial.leadingCoeff_zero] at hlc
      exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hlc.symm
  have hconv : w ∈ convexHull ℝ (p.rootSet ℂ) :=
    Polynomial.rootSet_derivative_subset_convexHull_rootSet hpos hmem
  have hsub : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Polynomial.mem_rootSet_of_ne hmon.ne_zero] at hz
    exact hroots z (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz)
  have hball : w ∈ Metric.closedBall (0 : ℂ) 1 := by
    have h1 := convexHull_mono hsub hconv
    rwa [(convex_closedBall (0 : ℂ) 1).convexHull_eq] at h1
  simpa [Metric.mem_closedBall, dist_zero_right] using hball

/-- Helper: a polynomial `q` over `ℂ` of degree `m` factors as
`C q.leadingCoeff * ∏ j : Fin q.natDegree, (X - C (r j))` with every `r j` a root of `q`. -/
theorem exists_fin_factorization (q : Polynomial ℂ) (hq : q ≠ 0) :
    ∃ r : Fin q.natDegree → ℂ,
      q = C q.leadingCoeff * ∏ j : Fin q.natDegree, (X - C (r j)) ∧
      ∀ j, q.IsRoot (r j) := by
  have hsp : q.Splits := IsAlgClosed.splits q
  have hcard : q.roots.card = q.natDegree := hsp.natDegree_eq_card_roots.symm
  let l := q.roots.toList
  have hl_len : l.length = q.natDegree := by simpa [l] using hcard
  let r : Fin q.natDegree → ℂ := fun j => l.get (j.cast hl_len.symm)
  refine ⟨r, ?_, ?_⟩
  · conv_lhs => rw [hsp.eq_prod_roots]
    congr 1
    have hcoe : (l : Multiset ℂ) = q.roots := Multiset.coe_toList q.roots
    conv_lhs => rw [← hcoe]
    rw [Multiset.map_coe, Multiset.prod_coe, list_prod_map_eq_fin_prod]
    refine Finset.prod_bij (fun i _ => i.cast hl_len) (by simp) ?_ ?_ (by intro i _; rfl)
    · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _; exact ⟨b.cast hl_len.symm, Finset.mem_univ _, by ext; rfl⟩
  · intro j
    have hmem : r j ∈ q.roots := by
      have : r j ∈ l := List.get_mem _ _
      rwa [← Multiset.mem_toList]
    exact (Polynomial.mem_roots hq).mp hmem

/-- Extract indexed tuples `z, w : Fin m → ℂ` of the remaining `m = n - 1` roots and all `m`
critical points of `p` satisfying `HasUnitDiskRoots p (m + 1) a`. -/
theorem exists_roots_and_crit_tuples {p : Polynomial ℂ} {m : ℕ} {a : ℝ}
    (hm : 1 ≤ m) (hp : HasUnitDiskRoots p (m + 1) a) :
    ∃ z w : Fin m → ℂ,
      p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)) ∧
      p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)) ∧
      (∀ k, ‖z k‖ ≤ 1) ∧
      (∀ j, ‖w j‖ ≤ 1) ∧
      p.derivative.eval (a : ℂ) = ∏ k : Fin m, ((a : ℂ) - z k) ∧
      ∏ k : Fin m, ((a : ℂ) - z k) = (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, ((a : ℂ) - w j) := by
  rcases hp with ⟨hmon, hdeg, hn, ha0, ha1, hroota, hroots⟩
  have hdvd : (X - C (a : ℂ)) ∣ p := Polynomial.dvd_iff_isRoot.mpr hroota
  rcases hdvd with ⟨Q, hQ⟩
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ; exact hmon.ne_zero hQ
  have hQmon : Q.Monic := by
    have h1 : (X - C (a : ℂ)).Monic := Polynomial.monic_X_sub_C _
    have hlc : (X - C (a : ℂ)).leadingCoeff * Q.leadingCoeff = p.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, ← hQ]
    simpa [Polynomial.Monic, h1.leadingCoeff, hmon.leadingCoeff] using hlc
  have hQdeg : Q.natDegree = m := by
    have h1 : p.natDegree = (X - C (a : ℂ)).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hQne]
    rw [hdeg, Polynomial.natDegree_X_sub_C] at h1
    omega
  obtain ⟨z₀, hz₀_fac, hz₀_root⟩ := exists_fin_factorization Q hQne
  let z : Fin m → ℂ := fun k => z₀ (k.cast hQdeg.symm)
  have hQ_fac : Q = ∏ k : Fin m, (X - C (z k)) := by
    conv_lhs => rw [hz₀_fac]
    rw [hQmon.leadingCoeff, map_one, one_mul]
    refine Finset.prod_bij (fun i _ => i.cast hQdeg) (by simp) ?_ ?_ (by intro i _; rfl)
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨j.cast hQdeg.symm, Finset.mem_univ _, by ext; rfl⟩
  have hp_fac : p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)) := by rw [hQ, hQ_fac]
  have hp'_lc : p.derivative.leadingCoeff = ((m + 1 : ℕ) : ℂ) := by
    rw [Polynomial.leadingCoeff_derivative, hmon.leadingCoeff, hdeg, one_mul]
  have hp'_ne : p.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hp'_lc
    exact (Nat.cast_ne_zero.mpr (by omega : m + 1 ≠ 0)) hp'_lc.symm
  have hp'_deg : p.derivative.natDegree = m := by
    rw [Polynomial.natDegree_derivative, hdeg]; omega
  obtain ⟨w₀, hw₀_fac, hw₀_root⟩ := exists_fin_factorization p.derivative hp'_ne
  let w : Fin m → ℂ := fun j => w₀ (j.cast hp'_deg.symm)
  have hp'_fac : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)) := by
    conv_lhs => rw [hw₀_fac]
    rw [hp'_lc]
    congr 1
    refine Finset.prod_bij (fun i _ => i.cast hp'_deg) (by simp) ?_ ?_ (by intro i _; rfl)
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨j.cast hp'_deg.symm, Finset.mem_univ _, by ext; rfl⟩
  have hz_norm : ∀ k, ‖z k‖ ≤ 1 := by
    intro k
    apply hroots (z k)
    rw [Polynomial.IsRoot, hQ, Polynomial.eval_mul]
    have hzk : Q.IsRoot (z k) := hz₀_root (k.cast hQdeg.symm)
    simp [Polynomial.IsRoot.def.mp hzk]
  have hw_norm : ∀ j, ‖w j‖ ≤ 1 := fun j =>
    gauss_lucas_unit_disk ⟨hmon, hdeg, hn, ha0, ha1, hroota, hroots⟩
      (hw₀_root (j.cast hp'_deg.symm))
  have hp'_eval_a : p.derivative.eval (a : ℂ) = ∏ k : Fin m, ((a : ℂ) - z k) := by
    have hderiv : p.derivative = Q + (X - C (a : ℂ)) * Q.derivative := by
      rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    rw [hderiv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, hQ_fac,
      Polynomial.eval_prod]
    simp
  have hprod_eq : ∏ k : Fin m, ((a : ℂ) - z k) =
      (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, ((a : ℂ) - w j) := by
    rw [← hp'_eval_a, hp'_fac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp
  exact ⟨z, w, hp_fac, hp'_fac, hz_norm, hw_norm, hp'_eval_a, hprod_eq⟩

/-- Derivative of a finite product of linear factors `∏ i ∈ s, (X - C (r i))` over any CommRing. -/
theorem derivative_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → R) :
    (∏ i ∈ s, (X - C (r i))).derivative =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (r j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
      one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]

/-- Coefficient of `X^(card s - 1)` in `∏ i ∈ s, (X - C (r i))` equals `- ∑ i ∈ s, r i`. -/
theorem coeff_prod_X_sub_C_pred {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → R) (hs : 1 ≤ s.card) :
    (∏ i ∈ s, (X - C (r i))).coeff (s.card - 1) = - ∑ i ∈ s, r i := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel,
      Finset.sum_insert ha]
    have hmon : (∏ i ∈ s, (X - C (r i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
    have hdeg : (∏ i ∈ s, (X - C (r i))).natDegree = s.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    rcases Nat.eq_zero_or_pos s.card with hs0 | hspos
    · have hse : s = ∅ := Finset.card_eq_zero.mp hs0
      subst hse; simp
    · rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hcard_eq : s.card = (s.card - 1) + 1 := (Nat.sub_add_cancel hspos).symm
      have hx : (X * ∏ i ∈ s, (X - C (r i))).coeff s.card =
          (∏ i ∈ s, (X - C (r i))).coeff (s.card - 1) := by
        conv_lhs => rw [hcard_eq]
        exact Polynomial.coeff_X_mul _ _
      have h1 : (∏ i ∈ s, (X - C (r i))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmon.leadingCoeff
      rw [hx, h1, ih hspos]; ring

/-- Logarithmic-derivative identity `∑ j, (a - w j)⁻¹ = 2 * ∑ k, (a - z k)⁻¹` for
`p = (X - C a) * ∏ (X - C (z k))` and `p' = n * ∏ (X - C (w j))` when `p'(a) ≠ 0`. -/
theorem sum_inv_sub_crit_eq_two_mul_sum_inv_sub_root {p : Polynomial ℂ} {m : ℕ} {a : ℂ}
    {z w : Fin m → ℂ} (hn : ((m + 1 : ℕ) : ℂ) ≠ 0)
    (hp : p = (X - C a) * ∏ k : Fin m, (X - C (z k)))
    (hp' : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
    (hpa : p.derivative.eval a ≠ 0) :
    ∑ j : Fin m, (a - w j)⁻¹ = 2 * ∑ k : Fin m, (a - z k)⁻¹ := by
  set Q : Polynomial ℂ := ∏ k : Fin m, (X - C (z k))
  set W : Polynomial ℂ := ∏ j : Fin m, (X - C (w j))
  have hp'_Q : p.derivative = Q + (X - C a) * Q.derivative := by
    rw [hp, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
  have hp''_Q : p.derivative.derivative = 2 * Q.derivative + (X - C a) * Q.derivative.derivative := by
    rw [hp'_Q, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X_sub_C, one_mul]
    ring
  have hQa : Q.eval a ≠ 0 := by
    intro h0; apply hpa
    rw [hp'_Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, h0]
  have hWa : W.eval a ≠ 0 := by
    intro h0; apply hpa; rw [hp', Polynomial.eval_mul, Polynomial.eval_C, h0, mul_zero]
  have hQ_log : Q.derivative.eval a / Q.eval a = ∑ k : Fin m, (a - z k)⁻¹ := by
    have hQev : Q.eval a = ∏ k : Fin m, (a - z k) := by simp [Q, Polynomial.eval_prod]
    have hQ'ev : Q.derivative.eval a = ∑ k : Fin m, ∏ l ∈ Finset.univ.erase k, (a - z l) := by
      simp [Q, derivative_prod_X_sub_C, Polynomial.eval_finsetSum, Polynomial.eval_prod]
    rw [hQ'ev, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : a - z k ≠ 0 := fun h0 => hQa (by rw [hQev]; exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
    have hsplit : Q.eval a = (a - z k) * ∏ l ∈ Finset.univ.erase k, (a - z l) := by
      rw [hQev, Finset.mul_prod_erase Finset.univ (fun l => a - z l) (Finset.mem_univ k)]
    have hprod_ne : ∏ l ∈ Finset.univ.erase k, (a - z l) ≠ 0 := fun h0 => hQa (by rw [hsplit, h0, mul_zero])
    rw [hsplit]; field_simp [hne, hprod_ne]
  have hW_log : W.derivative.eval a / W.eval a = ∑ j : Fin m, (a - w j)⁻¹ := by
    have hWev : W.eval a = ∏ j : Fin m, (a - w j) := by simp [W, Polynomial.eval_prod]
    have hW'ev : W.derivative.eval a = ∑ j : Fin m, ∏ l ∈ Finset.univ.erase j, (a - w l) := by
      simp [W, derivative_prod_X_sub_C, Polynomial.eval_finsetSum, Polynomial.eval_prod]
    rw [hW'ev, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : a - w j ≠ 0 := fun h0 => hWa (by rw [hWev]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hsplit : W.eval a = (a - w j) * ∏ l ∈ Finset.univ.erase j, (a - w l) := by
      rw [hWev, Finset.mul_prod_erase Finset.univ (fun l => a - w l) (Finset.mem_univ j)]
    have hprod_ne : ∏ l ∈ Finset.univ.erase j, (a - w l) ≠ 0 := fun h0 => hWa (by rw [hsplit, h0, mul_zero])
    rw [hsplit]; field_simp [hne, hprod_ne]
  have hlhs : p.derivative.derivative.eval a / p.derivative.eval a = W.derivative.eval a / W.eval a := by
    rw [hp', Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hn, hWa]
  have hrhs : p.derivative.derivative.eval a / p.derivative.eval a = 2 * (Q.derivative.eval a / Q.eval a) := by
    rw [hp''_Q, hp'_Q]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, sub_self, zero_mul, add_zero]
    ring
  rw [← hW_log, ← hQ_log, ← hlhs, hrhs]

/-! ## Endpoint Cases (`a = 0` and Rubinstein `a = 1`) -/

/-- Endpoint `a = 0`: for every `n ≥ 2` and every `p ∈ S_n(0)` (`HasUnitDiskRoots p n 0`),
`SatisfiesSendovGap p 0 1` holds directly by Gauss–Lucas (Schmeisser 1969, p. 124). -/
theorem satisfiesSendovGap_zero {p : Polynomial ℂ} {n : ℕ}
    (hp : HasUnitDiskRoots p n 0) :
    SatisfiesSendovGap p 0 1 := by
  have hn : 2 ≤ n := hp.2.2.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨_, w, _, hp'_fac, _, hw_norm, _, _⟩ := exists_roots_and_crit_tuples hm hp
  refine ⟨w ⟨0, by omega⟩, ?_, ?_⟩
  · rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp))
  · simpa using hw_norm ⟨0, by omega⟩

/-- Key Möbius real-part bound: for `‖z‖ ≤ 1` and `z ≠ 1`, `1 / 2 ≤ Re ((1 - z)⁻¹)`. -/
theorem half_le_re_inv_one_sub {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    (1 / 2 : ℝ) ≤ ((1 - z)⁻¹).re := by
  have hsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnsq_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hsub
  have hzsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h1
    nlinarith [norm_nonneg z]
  rw [Complex.inv_re, Complex.sub_re, Complex.one_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
  rw [le_div_iff₀ (by simpa [Complex.normSq_apply] using hnsq_pos)]
  nlinarith

/-- Endpoint `a = 1` (Rubinstein 1968): every `p` with `HasUnitDiskRoots p n 1` has a
critical point `ζ` with `‖ζ - 1‖ ≤ 1`. -/
theorem satisfiesSendovGap_one {p : Polynomial ℂ} {n : ℕ}
    (hp : HasUnitDiskRoots p n 1) :
    SatisfiesSendovGap p 1 1 := by
  by_cases h1 : p.derivative.IsRoot (1 : ℂ)
  · exact ⟨1, h1, by simp⟩
  have hn : 2 ≤ n := hp.2.2.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, hp'_eval, _⟩ := exists_roots_and_crit_tuples hm hp
  have hp'1 : p.derivative.eval (1 : ℂ) ≠ 0 := by simpa [Polynomial.IsRoot] using h1
  have hlog := sum_inv_sub_crit_eq_two_mul_sum_inv_sub_root
    (Nat.cast_ne_zero.mpr (by omega : m + 1 ≠ 0)) (by simpa using hp_fac) hp'_fac hp'1
  have hz_ne1 : ∀ k, z k ≠ 1 := by
    intro k hk; apply hp'1
    rw [show ((1 : ℝ) : ℂ) = 1 from by simp] at hp'_eval
    rw [hp'_eval]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  have hw_ne1 : ∀ j, w j ≠ 1 := by
    intro j hj; apply hp'1
    rw [hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]))
  have hre_sum : (m : ℝ) ≤ ∑ j : Fin m, (((1 : ℂ) - w j)⁻¹).re := by
    have hre := congrArg Complex.re hlog
    simp only [Complex.re_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hre
    rw [hre]
    have hge := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      half_le_re_inv_one_sub (hz_norm k) (hz_ne1 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hge
    linarith
  have hex : ∃ j : Fin m, (1 : ℝ) ≤ (((1 : ℂ) - w j)⁻¹).re := by
    by_contra hall; push Not at hall
    have hlt : ∑ j : Fin m, (((1 : ℂ) - w j)⁻¹).re < ∑ _j : Fin m, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j _ => hall j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨w j₀, ?_, ?_⟩
  · rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp))
  · have hne : (1 : ℂ) - w j₀ ≠ 0 := sub_ne_zero.mpr (hw_ne1 j₀).symm
    have hnorm_pos : 0 < ‖(1 : ℂ) - w j₀‖ := norm_pos_iff.mpr hne
    have hle_inv : (1 : ℝ) ≤ ‖((1 : ℂ) - w j₀)⁻¹‖ := hj₀.trans (Complex.re_le_norm _)
    rw [norm_inv, one_le_inv₀ hnorm_pos] at hle_inv
    simpa [norm_sub_rev] using hle_inv

/-! ## Universal Unit-Disk Defect Inequality & Cohn's First Step `SC2` -/

/-- Exact real unit-disk defect inequality: for `r : ι → ℝ` with `0 ≤ r i ≤ 1`,
`∑ i ∈ s, (∏ j ∈ s.erase i, r j) * (1 - r i ^ 2) ≤ 1 - ∏ i ∈ s, r i ^ 2`. -/
theorem real_unit_disk_defect {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∀ i ∈ s, r i ≤ 1) :
    ∑ i ∈ s, (∏ j ∈ s.erase i, r j) * (1 - r i ^ 2) ≤ 1 - ∏ i ∈ s, r i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ r a := hr0 a (Finset.mem_insert_self a s)
    have ha1 : r a ≤ 1 := hr1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ r i := fun i hi => hr0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, r i ≤ 1 := fun i hi => hr1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    set P : ℝ := ∏ i ∈ s, r i
    have hP0 : 0 ≤ P := Finset.prod_nonneg hs0
    have hP1 : P ≤ 1 := Finset.prod_le_one₀ hs0 hs1
    have hPsq : ∏ i ∈ s, r i ^ 2 = P ^ 2 := by simp [P, Finset.prod_pow]
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.prod_insert ha, hPsq]
    have hrest : ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, r j) * (1 - r i ^ 2) =
        r a * ∑ i ∈ s, (∏ j ∈ s.erase i, r j) * (1 - r i ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha]), mul_assoc]
    rw [hrest]
    have hstep1 : r a * ∑ i ∈ s, (∏ j ∈ s.erase i, r j) * (1 - r i ^ 2) ≤ r a * (1 - P ^ 2) := by
      rw [← hPsq]; exact mul_le_mul_of_nonneg_left hih ha0
    have hgap : 0 ≤ (1 - r a) * (1 - P) * (1 - r a * P) := by
      have h1 : 0 ≤ 1 - r a := by linarith
      have h2 : 0 ≤ 1 - P := by linarith
      have h3 : 0 ≤ 1 - r a * P := by nlinarith
      positivity
    nlinarith

/-- Universal Cohn first Schur–Cohn step `SC2` (`AS10` Lemma 2.1(1)):
for any `m`-tuple `z : Fin m → ℂ` in the closed unit disk `‖z j‖ ≤ 1`,
`‖e_{m-1}(z) - conj(e₁(z)) * e_m(z)‖ ≤ 1 - ‖e_m(z)‖^2`. -/
theorem cohn_SC2_general {m : ℕ} (z : Fin m → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖(∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, z k) -
      conj (∑ j : Fin m, z j) * (∏ j : Fin m, z j)‖ ≤
    1 - ‖∏ j : Fin m, z j‖ ^ 2 := by
  have hid : (∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, z k) -
      conj (∑ j : Fin m, z j) * (∏ j : Fin m, z j) =
      ∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, z k) * ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : ∏ k : Fin m, z k = z j * ∏ k ∈ Finset.univ.erase j, z k :=
      (Finset.mul_prod_erase Finset.univ z (Finset.mem_univ j)).symm
    rw [hsplit]
    have hzz : conj (z j) * z j = ((‖z j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    push_cast
    calc (∏ k ∈ Finset.univ.erase j, z k) -
            conj (z j) * (z j * ∏ k ∈ Finset.univ.erase j, z k)
        = (∏ k ∈ Finset.univ.erase j, z k) * (1 - conj (z j) * z j) := by ring
      _ = (∏ k ∈ Finset.univ.erase j, z k) * (1 - ((‖z j‖ : ℂ) ^ 2)) := by
          rw [hzz]; push_cast; rfl
  rw [hid]
  calc ‖∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, z k) * ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ)‖
      ≤ ∑ j : Fin m, ‖(∏ k ∈ Finset.univ.erase j, z k) * ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, ‖z k‖) * (1 - ‖z j‖ ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg]
        nlinarith [norm_nonneg (z j), hz j]
    _ ≤ 1 - ∏ j : Fin m, ‖z j‖ ^ 2 :=
        real_unit_disk_defect Finset.univ (fun j => ‖z j‖)
          (fun j _ => norm_nonneg _) (fun j _ => hz j)
    _ = 1 - ‖∏ j : Fin m, z j‖ ^ 2 := by rw [norm_prod, Finset.prod_pow]

/-! ## Lemma 1.1: `R`-Scaled Polar Channel -/

theorem polarQuad_ge_sq {a R xt t : ℝ} (hR : 0 < R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht : 0 ≤ t) (hx : -1 ≤ xt) :
    (a - ((1 - a ^ 2) / R) * t) ^ 2 ≤ polarQuad a R xt t := by
  unfold polarQuad
  have hs1 : 0 ≤ (1 - a ^ 2) / R := div_nonneg (by nlinarith) hR.le
  have hprod : 0 ≤ 2 * a * ((1 - a ^ 2) / R) * t := by positivity
  nlinarith

theorem polarQuad_nonneg {a R xt t : ℝ} (hR : 0 < R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht : 0 ≤ t) (hx : -1 ≤ xt) :
    0 ≤ polarQuad a R xt t :=
  (sq_nonneg _).trans (polarQuad_ge_sq hR ha0 ha1 ht hx)

theorem polarQuad_mono_x {a R x₁ x₂ t : ℝ} (hR : 0 < R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht : 0 ≤ t) (hx : x₁ ≤ x₂) :
    polarQuad a R x₁ t ≤ polarQuad a R x₂ t := by
  unfold polarQuad
  have hs1 : 0 ≤ (1 - a ^ 2) / R := div_nonneg (by nlinarith) hR.le
  have hprod : 0 ≤ 2 * a * ((1 - a ^ 2) / R) * t := by positivity
  nlinarith

theorem originQuad_ge_sq {a R xt t : ℝ} (hR : 0 < R) (ha0 : 0 ≤ a)
    (ht : 0 ≤ t) (hx : xt ≤ 1) :
    (1 - (a / R) * t) ^ 2 ≤ originQuad a R xt t := by
  unfold originQuad
  have hat : 0 ≤ a / R := div_nonneg ha0 hR.le
  have hprod : 0 ≤ 2 * (a / R) * t := by positivity
  nlinarith

/-- FTC for evaluating a complex polynomial along a real-parametrized complex line. -/
theorem integral_eval_derivative_line (p : Polynomial ℂ) (c₀ c₁ : ℂ) :
    ∫ t in (0 : ℝ)..1, p.derivative.eval (c₀ + c₁ * (t : ℂ)) * c₁ =
      p.eval (c₀ + c₁) - p.eval c₀ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => p.eval (c₀ + c₁ * (s : ℂ)))
        (p.derivative.eval (c₀ + c₁ * (t : ℂ)) * c₁) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ => c₀ + c₁ * (s : ℂ)) c₁ t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.const_mul c₁).const_add c₀
    exact (p.hasDerivAt (c₀ + c₁ * (t : ℂ))).comp t hline
  have hcont : Continuous (fun t : ℝ => p.derivative.eval (c₀ + c₁ * (t : ℂ)) * c₁) := by
    fun_prop
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)

/-- Exact Polar Channel identity (`Lemma 1.1` integral identity before taking norms). -/
theorem polar_channel_complex_identity {p : Polynomial ℂ} {m : ℕ} {a R : ℝ}
    {z w : Fin m → ℂ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)))
    (hp' : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
    (hw_ne : ∀ j, (a : ℂ) - w j ≠ 0) :
    let qt : Fin m → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
    let s₁ : ℝ := (1 - a ^ 2) / R
    ∏ k : Fin m, ((1 - (a : ℂ) * z k) / ((a : ℂ) - z k)) =
      ∫ t in (0 : ℝ)..1, ∏ j : Fin m, ((a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j) := by
  intro qt s₁
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have h1a2C : ((1 - a ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by nlinarith)
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hftc := integral_eval_derivative_line p (a : ℂ) (((1 - a ^ 2) / a : ℝ) : ℂ)
  have hpa : p.eval (a : ℂ) = 0 := by
    rw [hp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul]
  have hp1a : p.eval ((a : ℂ) + (((1 - a ^ 2) / a : ℝ) : ℂ)) =
      (((1 - a ^ 2 : ℝ) : ℂ) / (a : ℂ) ^ (m + 1)) * ∏ k : Fin m, (1 - (a : ℂ) * z k) := by
    have hpt : (a : ℂ) + (((1 - a ^ 2) / a : ℝ) : ℂ) = (a : ℂ)⁻¹ := by
      push_cast; field_simp [haC]; ring
    rw [hpt, hp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hfac : ∏ k : Fin m, ((a : ℂ)⁻¹ - z k) =
        ((a : ℂ) ^ m)⁻¹ * ∏ k : Fin m, (1 - (a : ℂ) * z k) := by
      have hcard : (∏ _k : Fin m, (a : ℂ)) = (a : ℂ) ^ m := by simp
      rw [← hcard, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      field_simp [haC]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hfac]
    have h1 : (a : ℂ)⁻¹ - (a : ℂ) = ((1 - a ^ 2 : ℝ) : ℂ) / (a : ℂ) := by
      push_cast; field_simp [haC]
    rw [h1, pow_succ]
    field_simp [haC]
    ring
  have hp'_a : ∏ k : Fin m, ((a : ℂ) - z k) =
      (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, ((a : ℂ) - w j) := by
    have h1 : p.derivative.eval (a : ℂ) = ∏ k : Fin m, ((a : ℂ) - z k) := by
      have hd : p.derivative = (∏ k : Fin m, (X - C (z k))) +
          (X - C (a : ℂ)) * (∏ k : Fin m, (X - C (z k))).derivative := by
        rw [hp, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
      rw [hd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
      simp
    rw [← h1, hp', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]; simp
  have hprod_w_ne : ∏ j : Fin m, ((a : ℂ) - w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hw_ne j
  have hscale : ∀ t : ℝ,
      (((a : ℂ) ^ (m + 1) / ((1 - a ^ 2 : ℝ) : ℂ)) /
        ((((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, ((a : ℂ) - w j))) *
        (p.derivative.eval ((a : ℂ) + (((1 - a ^ 2) / a : ℝ) : ℂ) * (t : ℂ)) *
          (((1 - a ^ 2) / a : ℝ) : ℂ)) =
      ∏ j : Fin m, ((a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j) := by
    intro t
    rw [hp', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hmul : (((a : ℂ) ^ (m + 1) / ((1 - a ^ 2 : ℝ) : ℂ)) /
        ((((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, ((a : ℂ) - w j))) *
        ((((m + 1 : ℕ) : ℂ)) * (∏ j : Fin m,
            ((a : ℂ) + (((1 - a ^ 2) / a : ℝ) : ℂ) * (t : ℂ) - w j)) *
          (((1 - a ^ 2) / a : ℝ) : ℂ)) =
        ((a : ℂ) ^ m) * ((∏ j : Fin m,
            ((a : ℂ) + (((1 - a ^ 2) / a : ℝ) : ℂ) * (t : ℂ) - w j)) /
          ∏ j : Fin m, ((a : ℂ) - w j)) := by
      have hnC : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1a2C' : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
        have : ((1 - a ^ 2 : ℝ) : ℂ) ≠ 0 := h1a2C
        simpa using this
      push_cast; rw [pow_succ]; field_simp [haC, h1a2C', hnC, hprod_w_ne]
    rw [hmul]
    have ha_pow : (a : ℂ) ^ m = ∏ _j : Fin m, (a : ℂ) := by simp
    rw [ha_pow, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hwj := hw_ne j
    simp only [qt, s₁]; push_cast; field_simp [haC, hRC, hwj]; ring
  set K : ℂ := ((a : ℂ) ^ (m + 1) / ((1 - a ^ 2 : ℝ) : ℂ)) /
    ((((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, ((a : ℂ) - w j))
  have h1 : K * (p.eval ((a : ℂ) + (((1 - a ^ 2) / a : ℝ) : ℂ)) - p.eval (a : ℂ)) =
      ∏ k : Fin m, ((1 - (a : ℂ) * z k) / ((a : ℂ) - z k)) := by
    rw [hp1a, hpa, sub_zero, Finset.prod_div_distrib, hp'_a]
    simp only [K]; field_simp [haC, h1a2C, hprod_w_ne]
  rw [← h1, ← hftc, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => hscale t

/-- Lemma 1.1 (`R`-Scaled Polar Channel):
under `‖w j - a‖ ≥ R`, `1 ≤ ∫_0^1 P_R(t, xt)^(m/2) dt`. -/
theorem polar_channel_P_R {p : Polynomial ℂ} {m : ℕ} {a R : ℝ}
    {z w : Fin m → ℂ} (hm : 1 ≤ m) (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)))
    (hp' : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1) (hd : ∀ j, R ≤ ‖w j - (a : ℂ)‖) :
    let qt : Fin m → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
    let xt : ℝ := (1 / (m : ℝ)) * ∑ j : Fin m, (qt j).re
    1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2) := by
  intro qt xt
  set s₁ : ℝ := (1 - a ^ 2) / R
  have hs1_pos : 0 < s₁ := div_pos (by nlinarith) hR
  have hw_ne : ∀ j, (a : ℂ) - w j ≠ 0 := by
    intro j h0
    have h1 : ‖w j - (a : ℂ)‖ = 0 := by rw [norm_sub_rev, h0, norm_zero]
    linarith [hd j]
  have hq_norm : ∀ j, ‖qt j‖ ≤ 1 := by
    intro j
    simp only [qt, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [div_le_one (by rw [norm_sub_rev]; linarith [hd j]), norm_sub_rev]
    exact hd j
  have hcid := polar_channel_complex_identity ha0 ha1 hR hp hp' hw_ne
  have hlhs_ge1 : (1 : ℝ) ≤ ‖∏ k : Fin m, ((1 - (a : ℂ) * z k) / ((a : ℂ) - z k))‖ := by
    rw [norm_prod]
    have h1prod : (1 : ℝ) = ∏ _k : Fin m, (1 : ℝ) := by simp
    rw [h1prod]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun k _ => ?_
    have hzk_ne : (a : ℂ) - z k ≠ 0 := by
      intro h0
      have h1 : ∏ l : Fin m, ((a : ℂ) - z l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0
      have h2 : p.derivative.eval (a : ℂ) = ∏ l : Fin m, ((a : ℂ) - z l) := by
        have hder : p.derivative = (∏ l : Fin m, (X - C (z l))) +
            (X - C (a : ℂ)) * (∏ l : Fin m, (X - C (z l))).derivative := by
          rw [hp, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
        rw [hder, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
        simp
      have h3 : p.derivative.eval (a : ℂ) = (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, ((a : ℂ) - w j) := by
        rw [hp', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]; simp
      have h4 : (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, ((a : ℂ) - w j) = 0 := by rw [← h3, h2, h1]
      rcases mul_eq_zero.mp h4 with hn0 | hpw0
      · exact (Nat.cast_ne_zero.mpr (by omega : m + 1 ≠ 0)) hn0
      · exact (Finset.prod_ne_zero_iff.mpr fun j _ => hw_ne j) hpw0
    rw [norm_div, one_le_div (norm_pos_iff.mpr hzk_ne)]
    have hsq : ‖(a : ℂ) - z k‖ ^ 2 ≤ ‖1 - (a : ℂ) * z k‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      have hzsq : (z k).re ^ 2 + (z k).im ^ 2 ≤ 1 := by
        have h1 := Complex.normSq_eq_norm_sq (z k)
        rw [Complex.normSq_apply] at h1
        nlinarith [hz k, norm_nonneg (z k)]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      have hdiff : 0 ≤ (1 - a ^ 2) * (1 - ((z k).re ^ 2 + (z k).im ^ 2)) :=
        mul_nonneg (by nlinarith) (by linarith)
      nlinarith
    nlinarith [norm_nonneg ((a : ℂ) - z k), norm_nonneg (1 - (a : ℂ) * z k)]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∏ j : Fin m, ((a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j)‖ ≤
        (polarQuad a R xt t) ^ ((m : ℝ) / 2) := by
    intro t ht
    rw [norm_prod]
    have hterm_sq : ∀ j : Fin m,
        ‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖ ^ 2 ≤
          a ^ 2 + 2 * a * s₁ * (qt j).re * t + s₁ ^ 2 * t ^ 2 := by
      intro j
      rw [← Complex.normSq_eq_norm_sq]
      have hqsq : (qt j).re ^ 2 + (qt j).im ^ 2 ≤ 1 := by
        have h1 := Complex.normSq_eq_norm_sq (qt j)
        rw [Complex.normSq_apply] at h1
        nlinarith [hq_norm j, norm_nonneg (qt j)]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [ht.1, sq_nonneg (s₁ * t)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_sq : (∑ j : Fin m, ‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖ ^ 2) / (m : ℝ) ≤
        polarQuad a R xt t := by
      rw [div_le_iff₀ hm_pos]
      have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm_sq j
      have hsum_rhs : ∑ j : Fin m, (a ^ 2 + 2 * a * s₁ * (qt j).re * t + s₁ ^ 2 * t ^ 2) =
          polarQuad a R xt t * (m : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, polarQuad, xt, s₁]
        have hfactor : ∑ j : Fin m, 2 * a * ((1 - a ^ 2) / R) * (qt j).re * t =
            2 * a * ((1 - a ^ 2) / R) * t * ∑ j : Fin m, (qt j).re := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfactor]; field_simp [hm_pos.ne']
      linarith
    have hamgm : ∏ j : Fin m, (‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖ ^ 2) ^ ((m : ℝ)⁻¹) ≤
        ∑ j : Fin m, ((m : ℝ)⁻¹) * (‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖ ^ 2) := by
      refine Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (m : ℝ)⁻¹)
        (fun j => ‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖ ^ 2) (fun _ _ => by positivity) ?_
        (fun _ _ => sq_nonneg _)
      simp [hm_pos.ne']
    have hprod_rpow : (∏ j : Fin m, ‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖) ^ (2 / (m : ℝ)) =
        ∏ j : Fin m, (‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖ ^ 2) ^ ((m : ℝ)⁻¹) := by
      rw [← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
    have hsum_eq : ∑ j : Fin m, ((m : ℝ)⁻¹) * (‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖ ^ 2) =
        (∑ j : Fin m, ‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖ ^ 2) / (m : ℝ) := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
    have hstep : (∏ j : Fin m, ‖(a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j‖) ^ (2 / (m : ℝ)) ≤
        polarQuad a R xt t := by
      rw [hprod_rpow]; exact hamgm.trans (hsum_eq ▸ hsum_sq)
    have hrpow_le := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) _)
      hstep (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
    rw [← Real.rpow_mul (Finset.prod_nonneg fun _ _ => norm_nonneg _)] at hrpow_le
    have hexp : (2 / (m : ℝ)) * ((m : ℝ) / 2) = 1 := by field_simp [hm_pos.ne']
    rw [hexp, Real.rpow_one] at hrpow_le
    exact hrpow_le
  have hcont_lhs : Continuous (fun t : ℝ => ‖∏ j : Fin m, ((a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j)‖) := by
    fun_prop
  have hcont_rhs : Continuous (fun t : ℝ => (polarQuad a R xt t) ^ ((m : ℝ) / 2)) := by
    have hcp : Continuous (fun t : ℝ => polarQuad a R xt t) := by unfold polarQuad; fun_prop
    exact hcp.rpow_const fun _ => Or.inr (by positivity)
  calc (1 : ℝ) ≤ ‖∏ k : Fin m, ((1 - (a : ℂ) * z k) / ((a : ℂ) - z k))‖ := hlhs_ge1
    _ = ‖∫ t in (0 : ℝ)..1, ∏ j : Fin m, ((a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j)‖ := by rw [hcid]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖∏ j : Fin m, ((a : ℂ) + ((s₁ * t : ℝ) : ℂ) * qt j)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2) :=
        intervalIntegral.integral_mono_on zero_le_one
          (hcont_lhs.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) hpt

/-- Scalar Polar Channel bound (`xt ≤ 1` specialization of Lemma 1.1):
`((m + 1 : ℕ) : ℝ) * R^m * (1 - a^2) ≤ (a * R + (1 - a^2))^(m+1) - (a * R)^(m+1)`. -/
theorem polar_channel_scalar_bound {p : Polynomial ℂ} {m : ℕ} {a R : ℝ}
    {z w : Fin m → ℂ} (hm : 1 ≤ m) (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)))
    (hp' : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1) (hd : ∀ j, R ≤ ‖w j - (a : ℂ)‖) :
    (((m + 1 : ℕ) : ℝ) * R ^ m * (1 - a ^ 2)) ≤
      (a * R + (1 - a ^ 2)) ^ (m + 1) - (a * R) ^ (m + 1) := by
  have hPR := polar_channel_P_R hm ha0 ha1 hR hp hp' hz hd
  set qt : Fin m → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
  set xt : ℝ := (1 / (m : ℝ)) * ∑ j : Fin m, (qt j).re
  set s₁ : ℝ := (1 - a ^ 2) / R
  have hs1_pos : 0 < s₁ := div_pos (by nlinarith) hR
  have hq_norm : ∀ j, ‖qt j‖ ≤ 1 := by
    intro j
    simp only [qt, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [div_le_one (by rw [norm_sub_rev]; linarith [hd j]), norm_sub_rev]
    exact hd j
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_le1 : xt ≤ 1 := by
    have hsum : ∑ j : Fin m, (qt j).re ≤ (m : ℝ) := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        (Complex.re_le_norm (qt j)).trans (hq_norm j)
    simp only [xt, one_div]; rw [inv_mul_le_iff₀ hm_pos]; linarith
  have hx_ge : -1 ≤ xt := by
    have hsum : -(m : ℝ) ≤ ∑ j : Fin m, (qt j).re := by
      have h1 : ∀ j : Fin m, (-1 : ℝ) ≤ (qt j).re := fun j => by
        have := Complex.abs_re_le_norm (qt j); rw [abs_le] at this; linarith [hq_norm j]
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
    simp only [xt, one_div]; rw [le_inv_mul_iff₀ hm_pos]; linarith
  have hmono : ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2) ≤
      ∫ t in (0 : ℝ)..1, (a + s₁ * t) ^ m := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · have hc : Continuous (fun t : ℝ => polarQuad a R xt t) := by unfold polarQuad; fun_prop
      exact (hc.rpow_const fun _ => Or.inr (by positivity)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun t : ℝ => (a + s₁ * t) ^ m).intervalIntegrable 0 1
    · intro t ht
      have hle : polarQuad a R xt t ≤ (a + s₁ * t) ^ 2 := by
        have h1 := polarQuad_mono_x hR ha0.le ha1.le ht.1 hx_le1
        have h2 : polarQuad a R 1 t = (a + s₁ * t) ^ 2 := by unfold polarQuad; ring
        linarith
      have hP0 := polarQuad_nonneg hR ha0.le ha1.le ht.1 hx_ge
      calc (polarQuad a R xt t) ^ ((m : ℝ) / 2)
          ≤ ((a + s₁ * t) ^ 2) ^ ((m : ℝ) / 2) := Real.rpow_le_rpow hP0 hle (by positivity)
        _ = (a + s₁ * t) ^ m := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by nlinarith [ht.1])]
            have : ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) := by push_cast; ring
            rw [this, Real.rpow_natCast]
  have hint_eval : ∫ t in (0 : ℝ)..1, (a + s₁ * t) ^ m =
      ((a + s₁) ^ (m + 1) - a ^ (m + 1)) / (((m + 1 : ℕ) : ℝ) * s₁) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (a + s₁ * u) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * s₁))
          ((a + s₁ * t) ^ m) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => a + s₁ * u) s₁ t := by
        simpa using ((hasDerivAt_id t).const_mul s₁).const_add a
      have h2 := (h1.pow (m + 1)).div_const (((m + 1 : ℕ) : ℝ) * s₁)
      convert h2 using 1
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.add_sub_cancel]
      field_simp [hm1, hs1_pos.ne']
    have hcont : Continuous (fun t : ℝ => (a + s₁ * t) ^ m) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    simp only [mul_one, mul_zero, add_zero] at hftc
    rw [hftc, sub_div]
  have h1le : (1 : ℝ) ≤ ((a + s₁) ^ (m + 1) - a ^ (m + 1)) / (((m + 1 : ℕ) : ℝ) * s₁) :=
    hPR.trans (hmono.trans_eq hint_eval)
  have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) * s₁ := by positivity
  rw [le_div_iff₀ hden_pos] at h1le
  have hmul := mul_le_mul_of_nonneg_right h1le (pow_pos hR (m + 1)).le
  have hrhs_eq : ((a + s₁) ^ (m + 1) - a ^ (m + 1)) * R ^ (m + 1) =
      (a * R + (1 - a ^ 2)) ^ (m + 1) - (a * R) ^ (m + 1) := by
    rw [sub_mul, ← mul_pow, ← mul_pow]
    have h1 : (a + s₁) * R = a * R + (1 - a ^ 2) := by simp only [s₁]; field_simp [hR.ne']
    rw [h1]
  have hlhs_eq : 1 * (((m + 1 : ℕ) : ℝ) * s₁) * R ^ (m + 1) =
      ((m + 1 : ℕ) : ℝ) * R ^ m * (1 - a ^ 2) := by
    simp only [s₁]; rw [pow_succ]; field_simp [hR.ne']; ring
  linarith

/-! ## Lemma 1.2: `R`-Scaled Origin Channel (All Degrees `n ≥ 3`) -/

/-- Maclaurin's inequality `(1/m) ∑_j ∏_{k ≠ j} b_k ≤ ((1/m) ∑_j b_j)^(m-1)` for all `m ≥ 2`
and `b : Fin m → ℝ` with `b j ≥ 0`, proved via Rolle's theorem (`Polynomial.card_roots_le_derivative`)
and AM-GM. -/
theorem maclaurin_m_sub_one_le {m : ℕ} (hm : 2 ≤ m) (b : Fin m → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, b k) / (m : ℝ) ≤
      ((∑ j : Fin m, b j) / (m : ℝ)) ^ (m - 1) := by
  set f : Polynomial ℝ := ∏ j : Fin m, (X - C (b j))
  have hf_mon : f.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hf_deg : f.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]; simp
  have hf_roots_card : f.roots.card = m := by
    have h1 : f.roots = (Finset.univ.val.map b) := by
      simp only [f]
      have : ∀ s : Finset (Fin m), (∏ j ∈ s, (X - C (b j))).roots = s.val.map b := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Polynomial.roots_mul]
          · rw [Polynomial.roots_X_sub_C, ih]; simp [ha]
          · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
              (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)).ne_zero
      exact this Finset.univ
    rw [h1]; simp
  have hf'_lc : f.derivative.leadingCoeff = (m : ℝ) := by
    rw [Polynomial.leadingCoeff_derivative, hf_mon.leadingCoeff, hf_deg, one_mul]
  have hf'_ne : f.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hf'_lc
    exact (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)) hf'_lc.symm
  have hf'_deg : f.derivative.natDegree = m - 1 := by
    rw [Polynomial.natDegree_derivative, hf_deg]
  have hf'_card : f.derivative.roots.card = m - 1 := by
    have hle : f.derivative.roots.card ≤ m - 1 := by
      rw [← hf'_deg]; exact Polynomial.card_roots' _
    have hge : m ≤ f.derivative.roots.card + 1 := by
      rw [← hf_roots_card]; exact Polynomial.card_roots_le_derivative f
    omega
  have hf'_splits : f.derivative.Splits :=
    (Polynomial.splits_iff_card_roots).mpr (by rw [hf'_card, hf'_deg])
  let l := f.derivative.roots.toList
  have hl_len : l.length = m - 1 := by simpa [l] using hf'_card
  let c : Fin (m - 1) → ℝ := fun i => l.get (i.cast hl_len.symm)
  have hf'_fac : f.derivative = C (m : ℝ) * ∏ i : Fin (m - 1), (X - C (c i)) := by
    conv_lhs => rw [hf'_splits.eq_prod_roots]
    rw [hf'_lc]
    congr 1
    have hcoe : (l : Multiset ℝ) = f.derivative.roots := Multiset.coe_toList _
    conv_lhs => rw [← hcoe]
    rw [Multiset.map_coe, Multiset.prod_coe, list_prod_map_eq_fin_prod]
    refine Finset.prod_bij (fun i _ => i.cast hl_len) (by simp) ?_ ?_ (by intro i _; rfl)
    · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro x _; exact ⟨x.cast hl_len.symm, Finset.mem_univ _, by ext; rfl⟩
  have hc_nonneg : ∀ i : Fin (m - 1), 0 ≤ c i := by
    intro i
    by_contra hlt; push Not at hlt
    have hroot : f.derivative.eval (c i) = 0 := by
      have hmem : c i ∈ f.derivative.roots := by
        have : c i ∈ l := List.get_mem _ _
        rwa [← Multiset.mem_toList]
      exact (Polynomial.mem_roots hf'_ne).mp hmem
    have hderiv_eval : f.derivative.eval (c i) =
        ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, (c i - b k) := by
      simp [f, derivative_prod_X_sub_C, Polynomial.eval_finsetSum, Polynomial.eval_prod]
    have hflip : (-1 : ℝ) ^ (m - 1) * f.derivative.eval (c i) =
        ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, (b k - c i) := by
      rw [hderiv_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcard_er : (Finset.univ.erase j : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; simp
      calc (-1 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.univ.erase j, (c i - b k)
          = (∏ _k ∈ Finset.univ.erase j, (-1 : ℝ)) * ∏ k ∈ Finset.univ.erase j, (c i - b k) := by
            rw [Finset.prod_const, hcard_er]
        _ = ∏ k ∈ Finset.univ.erase j, (b k - c i) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => by ring
    have hpos : 0 < ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, (b k - c i) :=
      Finset.sum_pos (fun j _ => Finset.prod_pos fun k _ => by linarith [hb k])
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [hroot, mul_zero] at hflip
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_c : ∏ i : Fin (m - 1), c i = (∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, b k) / (m : ℝ) := by
    have hev1 : f.derivative.eval 0 = (m : ℝ) * (-1 : ℝ) ^ (m - 1) * ∏ i : Fin (m - 1), c i := by
      rw [hf'_fac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg]; simp [mul_assoc]
    have hev2 : f.derivative.eval 0 = (-1 : ℝ) ^ (m - 1) * ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, b k := by
      simp only [f, derivative_prod_X_sub_C, Polynomial.eval_finsetSum, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_neg]
      have hcard_er : (Finset.univ.erase j : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; simp
      rw [hcard_er]
    have hsign_ne : (-1 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have heq : (m : ℝ) * ∏ i : Fin (m - 1), c i = ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, b k := by
      apply mul_left_cancel₀ hsign_ne
      linarith
    rw [eq_div_iff hm_pos.ne']; linarith
  have hsum_c : (∑ i : Fin (m - 1), c i) / ((m - 1 : ℕ) : ℝ) = (∑ j : Fin m, b j) / (m : ℝ) := by
    have h1 : f.derivative.coeff (m - 2) = ((m - 1 : ℕ) : ℝ) * f.coeff (m - 1) := by
      rw [Polynomial.coeff_derivative]
      have hm21 : m - 2 + 1 = m - 1 := by omega
      have hcast : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hm21
      rw [hm21, hcast]; ring
    have hf_coeff : f.coeff (m - 1) = - ∑ j : Fin m, b j := by
      simpa using coeff_prod_X_sub_C_pred Finset.univ b (by simp; omega)
    have hf'_coeff : f.derivative.coeff (m - 2) = -(m : ℝ) * ∑ i : Fin (m - 1), c i := by
      rw [hf'_fac, Polynomial.coeff_C_mul]
      have hsub : (Finset.univ : Finset (Fin (m - 1))).card - 1 = m - 2 := by simp; omega
      have h2 := coeff_prod_X_sub_C_pred (Finset.univ : Finset (Fin (m - 1))) c (by simp; omega)
      rw [hsub] at h2
      rw [h2]; ring
    have heq : -(m : ℝ) * ∑ i : Fin (m - 1), c i = ((m - 1 : ℕ) : ℝ) * (- ∑ j : Fin m, b j) := by
      rw [← hf'_coeff, h1, hf_coeff]
    field_simp [hm_pos.ne', hm1_pos.ne']
    linarith
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (m - 1)))
    (fun _ => (((m - 1 : ℕ) : ℝ))⁻¹) c (fun _ _ => by positivity)
    (by simp [hm1_pos.ne']) (fun i _ => hc_nonneg i)
  have hprod_eq : (∏ i : Fin (m - 1), c i) ^ ((((m - 1 : ℕ) : ℝ))⁻¹) =
      ∏ i : Fin (m - 1), (c i) ^ ((((m - 1 : ℕ) : ℝ))⁻¹) :=
    (Real.finsetProd_rpow _ c (fun i _ => hc_nonneg i) _).symm
  have hsum_eq : ∑ i : Fin (m - 1), (((m - 1 : ℕ) : ℝ))⁻¹ * c i =
      (∑ i : Fin (m - 1), c i) / ((m - 1 : ℕ) : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  have hbase : (∏ i : Fin (m - 1), c i) ^ ((((m - 1 : ℕ) : ℝ))⁻¹) ≤
      (∑ j : Fin m, b j) / (m : ℝ) := by
    rw [hprod_eq, ← hsum_c, ← hsum_eq]; exact hamgm
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hc_nonneg i) _)
    hbase (by positivity : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ))
  rw [← Real.rpow_mul (Finset.prod_nonneg fun i _ => hc_nonneg i),
    inv_mul_cancel₀ hm1_pos.ne', Real.rpow_one, Real.rpow_natCast] at hrpow
  rwa [← hprod_c]

/-- Exact tangent elimination of `yt` and `|Jt|` in Lemma 1.2(2). -/
theorem origin_channel_tangent_elim {A B xt yt P cJ : ℝ}
    (hxy : xt ^ 2 + yt ^ 2 ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A - B) (_hcJ0 : 0 ≤ cJ) (h2cJ : 2 * cJ ≤ A - B) :
    P * Real.sqrt ((A - B * xt) ^ 2 + (B * yt) ^ 2) + cJ * (1 - P ^ 2) ≤
      (A - B) + A * B * (1 - xt) / (A - B) := by
  set K : ℝ := (A - B) + A * B * (1 - xt) / (A - B)
  have hx1 : xt ≤ 1 := by nlinarith
  have hK_ge : A - B ≤ K := by
    have hnum : 0 ≤ A * B * (1 - xt) := mul_nonneg (mul_nonneg hA hB) (by linarith)
    have : 0 ≤ A * B * (1 - xt) / (A - B) := div_nonneg hnum hAB.le
    linarith
  have hK_pos : 0 < K := lt_of_lt_of_le hAB hK_ge
  have hW_le_K : Real.sqrt ((A - B * xt) ^ 2 + (B * yt) ^ 2) ≤ K := by
    rw [Real.sqrt_le_iff]
    refine ⟨hK_pos.le, ?_⟩
    have h1 : (A - B * xt) ^ 2 + (B * yt) ^ 2 ≤ (A - B) ^ 2 + 2 * A * B * (1 - xt) := by
      have hB2 : B ^ 2 * (xt ^ 2 + yt ^ 2) ≤ B ^ 2 := by nlinarith [sq_nonneg B]
      nlinarith
    have h2 : (A - B) ^ 2 + 2 * A * B * (1 - xt) ≤ K ^ 2 := by
      have hid : K ^ 2 - ((A - B) ^ 2 + 2 * A * B * (1 - xt)) =
          (A * B * (1 - xt) / (A - B)) ^ 2 := by
        simp only [K]; field_simp [hAB.ne']; ring
      nlinarith [sq_nonneg (A * B * (1 - xt) / (A - B))]
    linarith
  have hstep1 : P * Real.sqrt ((A - B * xt) ^ 2 + (B * yt) ^ 2) + cJ * (1 - P ^ 2) ≤
      P * K + cJ * (1 - P ^ 2) := by nlinarith
  have hstep2 : P * K + cJ * (1 - P ^ 2) ≤ K := by
    have hdiff : K - (P * K + cJ * (1 - P ^ 2)) = (1 - P) * (K - cJ * (1 + P)) := by ring
    have h1 : 0 ≤ 1 - P := by linarith
    have h2 : 0 ≤ K - cJ * (1 + P) := by nlinarith
    nlinarith
  linarith

/-- Derivative of `F(t) = ∏ j : Fin m, (1 - c * t * q j)` satisfies the exact identity
`F'(t) + c * (∑ j, q j) * F(t) = - c^2 * t * ∑ j, (q j)^2 * ∏_{k ≠ j} (1 - c * t * q k)`. -/
theorem origin_F_hasDerivAt {m : ℕ} (c : ℂ) (q : Fin m → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∏ j : Fin m, (1 - c * (s : ℂ) * q j))
      (-c * (∑ j : Fin m, q j) * (∏ j : Fin m, (1 - c * (t : ℂ) * q j)) -
        c ^ 2 * (t : ℂ) * ∑ j : Fin m, (q j) ^ 2 *
          ∏ k ∈ Finset.univ.erase j, (1 - c * (t : ℂ) * q k)) t := by
  have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin m)))
    (f := fun j (s : ℝ) => 1 - c * (s : ℂ) * q j)
    (f' := fun j => -(c * q j))
    (x := t) (fun j _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ) * q j) (c * 1 * q j) t :=
        (h1.const_mul c).mul_const (q j)
      simpa [mul_one] using h2.const_sub 1)
  have hfun : (∏ j : Fin m, fun s : ℝ => 1 - c * (s : ℂ) * q j) =
      (fun s : ℝ => ∏ j : Fin m, (1 - c * (s : ℂ) * q j)) := by
    ext s; simp [Finset.prod_apply]
  rw [hfun] at hprod
  convert hprod using 1
  have hsplit : ∀ j : Fin m,
      (∏ k : Fin m, (1 - c * (t : ℂ) * q k)) =
        (1 - c * (t : ℂ) * q j) * ∏ k ∈ Finset.univ.erase j, (1 - c * (t : ℂ) * q k) :=
    fun j => (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsplit j]; simp only [smul_eq_mul]; ring

/-- Lemma 1.2(1) (`R`-Scaled Origin Channel, exact inequality for all `m ≥ 2`, `n = m + 1 ≥ 3`):
under `0 < a < R ≤ 1` and `∀ j, R ≤ ‖w j - a‖`,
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
  intro qt mu xt Jt WR
  have hR : 0 < R := lt_trans ha0 haR
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_ne : ∀ j, (a : ℂ) - w j ≠ 0 := by
    intro j h0
    have : ‖w j - (a : ℂ)‖ = 0 := by rw [norm_sub_rev, h0, norm_zero]
    linarith [hd j]
  have hq_norm : ∀ j, ‖qt j‖ ≤ 1 := by
    intro j
    simp only [qt, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [div_le_one (by rw [norm_sub_rev]; linarith [hd j]), norm_sub_rev]
    exact hd j
  have hprod_w_ne : ∏ j : Fin m, ((a : ℂ) - w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hw_ne j
  have hq_ne : ∀ j, qt j ≠ 0 := fun j => div_ne_zero hRC (hw_ne j)
  set at_ : ℝ := a / R
  have hat_pos : 0 < at_ := div_pos ha0 hR
  let F : ℝ → ℂ := fun t => ∏ j : Fin m, (1 - (at_ : ℂ) * (t : ℂ) * qt j)
  let G : ℝ → ℂ := fun t => -((at_ : ℂ) ^ 2) * (t : ℂ) * ∑ j : Fin m, (qt j) ^ 2 *
    ∏ k ∈ Finset.univ.erase j, (1 - (at_ : ℂ) * (t : ℂ) * qt k)
  -- Step 1: FTC on F(t)
  have hF_ftc : F 1 - 1 =
      -(m : ℂ) * (at_ : ℂ) * mu * (∫ t in (0 : ℝ)..1, F t) + ∫ t in (0 : ℝ)..1, G t := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (-(m : ℂ) * (at_ : ℂ) * mu * F t + G t) t := by
      intro t _
      have hdF := origin_F_hasDerivAt (at_ : ℂ) qt t
      convert hdF using 1
      have hsum_q : ∑ j : Fin m, qt j = (m : ℂ) * mu := by
        simp only [mu, one_div]; push_cast; field_simp [hmC]
      simp only [F, G, hsum_q]; ring
    have hcontF : Continuous F := by unfold F; fun_prop
    have hcontMF : Continuous (fun t : ℝ => -(m : ℂ) * (at_ : ℂ) * mu * F t) :=
      continuous_const.mul hcontF
    have hcontG : Continuous G := by unfold G; fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcontMF.add hcontG).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (hcontMF.intervalIntegrable 0 1)
      (hcontG.intervalIntegrable 0 1), intervalIntegral.integral_const_mul] at hint
    have hF0 : F 0 = 1 := by simp [F]
    rw [hF0] at hint
    exact hint.symm
  -- Step 2: Evaluate n R^m ∫_0^1 F(t) dt = (-1)^m Jt and n R^m F(1) = (-1)^m (Jt + a (∏ qt) E₁z)
  have hF_int : (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * ∫ t in (0 : ℝ)..1, F t =
      (-1 : ℂ) ^ m * Jt := by
    have hftc := integral_eval_derivative_line p (a : ℂ) (-(a : ℂ))
    have hp0 : p.eval 0 = -(a : ℂ) * ((-1 : ℂ) ^ m * ∏ k : Fin m, z k) := by
      rw [hp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg]; simp
    have hpa : p.eval (a : ℂ) = 0 := by
      rw [hp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_mul]
    have hscale : ∀ t : ℝ,
        (-((R : ℂ) ^ m) / ((a : ℂ) * ∏ j : Fin m, ((a : ℂ) - w j))) *
          (p.derivative.eval ((a : ℂ) + -(a : ℂ) * (t : ℂ)) * -(a : ℂ)) =
        (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * F t := by
      intro t
      rw [hp', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, F]
      have hR_prod : (R : ℂ) ^ m * (∏ j : Fin m, ((a : ℂ) + -(a : ℂ) * (t : ℂ) - w j)) /
          ∏ j : Fin m, ((a : ℂ) - w j) =
          (R : ℂ) ^ m * ∏ j : Fin m, (1 - (at_ : ℂ) * (t : ℂ) * qt j) := by
        rw [mul_div_assoc, ← Finset.prod_div_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hwj := hw_ne j
        simp only [qt, at_]; push_cast; field_simp [hRC, hwj]; ring
      calc (-((R : ℂ) ^ m) / ((a : ℂ) * ∏ j : Fin m, ((a : ℂ) - w j))) *
              ((((m + 1 : ℕ) : ℂ)) * (∏ j : Fin m, ((a : ℂ) + -(a : ℂ) * (t : ℂ) - w j)) * -(a : ℂ))
          = (((m + 1 : ℕ) : ℂ)) * ((R : ℂ) ^ m * (∏ j : Fin m, ((a : ℂ) + -(a : ℂ) * (t : ℂ) - w j)) /
              ∏ j : Fin m, ((a : ℂ) - w j)) := by
            field_simp [haC, hprod_w_ne]
        _ = (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * ∏ j : Fin m, (1 - (at_ : ℂ) * (t : ℂ) * qt j) := by
            rw [hR_prod]; ring
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∫ t in (0 : ℝ)..1, (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * F t =
        (-((R : ℂ) ^ m) / ((a : ℂ) * ∏ j : Fin m, ((a : ℂ) - w j))) * (p.eval 0 - p.eval (a : ℂ)) := by
      rw [show (0 : ℂ) = (a : ℂ) + -(a : ℂ) by ring, ← hftc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => (hscale t).symm
    rw [hcongr, hp0, hpa, sub_zero]
    have hq_prod : ∏ j : Fin m, qt j = (R : ℂ) ^ m / ∏ j : Fin m, ((a : ℂ) - w j) := by
      simp [qt, Finset.prod_div_distrib]
    simp only [Jt, hq_prod]
    field_simp [haC, hprod_w_ne]
  set E₁z : ℂ := ∑ k : Fin m, ∏ l ∈ Finset.univ.erase k, z l
  have hF1 : (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * F 1 =
      (-1 : ℂ) ^ m * (Jt + (a : ℂ) * (∏ j : Fin m, qt j) * E₁z) := by
    have hp'0_w : p.derivative.eval 0 = (((m + 1 : ℕ) : ℂ)) * (-1 : ℂ) ^ m * ∏ j : Fin m, w j := by
      rw [hp', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg]; simp [mul_assoc]
    have hp'0_z : p.derivative.eval 0 = (-1 : ℂ) ^ m * ((∏ k : Fin m, z k) + (a : ℂ) * E₁z) := by
      have hd : p.derivative = (∏ k : Fin m, (X - C (z k))) +
          (X - C (a : ℂ)) * (∏ k : Fin m, (X - C (z k))).derivative := by
        rw [hp, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
      rw [hd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub, Polynomial.eval_prod,
        derivative_prod_X_sub_C, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub]
      rw [Finset.prod_neg]
      have hcard_er : ∀ k : Fin m, (Finset.univ.erase k : Finset (Fin m)).card = m - 1 := fun k => by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k)]; simp
      have hsum_neg : ∑ k : Fin m, ∏ l ∈ Finset.univ.erase k, (-z l) =
          (-1 : ℂ) ^ (m - 1) * E₁z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.prod_neg, hcard_er k]
      rw [hsum_neg]
      have hpow_m : (-1 : ℂ) ^ m = (-1 : ℂ) * (-1 : ℂ) ^ (m - 1) := by
        cases m with | zero => omega | succ k => simp [pow_succ, mul_comm]
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [hpow_m]; ring
    have hF1_eq : F 1 = (-1 : ℂ) ^ m * (∏ j : Fin m, w j) / ∏ j : Fin m, ((a : ℂ) - w j) := by
      have h1 : ∀ j : Fin m, (1 : ℂ) - (at_ : ℂ) * ((1 : ℝ) : ℂ) * qt j = -w j / ((a : ℂ) - w j) := by
        intro j; have hwj := hw_ne j; simp only [at_, qt]; push_cast; field_simp [hRC, hwj]; ring
      change (∏ j : Fin m, ((1 : ℂ) - (at_ : ℂ) * ((1 : ℝ) : ℂ) * qt j)) = _
      simp only [h1, Finset.prod_div_distrib, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hq_prod : ∏ j : Fin m, qt j = (R : ℂ) ^ m / ∏ j : Fin m, ((a : ℂ) - w j) := by
      simp [qt, Finset.prod_div_distrib]
    have hw_eq_z : (((m + 1 : ℕ) : ℂ)) * (-1 : ℂ) ^ m * ∏ j : Fin m, w j =
        (-1 : ℂ) ^ m * ((∏ k : Fin m, z k) + (a : ℂ) * E₁z) := hp'0_w.symm.trans hp'0_z
    rw [hF1_eq]
    calc (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m *
            ((-1 : ℂ) ^ m * (∏ j : Fin m, w j) / ∏ j : Fin m, ((a : ℂ) - w j))
        = (R : ℂ) ^ m / (∏ j : Fin m, ((a : ℂ) - w j)) *
            ((((m + 1 : ℕ) : ℂ)) * (-1 : ℂ) ^ m * ∏ j : Fin m, w j) := by ring
      _ = (∏ j : Fin m, qt j) * ((-1 : ℂ) ^ m * ((∏ k : Fin m, z k) + (a : ℂ) * E₁z)) := by
            rw [← hq_prod, hw_eq_z]
      _ = (-1 : ℂ) ^ m * (Jt + (a : ℂ) * (∏ j : Fin m, qt j) * E₁z) := by simp only [Jt]; ring
  -- Step 3: Centroid identity
  have hcentroid : (∑ k : Fin m, conj (z k)) +
      (((m + 1 : ℕ) : ℂ) * (R : ℂ) / (m : ℂ)) * ∑ j : Fin m, (conj (qt j))⁻¹ =
      (m : ℂ) * (a : ℂ) := by
    have hc1 : p.derivative.coeff (m - 1) = (m : ℂ) * p.coeff m := by
      rw [Polynomial.coeff_derivative]
      have hm11 : m - 1 + 1 = m := by omega
      have hcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by exact_mod_cast hm11
      rw [hm11, hcast]; ring
    have hp_m : p.coeff m = -((a : ℂ) + ∑ k : Fin m, z k) := by
      set Qp : Polynomial ℂ := ∏ k : Fin m, (X - C (z k))
      have hQ_mon : Qp.Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
      have hQ_deg : Qp.natDegree = m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]; simp
      have hQm : Qp.coeff m = 1 := by rw [← hQ_deg]; exact hQ_mon.leadingCoeff
      have hx : (X * Qp).coeff m = Qp.coeff (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        exact Polynomial.coeff_X_mul _ _
      have hQm1 : Qp.coeff (m - 1) = -∑ k : Fin m, z k := by
        simpa [Qp] using coeff_prod_X_sub_C_pred Finset.univ z (by simp; omega)
      rw [hp, show (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)) = X * Qp - C (a : ℂ) * Qp by
        simp [Qp, sub_mul], Polynomial.coeff_sub, Polynomial.coeff_C_mul, hx, hQm, hQm1]
      ring
    have hp'_m1 : p.derivative.coeff (m - 1) = -(((m + 1 : ℕ) : ℂ)) * ∑ j : Fin m, w j := by
      rw [hp', Polynomial.coeff_C_mul]
      have hW : (∏ j : Fin m, (X - C (w j))).coeff (m - 1) = -∑ j : Fin m, w j := by
        simpa using coeff_prod_X_sub_C_pred Finset.univ w (by simp; omega)
      rw [hW]; ring
    have hsum_w : ∑ j : Fin m, w j = (m : ℂ) * (a : ℂ) - (R : ℂ) * ∑ j : Fin m, (qt j)⁻¹ := by
      have hwj : ∀ j : Fin m, w j = (a : ℂ) - (R : ℂ) * (qt j)⁻¹ := by
        intro j; simp only [qt]; field_simp [hRC, hw_ne j]; ring
      simp only [hwj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum]
    have hraw : (m : ℂ) * ((a : ℂ) + ∑ k : Fin m, z k) =
        (((m + 1 : ℕ) : ℂ)) * ((m : ℂ) * (a : ℂ) - (R : ℂ) * ∑ j : Fin m, (qt j)⁻¹) := by
      have heq : (m : ℂ) * -((a : ℂ) + ∑ k : Fin m, z k) =
          -(((m + 1 : ℕ) : ℂ)) * ∑ j : Fin m, w j := by rw [← hp_m, ← hc1, hp'_m1]
      rw [hsum_w] at heq; linear_combination -heq
    have hsol : (∑ k : Fin m, z k) + (((m + 1 : ℕ) : ℂ) * (R : ℂ) / (m : ℂ)) * ∑ j : Fin m, (qt j)⁻¹ =
        (m : ℂ) * (a : ℂ) := by
      have hcast : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
      have hraw' : (m : ℂ) * (∑ k : Fin m, z k) + ((m + 1 : ℕ) : ℂ) * (R : ℂ) * ∑ j : Fin m, (qt j)⁻¹ =
          (m : ℂ) * ((m : ℂ) * (a : ℂ)) := by
        rw [hcast] at hraw ⊢; linear_combination hraw
      rw [div_mul_eq_mul_div, ← eq_sub_iff_add_eq', div_eq_iff hmC]
      linear_combination hraw'
    have hconj := congrArg (starRingEnd ℂ) hsol
    simpa [map_add, map_mul, map_div₀, map_sum, map_inv₀, Complex.conj_ofReal] using hconj
  -- Step 4: Residual bound
  have hres_bound : ‖(∏ j : Fin m, qt j) * E₁z - Jt * ((m : ℂ) * (a : ℂ) - (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu)‖ ≤
      (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2) := by
    have hq_term : (∏ j : Fin m, qt j) * ∑ j : Fin m, ((conj (qt j))⁻¹ - qt j) =
        ∑ j : Fin m, (∏ l ∈ Finset.univ.erase j, qt l) *
          (qt j * ((conj (qt j))⁻¹ - qt j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsp := (Finset.mul_prod_erase Finset.univ qt (Finset.mem_univ j)).symm
      rw [hsp]; ring
    have hdecomp : (∏ j : Fin m, qt j) * E₁z - Jt * ((m : ℂ) * (a : ℂ) - (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu) =
        (∏ j : Fin m, qt j) * (E₁z - conj (∑ k : Fin m, z k) * ∏ k : Fin m, z k) -
        ((((m + 1 : ℕ) : ℂ) * (R : ℂ) / (m : ℂ)) * (∏ k : Fin m, z k)) *
          ((∏ j : Fin m, qt j) * ∑ j : Fin m, ((conj (qt j))⁻¹ - qt j)) := by
      have hmu_eq : (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu =
          (((m + 1 : ℕ) : ℂ) * (R : ℂ) / (m : ℂ)) * ∑ j : Fin m, qt j := by
        simp only [mu, one_div]; push_cast; field_simp [hmC]
      rw [← hcentroid, hmu_eq, Finset.sum_sub_distrib, map_sum]
      simp only [Jt]; ring
    rw [hdecomp]
    set Pz : ℝ := ‖∏ k : Fin m, z k‖
    set Pq : ℝ := ‖∏ j : Fin m, qt j‖
    have hPz0 : 0 ≤ Pz := norm_nonneg _
    have hPq0 : 0 ≤ Pq := norm_nonneg _
    have hPz1 : Pz ≤ 1 := by
      simp only [Pz, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hz k)
    have hPq1 : Pq ≤ 1 := by
      simp only [Pq, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hq_norm j)
    have hJnorm : ‖Jt‖ = Pq * Pz := by simp [Jt, Pq, Pz]
    have h1_bound : ‖(∏ j : Fin m, qt j) * (E₁z - conj (∑ k : Fin m, z k) * ∏ k : Fin m, z k)‖ ≤
        Pq * (1 - Pz ^ 2) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (cohn_SC2_general z hz) hPq0
    have h2_inner : ‖(∏ j : Fin m, qt j) * ∑ j : Fin m, ((conj (qt j))⁻¹ - qt j)‖ ≤ 1 - Pq ^ 2 := by
      rw [hq_term]
      calc ‖∑ j : Fin m, (∏ l ∈ Finset.univ.erase j, qt l) * (qt j * ((conj (qt j))⁻¹ - qt j))‖
          ≤ ∑ j : Fin m, ‖(∏ l ∈ Finset.univ.erase j, qt l) * (qt j * ((conj (qt j))⁻¹ - qt j))‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin m, (∏ l ∈ Finset.univ.erase j, ‖qt l‖) * (1 - ‖qt j‖ ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_prod]
            congr 1
            have hnorm_item : ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1 → ‖u * ((conj u)⁻¹ - u)‖ = 1 - ‖u‖ ^ 2 := by
              intro u hu hu1
              have hcu : conj u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu
              have hzz : conj u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.conj_mul', Complex.ofReal_pow]
              have hid : u * ((conj u)⁻¹ - u) = (u / conj u) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.ofReal_sub, Complex.ofReal_one, ← hzz]
                field_simp [hcu]
              rw [hid, norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hu),
                one_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg u])]
            exact hnorm_item (qt j) (hq_ne j) (hq_norm j)
        _ ≤ 1 - ∏ j : Fin m, ‖qt j‖ ^ 2 :=
            real_unit_disk_defect Finset.univ (fun j => ‖qt j‖)
              (fun j _ => norm_nonneg _) (fun j _ => hq_norm j)
        _ = 1 - Pq ^ 2 := by simp [Pq, norm_prod, Finset.prod_pow]
    have h2_bound : ‖((((m + 1 : ℕ) : ℂ) * (R : ℂ) / (m : ℂ)) * (∏ k : Fin m, z k)) *
        ((∏ j : Fin m, qt j) * ∑ j : Fin m, ((conj (qt j))⁻¹ - qt j))‖ ≤
        (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * Pz * (1 - Pq ^ 2) := by
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
      have hfac_le : ((m + 1 : ℕ) : ℝ) * R / (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm_pos.le
        nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      have h1 : (((m + 1 : ℕ) : ℝ) * R / (m : ℝ)) * Pz ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * Pz :=
        mul_le_mul_of_nonneg_right hfac_le hPz0
      have h2 := mul_le_mul h1 h2_inner (norm_nonneg _) (by positivity)
      simpa [Pz, mul_assoc] using h2
    have hratio_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [one_le_div hm_pos]; push_cast; linarith
    have hmerge : Pq * (1 - Pz ^ 2) + Pz * (1 - Pq ^ 2) ≤ 1 - (Pq * Pz) ^ 2 := by
      have : (1 - (Pq * Pz) ^ 2) - (Pq * (1 - Pz ^ 2) + Pz * (1 - Pq ^ 2)) =
          (1 - Pq) * (1 - Pz) * (1 - Pq * Pz) := by ring
      have h1 : 0 ≤ 1 - Pq := by linarith
      have h2 : 0 ≤ 1 - Pz := by linarith
      have h3 : 0 ≤ 1 - Pq * Pz := by nlinarith
      have hprod3 : 0 ≤ (1 - Pq) * (1 - Pz) * (1 - Pq * Pz) := mul_nonneg (mul_nonneg h1 h2) h3
      linarith
    calc ‖(∏ j : Fin m, qt j) * (E₁z - conj (∑ k : Fin m, z k) * ∏ k : Fin m, z k) -
            ((((m + 1 : ℕ) : ℂ) * (R : ℂ) / (m : ℂ)) * (∏ k : Fin m, z k)) *
              ((∏ j : Fin m, qt j) * ∑ j : Fin m, ((conj (qt j))⁻¹ - qt j))‖
        ≤ ‖(∏ j : Fin m, qt j) * (E₁z - conj (∑ k : Fin m, z k) * ∏ k : Fin m, z k)‖ +
          ‖((((m + 1 : ℕ) : ℂ) * (R : ℂ) / (m : ℂ)) * (∏ k : Fin m, z k)) *
            ((∏ j : Fin m, qt j) * ∑ j : Fin m, ((conj (qt j))⁻¹ - qt j))‖ := norm_sub_le _ _
      _ ≤ Pq * (1 - Pz ^ 2) + (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * Pz * (1 - Pq ^ 2) :=
          add_le_add h1_bound h2_bound
      _ ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (Pq * (1 - Pz ^ 2) + Pz * (1 - Pq ^ 2)) := by
          have : 0 ≤ Pq * (1 - Pz ^ 2) := mul_nonneg hPq0 (by nlinarith)
          nlinarith
      _ ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - (Pq * Pz) ^ 2) :=
          mul_le_mul_of_nonneg_left hmerge (by positivity)
      _ = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2) := by rw [hJnorm]
  -- Step 5: Combine FTC with Step 2 + Step 4 + Maclaurin + Cauchy-Schwarz on G(t)
  have hmain_eq : (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m =
      (-1 : ℂ) ^ m * (Jt * WR + (a : ℂ) * ((∏ j : Fin m, qt j) * E₁z -
        Jt * ((m : ℂ) * (a : ℂ) - (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu))) -
      (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * ∫ t in (0 : ℝ)..1, G t := by
    have hmul := congrArg (fun u => (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * u) hF_ftc
    have hW_exp : WR = 1 + (m : ℂ) * (a : ℂ) ^ 2 -
        (((m + 1 : ℕ) : ℂ)) * (a : ℂ) * (R : ℂ) * mu + (m : ℂ) * (at_ : ℂ) * mu := by
      simp only [WR, originA, originB, Nat.add_sub_cancel, at_]
      push_cast; field_simp [hRC]; ring
    rw [mul_sub, mul_one, mul_add, hF1] at hmul
    have hterm : (((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * (-(m : ℂ) * (at_ : ℂ) * mu * ∫ t in (0 : ℝ)..1, F t) =
        -(m : ℂ) * (at_ : ℂ) * mu * ((-1 : ℂ) ^ m * Jt) := by
      rw [← hF_int]; ring
    rw [hterm] at hmul
    rw [hW_exp]
    linear_combination -hmul
  have hG_bound : ‖∫ t in (0 : ℝ)..1, G t‖ ≤
      (m : ℝ) * at_ ^ 2 * ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2) := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖G t‖ ≤ (m : ℝ) * at_ ^ 2 * (t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2)) := by
      intro t ht
      simp only [G]
      rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hat_pos.le, Real.norm_of_nonneg ht.1]
      set b : Fin m → ℝ := fun j => ‖1 - (at_ : ℂ) * (t : ℂ) * qt j‖
      have hb0 : ∀ j, 0 ≤ b j := fun j => norm_nonneg _
      have hsum_G : ‖∑ j : Fin m, (qt j) ^ 2 * ∏ k ∈ Finset.univ.erase j, (1 - (at_ : ℂ) * (t : ℂ) * qt k)‖ ≤
          ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, b k := by
        calc ‖∑ j : Fin m, (qt j) ^ 2 * ∏ k ∈ Finset.univ.erase j, (1 - (at_ : ℂ) * (t : ℂ) * qt k)‖
            ≤ ∑ j : Fin m, ‖(qt j) ^ 2 * ∏ k ∈ Finset.univ.erase j, (1 - (at_ : ℂ) * (t : ℂ) * qt k)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, b k := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, norm_pow, norm_prod]
              have hq2 : ‖qt j‖ ^ 2 ≤ 1 := by nlinarith [hq_norm j, norm_nonneg (qt j)]
              exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ => hb0 k) hq2
      have hmac := maclaurin_m_sub_one_le hm b hb0
      have hcs : ((∑ j : Fin m, b j) / (m : ℝ)) ^ 2 ≤ (∑ j : Fin m, b j ^ 2) / (m : ℝ) := by
        have h1 : (∑ j : Fin m, (1 : ℝ) * b j) ^ 2 ≤
            (∑ _j : Fin m, (1 : ℝ) ^ 2) * ∑ j : Fin m, b j ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) b
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h1
        rw [div_pow, div_le_div_iff₀ (pow_pos hm_pos 2) hm_pos]
        nlinarith
      have hQ_bound : (∑ j : Fin m, b j ^ 2) / (m : ℝ) ≤ originQuad a R xt t := by
        rw [div_le_iff₀ hm_pos]
        have hterm : ∀ j : Fin m, b j ^ 2 ≤ 1 - 2 * at_ * (qt j).re * t + at_ ^ 2 * t ^ 2 := by
          intro j
          simp only [b]; rw [← Complex.normSq_eq_norm_sq]
          have hqsq : (qt j).re ^ 2 + (qt j).im ^ 2 ≤ 1 := by
            have h1 := Complex.normSq_eq_norm_sq (qt j)
            rw [Complex.normSq_apply] at h1
            nlinarith [hq_norm j, norm_nonneg (qt j)]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
          nlinarith [ht.1, sq_nonneg (at_ * t)]
        have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
        have hx_sum : ∑ j : Fin m, (qt j).re = (m : ℝ) * xt := by
          simp only [xt, mu, one_div, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.re_sum]
          field_simp [hm_pos.ne']
        have hrhs : ∑ j : Fin m, (1 - 2 * at_ * (qt j).re * t + at_ ^ 2 * t ^ 2) =
            originQuad a R xt t * (m : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, originQuad, at_]
          have hf : ∑ j : Fin m, 2 * (a / R) * (qt j).re * t =
              2 * (a / R) * t * ∑ j : Fin m, (qt j).re := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hf, hx_sum]; ring
        linarith
      have havg_le : (∑ j : Fin m, b j) / (m : ℝ) ≤ (originQuad a R xt t) ^ ((1 : ℝ) / 2) := by
        have havg0 : 0 ≤ (∑ j : Fin m, b j) / (m : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun j _ => hb0 j) hm_pos.le
        have h2 : ((∑ j : Fin m, b j) / (m : ℝ)) ^ 2 ≤ originQuad a R xt t := hcs.trans hQ_bound
        have h3 := Real.rpow_le_rpow (sq_nonneg _) h2 (by positivity : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul havg0] at h3
        norm_num at h3
        exact h3
      have hpow_le : ((∑ j : Fin m, b j) / (m : ℝ)) ^ (m - 1) ≤
          (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2) := by
        have havg0 : 0 ≤ (∑ j : Fin m, b j) / (m : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun j _ => hb0 j) hm_pos.le
        have hQ0 : 0 ≤ originQuad a R xt t := le_trans (sq_nonneg _) (hcs.trans hQ_bound)
        calc ((∑ j : Fin m, b j) / (m : ℝ)) ^ (m - 1)
            ≤ ((originQuad a R xt t) ^ ((1 : ℝ) / 2)) ^ (m - 1) :=
              pow_le_pow_left₀ havg0 havg_le (m - 1)
          _ = (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0]; congr 1; ring
      have hsum_final : ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, b k ≤
          (m : ℝ) * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2) := by
        rw [div_le_iff₀ hm_pos] at hmac
        have hmul := mul_le_mul_of_nonneg_right hpow_le hm_pos.le
        linarith
      have hfinal := mul_le_mul_of_nonneg_left (hsum_G.trans hsum_final) (mul_nonneg (sq_nonneg at_) ht.1)
      linarith
    have hcontG : Continuous (fun t : ℝ => ‖G t‖) := by unfold G; fun_prop
    have hcontR : Continuous (fun t : ℝ => (m : ℝ) * at_ ^ 2 *
        (t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2))) := by
      have hcQ : Continuous (fun t : ℝ => originQuad a R xt t) := by unfold originQuad; fun_prop
      have hexp0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) zero_le_two
      exact continuous_const.mul (continuous_id.mul (hcQ.rpow_const fun _ => Or.inr hexp0))
    calc ‖∫ t in (0 : ℝ)..1, G t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖G t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (m : ℝ) * at_ ^ 2 *
            (t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2)) :=
          intervalIntegral.integral_mono_on zero_le_one
            (hcontG.intervalIntegrable 0 1) (hcontR.intervalIntegrable 0 1) hpt
      _ = (m : ℝ) * at_ ^ 2 *
            ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2) :=
          intervalIntegral.integral_const_mul _ _
  have hnorm_lhs : ‖(((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m‖ = ((m + 1 : ℕ) : ℝ) * R ^ m := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hR.le]
  calc ((m + 1 : ℕ) : ℝ) * R ^ m
      = ‖(((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m‖ := hnorm_lhs.symm
    _ ≤ ‖(-1 : ℂ) ^ m * (Jt * WR + (a : ℂ) * ((∏ j : Fin m, qt j) * E₁z -
            Jt * ((m : ℂ) * (a : ℂ) - (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu)))‖ +
          ‖(((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * ∫ t in (0 : ℝ)..1, G t‖ := by
        conv_lhs => rw [hmain_eq]
        exact norm_sub_le _ _
    _ ≤ ‖Jt‖ * ‖WR‖ + a * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2) +
          ((m + 1 : ℕ) : ℝ) * R ^ m * ((m : ℝ) * at_ ^ 2 *
            ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2)) := by
        have h1 : ‖(-1 : ℂ) ^ m * (Jt * WR + (a : ℂ) * ((∏ j : Fin m, qt j) * E₁z -
            Jt * ((m : ℂ) * (a : ℂ) - (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu)))‖ ≤
            ‖Jt‖ * ‖WR‖ + a * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2) := by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          calc ‖Jt * WR + (a : ℂ) * ((∏ j : Fin m, qt j) * E₁z -
                  Jt * ((m : ℂ) * (a : ℂ) - (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu))‖
              ≤ ‖Jt * WR‖ + ‖(a : ℂ) * ((∏ j : Fin m, qt j) * E₁z -
                  Jt * ((m : ℂ) * (a : ℂ) - (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu))‖ := norm_add_le _ _
            _ = ‖Jt‖ * ‖WR‖ + a * ‖(∏ j : Fin m, qt j) * E₁z -
                  Jt * ((m : ℂ) * (a : ℂ) - (((m + 1 : ℕ) : ℂ)) * (R : ℂ) * mu)‖ := by
                rw [norm_mul Jt WR, norm_mul (a : ℂ), Complex.norm_real,
                  Real.norm_of_nonneg ha0.le]
            _ ≤ ‖Jt‖ * ‖WR‖ + a * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2)) := by
                linarith [mul_le_mul_of_nonneg_left hres_bound ha0.le]
            _ = ‖Jt‖ * ‖WR‖ + a * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2) := by ring
        have h2 : ‖(((m + 1 : ℕ) : ℂ)) * (R : ℂ) ^ m * ∫ t in (0 : ℝ)..1, G t‖ ≤
            ((m + 1 : ℕ) : ℝ) * R ^ m * ((m : ℝ) * at_ ^ 2 *
              ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2)) := by
          rw [norm_mul, hnorm_lhs]
          exact mul_le_mul_of_nonneg_left hG_bound (by positivity)
        linarith
    _ = ‖Jt‖ * ‖WR‖ + (a * ((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (1 - ‖Jt‖ ^ 2) +
          ((m + 1 : ℕ) : ℝ) * (m : ℝ) * R ^ m * (a / R) ^ 2 *
            ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((m - 1 : ℕ) : ℝ) / 2) := by
        simp only [at_]; ring

/-! ## Borcea 2-Variance 3-Line Deduction (`c_n ≥ 1 / n`) -/

/-- Root centroid `(1 / n) ∑ z_k` of an `n`-tuple of roots. -/
noncomputable def rootCentroid {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ k : Fin n, z k

/-- Squared root 2-variance `σ₂(z)^2 = (1 / n) ∑ ‖z_k‖^2 - ‖centroid(z)‖^2`. -/
noncomputable def rootTwoVarianceSq {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  (1 / (n : ℝ)) * (∑ k : Fin n, ‖z k‖ ^ 2) - ‖rootCentroid z‖ ^ 2

/-- Universal variance cap `σ₂(z)^2 ≤ 1 - (1 - a^2) / n` whenever all `‖z_k‖ ≤ 1`
and one root equals `a`. -/
theorem rootTwoVarianceSq_le {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) {a : ℝ} (ha0 : 0 ≤ a)
    (hz : ∀ k, ‖z k‖ ≤ 1) (i₀ : Fin n) (hi₀ : z i₀ = (a : ℂ)) :
    rootTwoVarianceSq z ≤ 1 - (1 - a ^ 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ k : Fin n, ‖z k‖ ^ 2 ≤ a ^ 2 + ((n - 1 : ℕ) : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k => ‖z k‖ ^ 2) (Finset.mem_univ i₀)]
    have h1 : ‖z i₀‖ ^ 2 = a ^ 2 := by rw [hi₀, Complex.norm_real, Real.norm_of_nonneg ha0]
    have h2 : ∑ k ∈ Finset.univ.erase i₀, ‖z k‖ ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.univ.erase i₀, ‖z k‖ ^ 2
          ≤ ∑ _k ∈ Finset.univ.erase i₀, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => by nlinarith [hz k, norm_nonneg (z k)]
        _ = ((n - 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
            simp
    linarith
  unfold rootTwoVarianceSq
  have hcent : 0 ≤ ‖rootCentroid z‖ ^ 2 := sq_nonneg _
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast] at hsum
  have hdiv : (1 / (n : ℝ)) * (∑ k : Fin n, ‖z k‖ ^ 2) ≤ (1 / (n : ℝ)) * (a ^ 2 + ((n : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have heq : (1 / (n : ℝ)) * (a ^ 2 + ((n : ℝ) - 1)) = 1 - (1 - a ^ 2) / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- Exact algebraic step `(1 - a(1-a)/n)^2 - (1 - (1-a^2)/n) = (1-a)^2 (n + a^2) / n^2 ≥ 0`. -/
theorem borcea_algebraic_identity (n : ℕ) (hn : 1 ≤ n) (a : ℝ) :
    (1 - a * (1 - a) / (n : ℝ)) ^ 2 - (1 - (1 - a ^ 2) / (n : ℝ)) =
      (1 - a) ^ 2 * ((n : ℝ) + a ^ 2) / (n : ℝ) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]; ring

/-- Borcea 2-variance 3-line deduction (`Pod 9` §0 & `AS10` §0):
under the explicit Borcea 2-variance inequality hypothesis (no custom axioms!),
every degree `n ≥ 2` satisfies `IsValidSendovGapConst n (1 / n)`. -/
theorem borcea_two_variance_implies_inv_n (n : ℕ) (hn : 2 ≤ n)
    (hBorcea : ∀ (p : Polynomial ℂ) (a : ℝ), HasUnitDiskRoots p n a →
      ∀ (z : Fin n → ℂ), p = ∏ k : Fin n, (X - C (z k)) →
        ∃ ζ : ℂ, p.derivative.IsRoot ζ ∧ ‖ζ - (a : ℂ)‖ ^ 2 ≤ rootTwoVarianceSq z) :
    IsValidSendovGapConst n (1 / (n : ℝ)) := by
  intro p a hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨z', _, hp_fac, _, hz'_norm, _, _, _⟩ := exists_roots_and_crit_tuples hm hp
  let z : Fin (m + 1) → ℂ := Fin.cons (a : ℂ) z'
  have hp_prod : p = ∏ k : Fin (m + 1), (X - C (z k)) := by
    rw [hp_fac, Fin.prod_univ_succ]; rfl
  obtain ⟨ζ, hζ, hvar⟩ := hBorcea p a hp z hp_prod
  refine ⟨ζ, hζ, ?_⟩
  have ha0 : 0 ≤ a := hp.2.2.2.1
  have ha1 : a ≤ 1 := hp.2.2.2.2.1
  have hz_norm : ∀ k, ‖z k‖ ≤ 1 := by
    intro k
    refine Fin.cases ?_ (fun j => hz'_norm j) k
    simp [z, Complex.norm_real, Real.norm_of_nonneg ha0, ha1]
  have hcap := rootTwoVarianceSq_le (by omega : 1 ≤ m + 1) z ha0 hz_norm 0 rfl
  have hid := borcea_algebraic_identity (m + 1) (by omega) a
  have hnonneg : 0 ≤ (1 - a) ^ 2 * (((m + 1 : ℕ) : ℝ) + a ^ 2) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    positivity
  have hsq : ‖ζ - (a : ℂ)‖ ^ 2 ≤ (1 - (1 / ((m + 1 : ℕ) : ℝ)) * a * (1 - a)) ^ 2 := by
    have h1 : (1 / ((m + 1 : ℕ) : ℝ)) * a * (1 - a) = a * (1 - a) / ((m + 1 : ℕ) : ℝ) := by ring
    rw [h1]; linarith
  have hR_nonneg : 0 ≤ 1 - (1 / ((m + 1 : ℕ) : ℝ)) * a * (1 - a) := by
    have hinv : (1 / ((m + 1 : ℕ) : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by positivity)
    have ha1a : a * (1 - a) ≤ 1 := by nlinarith
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  nlinarith [norm_nonneg (ζ - (a : ℂ))]

/-! ## Pure-Kernel Rational (`ℚ`) and Integer (`ℤ`) Bernstein Non-Negativity Engines -/

/-- Horner evaluation of a low-to-high rational coefficient list at `x : ℝ`. -/
def qPolyEval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * qPolyEval cs x

/-- Exact rational Bernstein control coefficients of `p` on `[0, 1]`. -/
def bernsteinCoeffs01 (p : List ℚ) : List ℚ :=
  let d := p.length - 1
  (List.range p.length).map fun j =>
    ((List.range (j + 1)).map fun k =>
      (p.getD k 0) * ((Nat.choose j k : ℚ) / (Nat.choose d k : ℚ))).sum

/-- Horner evaluation equals power sum `∑ k < p.length, p[k] * x^k`. -/
theorem qPolyEval_eq_sum (p : List ℚ) (x : ℝ) :
    qPolyEval p x = ∑ k ∈ Finset.range p.length, (p.getD k 0 : ℝ) * x ^ k := by
  induction p with
  | nil => simp [qPolyEval]
  | cons c cs ih =>
    simp only [qPolyEval, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [pow_succ', mul_left_comm]
    · simp

/-- Exact binomial identity `choose(d, j) * choose(j, k) = choose(d, k) * choose(d - k, j - k)`
for `k ≤ j ≤ d`. -/
theorem choose_bernstein_id {d j k : ℕ} (hkj : k ≤ j) (_hjd : j ≤ d) :
    Nat.choose d j * Nat.choose j k = Nat.choose d k * Nat.choose (d - k) (j - k) :=
  Nat.choose_mul (n := d) (k := j) (s := k) hkj

/-- Exact rational Bernstein expansion of `qPolyEval p u` on `ℝ`. -/
theorem qPolyEval_eq_bernstein_sum (p : List ℚ) (u : ℝ) :
    qPolyEval p u =
      ∑ j ∈ Finset.range p.length,
        ((bernsteinCoeffs01 p).getD j 0 : ℝ) *
          (Nat.choose (p.length - 1) j : ℝ) * u ^ j * (1 - u) ^ (p.length - 1 - j) := by
  cases p with
  | nil => simp [qPolyEval, bernsteinCoeffs01]
  | cons c cs =>
    set p : List ℚ := c :: cs
    set d : ℕ := cs.length
    have hlen : p.length = d + 1 := rfl
    have hpred : p.length - 1 = d := Nat.add_sub_cancel _ 1
    rw [qPolyEval_eq_sum, hpred, hlen]
    have hexpand : ∀ k ∈ Finset.range (d + 1),
        (p.getD k 0 : ℝ) * u ^ k =
          ∑ j ∈ Finset.range (d + 1),
            if k ≤ j then
              (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
            else 0 := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hbin : (1 : ℝ) = (u + (1 - u)) ^ (d - k) := by ring
      conv_lhs => rw [← mul_one ((p.getD k 0 : ℝ) * u ^ k), hbin, add_pow, Finset.mul_sum]
      symm
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
      · intro i hi; refine ⟨i + k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have h1 : d - k - (j - k) = d - j := by omega
        have h2 : u ^ k * u ^ (j - k) = u ^ j := by rw [← pow_add, Nat.add_sub_of_le hj.2]
        rw [h1]
        calc (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
            = (p.getD k 0 : ℝ) * (u ^ k * u ^ (j - k)) * (1 - u) ^ (d - j) *
                (Nat.choose (d - k) (j - k) : ℝ) := by rw [h2]; ring
          _ = (p.getD k 0 : ℝ) * u ^ k * (u ^ (j - k) * (1 - u) ^ (d - j) *
                (Nat.choose (d - k) (j - k) : ℝ)) := by ring
    calc ∑ k ∈ Finset.range (d + 1), (p.getD k 0 : ℝ) * u ^ k
        = ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            if k ≤ j then
              (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
            else 0 := Finset.sum_congr rfl hexpand
      _ = ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
            if k ≤ j then
              (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
            else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (d + 1),
            ((bernsteinCoeffs01 p).getD j 0 : ℝ) *
              (Nat.choose d j : ℝ) * u ^ j * (1 - u) ^ (d - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hcoeff : ((bernsteinCoeffs01 p).getD j 0 : ℝ) =
              ∑ k ∈ Finset.range (j + 1),
                (p.getD k 0 : ℝ) * ((Nat.choose j k : ℝ) / (Nat.choose d k : ℝ)) := by
            have hget : (bernsteinCoeffs01 p).getD j 0 =
                ((List.range (j + 1)).map fun k =>
                  (p.getD k 0) * ((Nat.choose j k : ℚ) / (Nat.choose d k : ℚ))).sum := by
              unfold bernsteinCoeffs01
              rw [hpred, hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega)]
              rfl
            rw [hget, list_sum_map_range]; push_cast; rfl
          rw [hcoeff, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
            Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hfilt : (Finset.range (d + 1)).filter (· ≤ j) = Finset.range (j + 1) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkd : k ≤ d := hkj.trans hjd
          have hcdk : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
          have hbid : (Nat.choose d j : ℝ) * (Nat.choose j k : ℝ) =
              (Nat.choose d k : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) := by
            exact_mod_cast choose_bernstein_id hkj hjd
          have hratio : ((Nat.choose j k : ℝ) / (Nat.choose d k : ℝ)) * (Nat.choose d j : ℝ) =
              (Nat.choose (d - k) (j - k) : ℝ) := by
            field_simp [hcdk]; linarith
          calc (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
              = (p.getD k 0 : ℝ) * (((Nat.choose j k : ℝ) / (Nat.choose d k : ℝ)) *
                  (Nat.choose d j : ℝ)) * u ^ j * (1 - u) ^ (d - j) := by rw [hratio]
            _ = (p.getD k 0 : ℝ) * ((Nat.choose j k : ℝ) / (Nat.choose d k : ℝ)) *
                  (Nat.choose d j : ℝ) * u ^ j * (1 - u) ^ (d - j) := by ring

/-- Helper: `l.getD j d ∈ l` whenever `j < l.length`. -/
theorem list_getD_mem {α : Type*} (l : List α) (j : ℕ) (d : α) (hj : j < l.length) :
    l.getD j d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

/-- Rational Bernstein non-negativity certification lemma (`Basic.lean`):
if every Bernstein control coefficient of `p` on `[0, 1]` is `≥ 0`, then `qPolyEval p u ≥ 0`
for all `u ∈ [0, 1]`. -/
theorem bernstein_nonneg_of_coeffs_nonneg (p : List ℚ)
    (hnn : ∀ c ∈ bernsteinCoeffs01 p, (0 : ℚ) ≤ c) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ qPolyEval p u := by
  rw [qPolyEval_eq_bernstein_sum]
  refine Finset.sum_nonneg fun j hj => ?_
  have hj_lt : j < (bernsteinCoeffs01 p).length := by
    simp only [bernsteinCoeffs01, List.length_map, List.length_range]
    exact Finset.mem_range.mp hj
  have hc0 : (0 : ℝ) ≤ ((bernsteinCoeffs01 p).getD j 0 : ℝ) := by
    exact_mod_cast hnn _ (list_getD_mem _ _ _ hj_lt)
  have h1u : 0 ≤ 1 - u := by linarith
  positivity

/-- Zero-GCD Integer Polynomial (`List ℤ`) Engine for fast pure-kernel Bernstein certification! -/
def zPolyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * zPolyEval cs x

def zPolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zPolyAdd p q

def zPolyScale (s : ℤ) (p : List ℤ) : List ℤ :=
  p.map (s * ·)

def zPolySub (p q : List ℤ) : List ℤ :=
  zPolyAdd p (zPolyScale (-1) q)

def zPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => zPolyAdd (zPolyScale a q) (0 :: zPolyMul p q)

def zPolyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => zPolyMul p (zPolyPow p n)

/-- Homogenized affine composition: computes `den^(p.length - 1) * p((a0 + d1 * u) / den)`
in pure `List ℤ` arithmetic (zero division, zero GCD). -/
def zPolyComposeHomog : List ℤ → ℤ → ℤ → ℤ → List ℤ
  | [], _, _, _ => []
  | [c], _, _, _ => [c]
  | c :: rest, a0, d1, den =>
      zPolyAdd [c * den ^ rest.length] (zPolyMul [a0, d1] (zPolyComposeHomog rest a0 d1 den))

/-- Scaled integer Bernstein coefficients `B_j = ∑_{k=0}^j p[k] * choose(d - k, j - k)`.
Notice `B_j = choose(d, j) * b_j` is ALWAYS an exact integer, with zero division! -/
def zBernsteinCoeffs (p : List ℤ) : List ℤ :=
  let d := p.length - 1
  (List.range p.length).map fun j =>
    ((List.range (j + 1)).map fun k =>
      (p.getD k 0) * (Nat.choose (d - k) (j - k) : ℤ)).sum

/-- Pure-kernel computable certificate: all scaled integer Bernstein coeffs of `p` on `[a0/den, a1/den]`
are strictly positive (`> 0`). -/
def zBernsteinPosOn (p : List ℤ) (a0 a1 den : ℤ) : Bool :=
  let q := zPolyComposeHomog p a0 (a1 - a0) den
  !q.isEmpty && (zBernsteinCoeffs q).all (· > 0)

/-- Pure-kernel computable certificate: all scaled integer Bernstein coeffs of `p` on `[a0/den, a1/den]`
are non-negative (`≥ 0`). -/
def zBernsteinNonnegOn (p : List ℤ) (a0 a1 den : ℤ) : Bool :=
  let q := zPolyComposeHomog p a0 (a1 - a0) den
  !q.isEmpty && (zBernsteinCoeffs q).all (· ≥ 0)

/-- Exact synthetic quotient by `(1 - x)` in `List ℤ` (soundness checked by exact multiplication!). -/
def zPolyDiv1mXStep : List ℤ → ℤ → List ℤ
  | [], _ => []
  | [_], _ => []
  | c :: rest, acc =>
      let nxt := acc + c
      nxt :: zPolyDiv1mXStep rest nxt

def zPolyDiv1mX (p : List ℤ) : ℕ → List ℤ
  | 0 => p
  | k + 1 => zPolyDiv1mX (zPolyDiv1mXStep p 0) k

/-- Trim trailing zeros for exact polynomial equality checks. -/
def zPolyTrimAux : List ℤ → List ℤ
  | [] => []
  | c :: cs => if c == 0 then zPolyTrimAux cs else c :: cs

def zPolyTrim (p : List ℤ) : List ℤ :=
  (zPolyTrimAux p.reverse).reverse

theorem zPolyEval_add (p q : List ℤ) (x : ℝ) :
    zPolyEval (zPolyAdd p q) x = zPolyEval p x + zPolyEval q x := by
  induction p generalizing q with
  | nil => simp [zPolyAdd, zPolyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [zPolyAdd, zPolyEval]
    | cons b q => simp [zPolyAdd, zPolyEval, ih]; ring

theorem zPolyEval_scale (s : ℤ) (p : List ℤ) (x : ℝ) :
    zPolyEval (zPolyScale s p) x = (s : ℝ) * zPolyEval p x := by
  induction p with
  | nil => simp [zPolyScale, zPolyEval]
  | cons a p ih =>
    change ((s * a : ℤ) : ℝ) + x * zPolyEval (zPolyScale s p) x = (s : ℝ) * ((a : ℝ) + x * zPolyEval p x)
    rw [ih]; push_cast; ring

theorem zPolyEval_sub (p q : List ℤ) (x : ℝ) :
    zPolyEval (zPolySub p q) x = zPolyEval p x - zPolyEval q x := by
  simp [zPolySub, zPolyEval_add, zPolyEval_scale]; ring

theorem zPolyEval_mul (p q : List ℤ) (x : ℝ) :
    zPolyEval (zPolyMul p q) x = zPolyEval p x * zPolyEval q x := by
  induction p with
  | nil => simp [zPolyMul, zPolyEval]
  | cons a p ih => simp [zPolyMul, zPolyEval, zPolyEval_add, zPolyEval_scale, ih]; ring

theorem zPolyEval_pow (p : List ℤ) (n : ℕ) (x : ℝ) :
    zPolyEval (zPolyPow p n) x = (zPolyEval p x) ^ n := by
  induction n with
  | zero => simp [zPolyPow, zPolyEval]
  | succ n ih => simp [zPolyPow, zPolyEval_mul, ih, pow_succ']

theorem zPolyEval_append (p q : List ℤ) (x : ℝ) :
    zPolyEval (p ++ q) x = zPolyEval p x + x ^ p.length * zPolyEval q x := by
  induction p with
  | nil => simp [zPolyEval]
  | cons a p ih => simp [zPolyEval, ih, pow_succ']; ring

theorem zPolyEval_trimAux_reverse (p : List ℤ) (x : ℝ) :
    zPolyEval (zPolyTrimAux p).reverse x = zPolyEval p.reverse x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    unfold zPolyTrimAux
    by_cases ha : a = 0
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte, List.reverse_cons, zPolyEval_append, zPolyEval,
        Int.cast_zero, mul_zero, add_zero]
      exact ih
    · simp [ha]

theorem zPolyEval_trim (p : List ℤ) (x : ℝ) :
    zPolyEval (zPolyTrim p) x = zPolyEval p x := by
  unfold zPolyTrim
  rw [zPolyEval_trimAux_reverse, List.reverse_reverse]

theorem zPolyEval_composeHomog (p : List ℤ) (a0 d1 den : ℤ) (hden : (den : ℝ) ≠ 0) (u : ℝ) :
    zPolyEval (zPolyComposeHomog p a0 d1 den) u =
      (den : ℝ) ^ (p.length - 1) * zPolyEval p (((a0 : ℝ) + (d1 : ℝ) * u) / (den : ℝ)) := by
  induction p with
  | nil => simp [zPolyComposeHomog, zPolyEval]
  | cons c rest ih =>
    cases rest with
    | nil => simp [zPolyComposeHomog, zPolyEval]
    | cons r rs =>
      simp only [zPolyComposeHomog, zPolyEval_add, zPolyEval_mul, zPolyEval, ih,
        List.length_cons, Nat.add_sub_cancel]
      push_cast
      rw [pow_succ]
      field_simp [hden]
      ring

theorem zPolyEval_eq_sum (p : List ℤ) (x : ℝ) :
    zPolyEval p x = ∑ k ∈ Finset.range p.length, (p.getD k 0 : ℝ) * x ^ k := by
  induction p with
  | nil => simp [zPolyEval]
  | cons c cs ih =>
    simp only [zPolyEval, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [pow_succ', mul_left_comm]
    · simp

/-- Exact integer scaled-Bernstein expansion of `zPolyEval p u`. -/
theorem zPolyEval_eq_zBernstein_sum (p : List ℤ) (u : ℝ) :
    zPolyEval p u =
      ∑ j ∈ Finset.range p.length,
        ((zBernsteinCoeffs p).getD j 0 : ℝ) * u ^ j * (1 - u) ^ (p.length - 1 - j) := by
  cases p with
  | nil => simp [zPolyEval, zBernsteinCoeffs]
  | cons c cs =>
    set p : List ℤ := c :: cs
    set d : ℕ := cs.length
    have hlen : p.length = d + 1 := rfl
    have hpred : p.length - 1 = d := Nat.add_sub_cancel _ 1
    rw [zPolyEval_eq_sum, hpred, hlen]
    have hexpand : ∀ k ∈ Finset.range (d + 1),
        (p.getD k 0 : ℝ) * u ^ k =
          ∑ j ∈ Finset.range (d + 1),
            if k ≤ j then
              (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
            else 0 := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hbin : (1 : ℝ) = (u + (1 - u)) ^ (d - k) := by ring
      conv_lhs => rw [← mul_one ((p.getD k 0 : ℝ) * u ^ k), hbin, add_pow, Finset.mul_sum]
      symm
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
      · intro i hi; refine ⟨i + k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have h1 : d - k - (j - k) = d - j := by omega
        have h2 : u ^ k * u ^ (j - k) = u ^ j := by rw [← pow_add, Nat.add_sub_of_le hj.2]
        rw [h1]
        calc (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
            = (p.getD k 0 : ℝ) * (u ^ k * u ^ (j - k)) * (1 - u) ^ (d - j) *
                (Nat.choose (d - k) (j - k) : ℝ) := by rw [h2]; ring
          _ = (p.getD k 0 : ℝ) * u ^ k * (u ^ (j - k) * (1 - u) ^ (d - j) *
                (Nat.choose (d - k) (j - k) : ℝ)) := by ring
    calc ∑ k ∈ Finset.range (d + 1), (p.getD k 0 : ℝ) * u ^ k
        = ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            if k ≤ j then
              (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
            else 0 := Finset.sum_congr rfl hexpand
      _ = ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
            if k ≤ j then
              (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) * u ^ j * (1 - u) ^ (d - j)
            else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (d + 1),
            ((zBernsteinCoeffs p).getD j 0 : ℝ) * u ^ j * (1 - u) ^ (d - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hcoeff : ((zBernsteinCoeffs p).getD j 0 : ℝ) =
              ∑ k ∈ Finset.range (j + 1), (p.getD k 0 : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) := by
            have hget : (zBernsteinCoeffs p).getD j 0 =
                ((List.range (j + 1)).map fun k =>
                  (p.getD k 0) * (Nat.choose (d - k) (j - k) : ℤ)).sum := by
              unfold zBernsteinCoeffs
              rw [hpred, hlen, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (Finset.mem_range.mp hj)]
              rfl
            rw [hget, list_sum_map_range]; push_cast; rfl
          rw [hcoeff, Finset.sum_mul, Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hfilt : (Finset.range (d + 1)).filter (· ≤ j) = Finset.range (j + 1) := by
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]

/-- Soundness of `zBernsteinPosOn`: strict positivity on `[a0/den, a1/den]`. -/
theorem zPolyEval_pos_of_zBernsteinPosOn (p : List ℤ) (a0 a1 den : ℤ)
    (hden : (0 : ℤ) < den) (hord : a0 < a1)
    (hcert : zBernsteinPosOn p a0 a1 den = true)
    {x : ℝ} (hlo : (a0 : ℝ) / (den : ℝ) ≤ x) (hhi : x ≤ (a1 : ℝ) / (den : ℝ)) :
    0 < zPolyEval p x := by
  set q := zPolyComposeHomog p a0 (a1 - a0) den
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  have hd1R : (0 : ℝ) < ((a1 - a0 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < a1 - a0)
  set u : ℝ := (x * (den : ℝ) - (a0 : ℝ)) / ((a1 - a0 : ℤ) : ℝ)
  have hu0 : 0 ≤ u := by
    apply div_nonneg _ hd1R.le
    have := (div_le_iff₀ hdenR).mp hlo; linarith
  have hu1 : u ≤ 1 := by
    rw [div_le_one hd1R]
    have := (le_div_iff₀ hdenR).mp hhi
    push_cast; linarith
  have hx_eq : ((a0 : ℝ) + ((a1 - a0 : ℤ) : ℝ) * u) / (den : ℝ) = x := by
    simp only [u]; field_simp [hdenR.ne', hd1R.ne']; ring
  have hq_ev : zPolyEval q u = (den : ℝ) ^ (p.length - 1) * zPolyEval p x := by
    rw [← hx_eq]; exact zPolyEval_composeHomog p a0 (a1 - a0) den hdenR.ne' u
  have hcert' : q.isEmpty = false ∧ ∀ b ∈ zBernsteinCoeffs q, (0 : ℤ) < b := by
    simp only [zBernsteinPosOn, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      decide_eq_true_eq] at hcert
    exact hcert
  have hq_pos : 0 < zPolyEval q u := by
    rw [zPolyEval_eq_zBernstein_sum]
    have hq_len : 0 < q.length := by
      cases hq : q with
      | nil => simp [hq] at hcert'
      | cons _ _ => simp
    set d := q.length - 1
    have hcoeff_pos : ∀ j ∈ Finset.range q.length, 0 < ((zBernsteinCoeffs q).getD j 0 : ℝ) := by
      intro j hj
      have hj_lt : j < (zBernsteinCoeffs q).length := by
        simp only [zBernsteinCoeffs, List.length_map, List.length_range]
        exact Finset.mem_range.mp hj
      exact Int.cast_pos.mpr (hcert'.2 _ (list_getD_mem _ _ _ hj_lt))
    have hsum_nonneg : ∀ j ∈ Finset.range q.length,
        0 ≤ ((zBernsteinCoeffs q).getD j 0 : ℝ) * u ^ j * (1 - u) ^ (d - j) := by
      intro j hj
      have hc := (hcoeff_pos j hj).le
      have h1u : 0 ≤ 1 - u := by linarith
      positivity
    by_cases hu_eq1 : u = 1
    · refine Finset.sum_pos' hsum_nonneg ⟨d, Finset.mem_range.mpr (by omega), ?_⟩
      have hc := hcoeff_pos d (Finset.mem_range.mpr (by omega))
      simpa [hu_eq1] using hc
    · have h1u_pos : 0 < 1 - u := by
        have : u < 1 := lt_of_le_of_ne hu1 hu_eq1
        linarith
      refine Finset.sum_pos' hsum_nonneg ⟨0, Finset.mem_range.mpr hq_len, ?_⟩
      have hc := hcoeff_pos 0 (Finset.mem_range.mpr hq_len)
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact mul_pos hc (pow_pos h1u_pos d)
  rw [hq_ev] at hq_pos
  exact pos_of_mul_pos_right hq_pos (pow_nonneg hdenR.le _)

/-- Soundness of `zBernsteinNonnegOn`: non-negativity on `[a0/den, a1/den]`. -/
theorem zPolyEval_nonneg_of_zBernsteinNonnegOn (p : List ℤ) (a0 a1 den : ℤ)
    (hden : (0 : ℤ) < den) (hord : a0 < a1)
    (hcert : zBernsteinNonnegOn p a0 a1 den = true)
    {x : ℝ} (hlo : (a0 : ℝ) / (den : ℝ) ≤ x) (hhi : x ≤ (a1 : ℝ) / (den : ℝ)) :
    0 ≤ zPolyEval p x := by
  set q := zPolyComposeHomog p a0 (a1 - a0) den
  have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  have hd1R : (0 : ℝ) < ((a1 - a0 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < a1 - a0)
  set u : ℝ := (x * (den : ℝ) - (a0 : ℝ)) / ((a1 - a0 : ℤ) : ℝ)
  have hu0 : 0 ≤ u := by
    apply div_nonneg _ hd1R.le
    have := (div_le_iff₀ hdenR).mp hlo; linarith
  have hu1 : u ≤ 1 := by
    rw [div_le_one hd1R]
    have := (le_div_iff₀ hdenR).mp hhi
    push_cast; linarith
  have hx_eq : ((a0 : ℝ) + ((a1 - a0 : ℤ) : ℝ) * u) / (den : ℝ) = x := by
    simp only [u]; field_simp [hdenR.ne', hd1R.ne']; ring
  have hq_ev : zPolyEval q u = (den : ℝ) ^ (p.length - 1) * zPolyEval p x := by
    rw [← hx_eq]; exact zPolyEval_composeHomog p a0 (a1 - a0) den hdenR.ne' u
  have hcert' : q.isEmpty = false ∧ ∀ b ∈ zBernsteinCoeffs q, (0 : ℤ) ≤ b := by
    simp only [zBernsteinNonnegOn, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      decide_eq_true_eq] at hcert
    exact hcert
  have hq_nn : 0 ≤ zPolyEval q u := by
    rw [zPolyEval_eq_zBernstein_sum]
    refine Finset.sum_nonneg fun j hj => ?_
    have hj_lt : j < (zBernsteinCoeffs q).length := by
      simp only [zBernsteinCoeffs, List.length_map, List.length_range]
      exact Finset.mem_range.mp hj
    have hc : (0 : ℝ) ≤ ((zBernsteinCoeffs q).getD j 0 : ℝ) := by
      exact_mod_cast hcert'.2 _ (list_getD_mem _ _ _ hj_lt)
    have h1u : 0 ≤ 1 - u := by linarith
    positivity
  rw [hq_ev] at hq_nn
  exact nonneg_of_mul_nonneg_right hq_nn (pow_pos hdenR _)

/-- Soundness of certified `(1 - x)^k` division: if `zPolyTrim ((1 - x)^k * q) = zPolyTrim p`,
then `zPolyEval p x = (1 - x)^k * zPolyEval q x`. -/
theorem zPolyEval_of_div1mX_eq (p q : List ℤ) (k : ℕ)
    (heq : zPolyTrim (zPolyMul (zPolyPow [1, -1] k) q) = zPolyTrim p) (x : ℝ) :
    zPolyEval p x = (1 - x) ^ k * zPolyEval q x := by
  have h1 := congrArg (fun l => zPolyEval l x) heq
  rw [zPolyEval_trim, zPolyEval_trim, zPolyEval_mul, zPolyEval_pow] at h1
  have hbase : zPolyEval [1, -1] x = 1 - x := by simp [zPolyEval]; ring
  rw [hbase] at h1
  exact h1.symm

end SendovGap
