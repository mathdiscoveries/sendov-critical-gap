/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap

public import Mathlib.Tactic.FinCases

/-!
# SendovGap.Sanity

Kernel-checked sanity suite for `Challenge.lean`:
1. Affirmative and negative named theorem tests covering every one of the 26
   definitions exposed in `Challenge.lean`.
2. Exact kernel-bound hypothesis-satisfiability witnesses (`∃ b₁, …, ∃ bₙ, True`) for every one
   of the 38 compared theorems in `Challenge.lean` that have binders (including
   those whose head definition `IsValidSendovGapConst` unfolds to binders).

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate
open Polynomial Complex MeasureTheory

namespace SendovGap.Sanity

/-! ## Helper Concrete Polynomials -/

private theorem x_sq_hasUnitDiskRoots :
    HasUnitDiskRoots ((X - C (0 : ℂ)) * X) 2 0 := by
  refine ⟨?_, ?_, le_rfl, le_rfl, by norm_num, ?_, ?_⟩
  · exact (Polynomial.monic_X_sub_C (0 : ℂ)).mul Polynomial.monic_X
  · rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) Polynomial.X_ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X]
  · simp [Polynomial.IsRoot]
  · intro z hz
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> simp

private theorem x_sq_sub_one_hasUnitDiskRoots :
    HasUnitDiskRoots ((X - C (1 : ℂ)) * (X + C (1 : ℂ))) 2 1 := by
  refine ⟨?_, ?_, le_rfl, by norm_num, le_rfl, ?_, ?_⟩
  · have hm2 : (X + C (1 : ℂ)).Monic := by
      rw [show X + C (1 : ℂ) = X - C (-1 : ℂ) by rw [map_neg]; ring]
      exact Polynomial.monic_X_sub_C (-1 : ℂ)
    exact (Polynomial.monic_X_sub_C (1 : ℂ)).mul hm2
  · have hne2 : (X + C (1 : ℂ)) ≠ 0 := by
      rw [show X + C (1 : ℂ) = X - C (-1 : ℂ) by rw [map_neg]; ring]
      exact Polynomial.X_sub_C_ne_zero _
    have hdeg2 : (X + C (1 : ℂ)).natDegree = 1 := by
      rw [show X + C (1 : ℂ) = X - C (-1 : ℂ) by rw [map_neg]; ring]
      exact Polynomial.natDegree_X_sub_C _
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne2,
      Polynomial.natDegree_X_sub_C, hdeg2]
  · simp [Polynomial.IsRoot]
  · intro z hz
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | h
    · simp
    · have hz1 : z = -1 := eq_neg_of_add_eq_zero_left h
      rw [hz1]; simp

/-! ## Part 1: Affirmative and Negative Tests for All 26 Challenge Definitions -/

theorem hasUnitDiskRoots_aff :
    HasUnitDiskRoots ((X - C (0 : ℂ)) * X) 2 0 :=
  x_sq_hasUnitDiskRoots

theorem hasUnitDiskRoots_neg :
    ¬ HasUnitDiskRoots (X * (X - C (2 : ℂ))) 2 0 := by
  intro h
  have h2 := h.2.2.2.2.2.2 (2 : ℂ) (by simp [Polynomial.IsRoot])
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs] at h2
  norm_num at h2

theorem satisfiesSendovGap_aff :
    SatisfiesSendovGap ((X - C (0 : ℂ)) * X) 0 0 := by
  refine ⟨0, ?_, by simp⟩
  simp [Polynomial.IsRoot, Polynomial.derivative_mul]

theorem satisfiesSendovGap_neg :
    ¬ SatisfiesSendovGap ((X - C (1 : ℂ)) * (X + C (1 : ℂ))) 1 (1 / 2) := by
  rintro ⟨ζ, hζ, hdist⟩
  simp only [Polynomial.IsRoot, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, add_zero, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hζ
  have h2ζ : (2 : ℂ) * ζ = 0 := by linear_combination hζ
  have hζ0 : ζ = 0 := (mul_eq_zero.mp h2ζ).resolve_left (by norm_num)
  rw [hζ0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hdist
  norm_num at hdist

theorem isValidSendovGapConst_aff : IsValidSendovGapConst 3 (1 / 3) :=
  cubic_sendov_gap_one_third

theorem isValidSendovGapConst_neg : ¬ IsValidSendovGapConst 3 1 := by
  intro h
  have hle := cubic_sendov_gap_le_one_third 1 h
  norm_num at hle

theorem polarQuad_aff : polarQuad 0 1 0 1 = 1 := by
  unfold polarQuad; norm_num

theorem polarQuad_neg : polarQuad 0 1 0 1 ≠ 0 := by
  unfold polarQuad; norm_num

theorem originQuad_aff : originQuad 0 1 0 1 = 1 := by
  unfold originQuad; norm_num

theorem originQuad_neg : originQuad 0 1 0 1 ≠ 0 := by
  unfold originQuad; norm_num

theorem originA_aff : originA 3 1 = 3 := by
  unfold originA; norm_num

theorem originA_neg : originA 3 1 ≠ 0 := by
  unfold originA; norm_num

theorem originB_aff : originB 3 1 1 = 1 := by
  unfold originB; norm_num

theorem originB_neg : originB 3 1 1 ≠ 0 := by
  unfold originB; norm_num

theorem nearestCritDist_aff : nearestCritDist ((X - C (0 : ℂ)) * X) 0 = 0 := by
  refine le_antisymm ?_ ?_
  · exact (nearestCritDist_le_iff x_sq_hasUnitDiskRoots).mpr satisfiesSendovGap_aff
  · unfold nearestCritDist
    refine le_csInf ⟨‖(0 : ℂ) - ((0 : ℝ) : ℂ)‖, 0, ?_, rfl⟩ ?_
    · simp [Polynomial.IsRoot, Polynomial.derivative_mul]
    · rintro r ⟨_ζ, _, rfl⟩
      exact norm_nonneg _

theorem nearestCritDist_neg :
    nearestCritDist ((X - C (1 : ℂ)) * (X + C (1 : ℂ))) 1 ≠ 0 := by
  intro h0
  have hle : nearestCritDist ((X - C (1 : ℂ)) * (X + C (1 : ℂ))) 1 ≤ 1 / 2 := by
    rw [h0]; norm_num
  exact satisfiesSendovGap_neg ((nearestCritDist_le_iff x_sq_sub_one_hasUnitDiskRoots).mp hle)

theorem sendovRadius_aff : sendovRadius 3 0 ≤ 1 :=
  (sendovRadius_le_iff (by norm_num) le_rfl (by norm_num)).mpr fun _ hp =>
    satisfiesSendovGap_zero hp

theorem sendovRadius_neg : sendovRadius 2 1 ≠ 0 := by
  intro h0
  have hle : sendovRadius 2 1 ≤ 1 / 2 := by rw [h0]; norm_num
  have hsat := (sendovRadius_le_iff le_rfl (by norm_num) le_rfl).mp hle
    ((X - C (1 : ℂ)) * (X + C (1 : ℂ))) x_sq_sub_one_hasUnitDiskRoots
  exact satisfiesSendovGap_neg hsat

theorem sendovGapConst_aff : ((1 / 3 : ℝ) : EReal) ≤ sendovGapConst 3 :=
  ((isValidSendovGapConst_iff_le_sendovGapConst (by norm_num)).1 (1 / 3)).mp
    cubic_sendov_gap_one_third

theorem sendovGapConst_neg : sendovGapConst 3 ≠ ((1 : ℝ) : EReal) := by
  intro h1
  have hub : sendovGapConst 3 ≤ ((1 / 3 : ℝ) : EReal) :=
    (isValidSendovGapConst_iff_le_sendovGapConst (by norm_num)).2.1 (1 / 3)
      cubic_sendov_gap_le_one_third
  rw [h1, EReal.coe_le_coe_iff] at hub
  norm_num at hub

theorem quarticScalarPolarJ3_aff : quarticScalarPolarJ3 0 1 = 1 / 4 := by
  unfold quarticScalarPolarJ3; norm_num

theorem quarticScalarPolarJ3_neg : quarticScalarPolarJ3 0 1 ≠ 1 := by
  unfold quarticScalarPolarJ3; norm_num

theorem polyRev_aff : (polyRev 1 X).coeff 0 = 1 := by
  rw [polyRev_coeff]; simp

theorem polyRev_neg : (polyRev 1 X).coeff 1 ≠ 1 := by
  rw [polyRev_coeff]; simp

theorem rootCentroid_aff : rootCentroid (fun _ : Fin 2 => (1 : ℂ)) = 1 := by
  unfold rootCentroid
  rw [Fin.sum_univ_two]
  norm_num

theorem rootCentroid_neg : rootCentroid (fun _ : Fin 2 => (1 : ℂ)) ≠ 0 := by
  rw [rootCentroid_aff]; norm_num

theorem rootTwoVarianceSq_aff : rootTwoVarianceSq (fun _ : Fin 2 => (1 : ℂ)) = 0 := by
  unfold rootTwoVarianceSq
  rw [rootCentroid_aff, Fin.sum_univ_two]
  norm_num

theorem rootTwoVarianceSq_neg :
    rootTwoVarianceSq (fun k : Fin 2 => if k.val = 0 then (1 : ℂ) else -1) ≠ 0 := by
  have hcent : rootCentroid (fun k : Fin 2 => if k.val = 0 then (1 : ℂ) else -1) = 0 := by
    unfold rootCentroid
    rw [Fin.sum_univ_two]
    simp
  unfold rootTwoVarianceSq
  rw [hcent, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, norm_one, norm_neg, norm_zero]
  norm_num

theorem twoChannelBdryThreshold_aff : twoChannelBdryThreshold 3 = 1 / 3 :=
  twoChannelBdryThreshold_at_3

theorem twoChannelBdryThreshold_neg : twoChannelBdryThreshold 4 ≠ 1 / 3 := by
  rw [twoChannelBdryThreshold_at_4]; norm_num

theorem xiPol_aff : xiPol 5 0 = 0 := by
  unfold xiPol; norm_num

theorem xiPol_neg : xiPol 5 1 ≠ 0 := by
  unfold xiPol; norm_num

theorem xiOrig_aff : xiOrig 3 0 = 0 := by
  unfold xiOrig; norm_num

theorem xiOrig_neg : xiOrig 4 0 ≠ 0 := by
  unfold xiOrig; norm_num

theorem xtGL_aff : xtGL (1 / 2) (1 / 2) = -1 := by
  unfold xtGL; norm_num

theorem xtGL_neg : xtGL (1 / 2) (1 / 2) ≠ 0 := by
  unfold xtGL; norm_num

theorem singleClusterPoly_aff : (singleClusterPoly 2 1 1).eval 1 = 0 := by
  unfold singleClusterPoly; simp

theorem singleClusterPoly_neg : (singleClusterPoly 2 1 1).eval 0 ≠ 0 := by
  unfold singleClusterPoly; simp

theorem sc2SingleClusterQ0_aff : sc2SingleClusterQ0 2 0 (1 / 2) = 3 / 2 := by
  unfold sc2SingleClusterQ0; norm_num

theorem sc2SingleClusterQ0_neg : sc2SingleClusterQ0 2 0 (1 / 2) ≠ 0 := by
  unfold sc2SingleClusterQ0; norm_num

theorem sc2SingleClusterQp0_aff : sc2SingleClusterQp0 2 0 (1 / 2) = 1 := by
  unfold sc2SingleClusterQp0 sc2SingleClusterQ0; norm_num

theorem sc2SingleClusterQp0_neg : sc2SingleClusterQp0 2 0 (1 / 2) ≠ 0 := by
  unfold sc2SingleClusterQp0 sc2SingleClusterQ0; norm_num

theorem sc2SingleClusterE1_aff : sc2SingleClusterE1 2 0 (1 / 2) = -3 / 2 := by
  unfold sc2SingleClusterE1; norm_num

theorem sc2SingleClusterE1_neg : sc2SingleClusterE1 2 0 (1 / 2) ≠ 0 := by
  unfold sc2SingleClusterE1; norm_num

theorem sc2SingleClusterMargin_aff : sc2SingleClusterMargin 2 0 (1 / 2) = -5 / 2 := by
  unfold sc2SingleClusterMargin
  rw [sc2SingleClusterQ0_aff, sc2SingleClusterQp0_aff, sc2SingleClusterE1_aff]
  norm_num

theorem sc2SingleClusterMargin_neg : sc2SingleClusterMargin 2 0 (1 / 2) ≠ 0 := by
  unfold sc2SingleClusterMargin
  rw [sc2SingleClusterQ0_aff, sc2SingleClusterQp0_aff, sc2SingleClusterE1_aff]
  norm_num

theorem borceaOddOmega_aff : (borceaOddOmega 0).re = 0 := by
  unfold borceaOddOmega; simp

theorem borceaOddOmega_neg : borceaOddOmega 0 ≠ 0 := by
  intro h
  have him : (borceaOddOmega 0).im = 0 := by rw [h]; simp
  unfold borceaOddOmega at him
  dsimp only at him
  have h4 : ((4 : ℕ) : ℝ) - (0 : ℝ) ^ 2 = 4 := by norm_num
  rw [h4] at him
  have hpos : 0 < Real.sqrt 4 / ((2 : ℕ) : ℝ) :=
    div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

theorem borceaEvenOmega_aff : (borceaEvenOmega 1).re = 0 := by
  unfold borceaEvenOmega; simp

theorem borceaEvenOmega_neg : borceaEvenOmega 1 ≠ 0 := by
  intro h
  have him : (borceaEvenOmega 1).im = 0 := by rw [h]; simp
  unfold borceaEvenOmega at him
  dsimp only at him
  have h4 : ((4 : ℕ) : ℝ) - (1 - (1 : ℝ)) ^ 2 = 4 := by norm_num
  rw [h4] at him
  have hpos : 0 < Real.sqrt 4 / ((2 : ℕ) : ℝ) :=
    div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

theorem borceaCapRoots_aff : borceaCapRoots 3 0 ⟨0, by omega⟩ = 0 := by
  unfold borceaCapRoots; simp

theorem borceaCapRoots_neg : borceaCapRoots 3 1 ⟨0, by omega⟩ ≠ 0 := by
  unfold borceaCapRoots; simp

/-! ## Part 2: Hypothesis-Satisfiability Witnesses for All 38 Compared Theorems with Binders -/

theorem gauss_lucas_unit_disk_nonvacuous :
    ∃ (p : Polynomial ℂ) (n : ℕ) (a : ℝ) (_ : HasUnitDiskRoots p n a)
      (w : ℂ) (_ : p.derivative.IsRoot w), True :=
  ⟨(X - C (0 : ℂ)) * X, 2, 0, x_sq_hasUnitDiskRoots, 0,
    by simp [Polynomial.IsRoot, Polynomial.derivative_mul], trivial⟩

theorem satisfiesSendovGap_zero_nonvacuous :
    ∃ (p : Polynomial ℂ) (n : ℕ) (_ : HasUnitDiskRoots p n 0), True :=
  ⟨(X - C (0 : ℂ)) * X, 2, x_sq_hasUnitDiskRoots, trivial⟩

theorem satisfiesSendovGap_one_nonvacuous :
    ∃ (p : Polynomial ℂ) (n : ℕ) (_ : HasUnitDiskRoots p n 1), True :=
  ⟨(X - C (1 : ℂ)) * (X + C (1 : ℂ)), 2, x_sq_sub_one_hasUnitDiskRoots, trivial⟩

theorem cubic_sendov_gap_one_third_nonvacuous :
    ∃ (p : Polynomial ℂ) (a : ℝ) (_ : HasUnitDiskRoots p 3 a), True := by
  obtain ⟨p, hp⟩ := exists_hasUnitDiskRoots (n := 3) (by norm_num) le_rfl (by norm_num)
  exact ⟨p, 0, hp, trivial⟩

theorem cubic_sendov_gap_le_one_third_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 3 c), True :=
  ⟨1 / 3, cubic_sendov_gap_one_third, trivial⟩

theorem quartic_sendov_gap_one_sixth_nonvacuous :
    ∃ (p : Polynomial ℂ) (a : ℝ) (_ : HasUnitDiskRoots p 4 a), True := by
  obtain ⟨p, hp⟩ := exists_hasUnitDiskRoots (n := 4) (by norm_num) le_rfl (by norm_num)
  exact ⟨p, 0, hp, trivial⟩

theorem quartic_sendov_gap_31_100_nonvacuous :
    ∃ (p : Polynomial ℂ) (a : ℝ) (_ : HasUnitDiskRoots p 4 a), True :=
  quartic_sendov_gap_one_sixth_nonvacuous

theorem miller_upper_n4_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 4 c), True :=
  ⟨31 / 100, quartic_sendov_gap_31_100, trivial⟩

theorem miller_upper_n5_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 5 c), True :=
  ⟨-(2 * (5 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem miller_upper_n6_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 6 c), True :=
  ⟨-(2 * (6 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem miller_upper_n8_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 8 c), True :=
  ⟨-(2 * (8 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem miller_upper_n11_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 11 c), True :=
  ⟨-(2 * (11 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem miller_upper_n12_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 12 c), True :=
  ⟨-(2 * (12 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem miller_upper_n15_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 15 c), True :=
  ⟨-(2 * (15 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem miller_upper_n20_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 20 c), True :=
  ⟨-(2 * (20 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem miller_upper_n25_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 25 c), True :=
  ⟨-(2 * (25 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem miller_upper_n30_nonvacuous :
    ∃ (c : ℝ) (_ : IsValidSendovGapConst 30 c), True :=
  ⟨-(2 * (30 : ℝ)), isValidSendovGapConst_neg_two_mul (by norm_num), trivial⟩

theorem center_window_inv_n_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (p : Polynomial ℂ) (a : ℝ)
      (_ : HasUnitDiskRoots p n a) (_ : a ≤ 1 / (n : ℝ)), True :=
  ⟨2, le_rfl, (X - C (0 : ℂ)) * X, 0, x_sq_hasUnitDiskRoots, by norm_num, trivial⟩

theorem center_window_log_nonvacuous :
    ∃ (n k : ℕ) (_ : 6 ≤ n) (_ : 1 ≤ k) (_ : 2 * 3 ^ k ≤ n)
      (p : Polynomial ℂ) (a : ℝ) (_ : HasUnitDiskRoots p n a)
      (_ : a ≤ (k : ℝ) / (2 * (n : ℝ))), True := by
  obtain ⟨p, hp⟩ := exists_hasUnitDiskRoots (n := 6) (by norm_num) le_rfl (by norm_num)
  exact ⟨6, 1, le_rfl, le_rfl, by norm_num, p, 0, hp, by norm_num, trivial⟩

theorem center_window_nat_log_nonvacuous :
    ∃ (n : ℕ) (_ : 6 ≤ n) (p : Polynomial ℂ) (a : ℝ)
      (_ : HasUnitDiskRoots p n a)
      (_ : a ≤ (Nat.log 3 (n / 2) : ℝ) / (2 * (n : ℝ))), True := by
  obtain ⟨p, hp⟩ := exists_hasUnitDiskRoots (n := 6) (by norm_num) le_rfl (by norm_num)
  exact ⟨6, le_rfl, p, 0, hp, by positivity, trivial⟩

theorem twoChannelBdryThreshold_lt_three_over_two_n_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem polar_strictly_implies_gt_xtGL_nonvacuous :
    ∃ (m : ℕ) (a R xt : ℝ) (_ : 1 ≤ m) (_ : 0 < a) (_ : a < 1) (_ : 0 < R)
      (_ : -1 ≤ xtGL a R) (_ : -1 ≤ xt)
      (_ : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2)), True := by
  refine ⟨2, 1 / 2, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [xtGL_aff], by norm_num, ?_, trivial⟩
  have hpow : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [hpow]
  have hint : ∫ t in (0 : ℝ)..1, (polarQuad (1 / 2) (1 / 2) 1 t) ^ (1 : ℝ) = 7 / 4 := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (polarQuad (1 / 2) (1 / 2) 1 t) ^ (1 : ℝ) = 1 / 4 + 3 / 2 * t + 9 / 4 * t ^ 2 := by
      intro t _
      rw [Real.rpow_one]
      unfold polarQuad
      ring
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t => 1 / 4 * t + 3 / 4 * t ^ 2 + 3 / 4 * t ^ 3
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (1 / 4 + 3 / 2 * t + 9 / 4 * t ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 1 / 4 * x) (1 / 4) t :=
        ((hasDerivAt_id t).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => 3 / 4 * x ^ 2) (3 / 2 * t) t :=
        (((hasDerivAt_id t).pow 2).const_mul (3 / 4 : ℝ)).congr_deriv (by
          dsimp only [id]; push_cast; ring)
      have h3 : HasDerivAt (fun x : ℝ => 3 / 4 * x ^ 3) (9 / 4 * t ^ 2) t :=
        (((hasDerivAt_id t).pow 3).const_mul (3 / 4 : ℝ)).congr_deriv (by
          dsimp only [id]; push_cast; ring)
      exact (h1.fun_add h2).fun_add h3
    have hint_c : IntervalIntegrable (fun t : ℝ => 1 / 4 + 3 / 2 * t + 9 / 4 * t ^ 2)
        volume 0 1 := by
      exact ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_c]
    dsimp only [F]
    norm_num
  linarith

theorem sc2SingleClusterMargin_tendsto_slope_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n) (c : ℝ) (_ : c < 1 / 2), True :=
  ⟨4, le_rfl, 0, by norm_num, trivial⟩

theorem sc2_single_cluster_eliminates_below_one_third_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n) (c : ℝ) (_ : c < 1 / 3), True :=
  ⟨4, le_rfl, 0, by norm_num, trivial⟩

theorem borcea_two_variance_cannot_exceed_inv_n_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (c : ℝ) (_ : 1 / (n : ℝ) < c), True :=
  ⟨3, le_rfl, 1, by norm_num, trivial⟩

theorem polar_channel_P_R_nonvacuous :
    ∃ (p : Polynomial ℂ) (m : ℕ) (a R : ℝ) (z w : Fin m → ℂ)
      (_ : 1 ≤ m) (_ : 0 < a) (_ : a < 1) (_ : 0 < R)
      (_ : p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)))
      (_ : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
      (_ : ∀ k, ‖z k‖ ≤ 1) (_ : ∀ j, R ≤ ‖w j - (a : ℂ)‖), True := by
  let a : ℝ := 1 / 2
  let R : ℝ := 1 / 4
  let z : Fin 1 → ℂ := fun _ => 0
  let w : Fin 1 → ℂ := fun _ => ((1 / 4 : ℝ) : ℂ)
  let p : Polynomial ℂ := (X - C (a : ℂ)) * ∏ k : Fin 1, (X - C (z k))
  refine ⟨p, 1, a, R, z, w, le_rfl, by norm_num [a], by norm_num [a], by norm_num [R],
    rfl, ?_, ?_, ?_, trivial⟩
  · have hval : ((1 / 2 : ℝ) : ℂ) = 2 * ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    have hC := congrArg Polynomial.C hval
    simp only [map_mul, map_ofNat] at hC
    dsimp only [p, a, z, w]
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one]
    simp only [map_zero, sub_zero]
    have h2 : C (((1 + 1 : ℕ) : ℂ)) = (2 : Polynomial ℂ) := by
      rw [show (((1 + 1 : ℕ) : ℂ)) = 2 by norm_num]
      exact map_ofNat C 2
    rw [h2, hC]
    ring
  · intro _k; simp [z]
  · intro _j
    dsimp only [w, a, R]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num

theorem origin_channel_exact_nonvacuous :
    ∃ (p : Polynomial ℂ) (m : ℕ) (a R : ℝ) (z w : Fin m → ℂ)
      (_ : 2 ≤ m) (_ : 0 < a) (_ : a < R) (_ : R ≤ 1)
      (_ : p = (X - C (a : ℂ)) * ∏ k : Fin m, (X - C (z k)))
      (_ : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
      (_ : ∀ k, ‖z k‖ ≤ 1) (_ : ∀ j, R ≤ ‖w j - (a : ℂ)‖), True := by
  let a : ℝ := 1 / 4
  let R : ℝ := 5 / 12
  let z : Fin 2 → ℂ := fun _ => -1
  let w : Fin 2 → ℂ := fun j => if j.val = 0 then (-1 : ℂ) else ((-(1 / 6 : ℝ) : ℝ) : ℂ)
  let p : Polynomial ℂ := (X - C (a : ℂ)) * ∏ k : Fin 2, (X - C (z k))
  refine ⟨p, 2, a, R, z, w, le_rfl, by norm_num [a], by norm_num [a, R], by norm_num [R],
    rfl, ?_, ?_, ?_, trivial⟩
  · have hval : (1 : ℂ) - 2 * ((1 / 4 : ℝ) : ℂ) = -(3 * ((-(1 / 6 : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    have hC := congrArg Polynomial.C hval
    simp only [map_sub, map_one, map_mul, map_neg, map_ofNat] at hC
    dsimp only [p, a, z, w]
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one]
    simp only [map_neg, map_one]
    have h3 : C (((2 + 1 : ℕ) : ℂ)) = (3 : Polynomial ℂ) := by
      rw [show (((2 + 1 : ℕ) : ℂ)) = 3 by norm_num]
      exact map_ofNat C 3
    rw [h3]
    linear_combination (X + 1) * hC
  · intro _k; simp [z]
  · intro j
    fin_cases j
    · dsimp only [w, a, R]
      simp only [↓reduceIte]
      rw [show (-1 : ℂ) - ((1 / 4 : ℝ) : ℂ) = (((-1 : ℝ) - 1 / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · dsimp only [w, a, R]
      simp only [one_ne_zero, ↓reduceIte]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      norm_num

theorem origin_channel_tangent_elim_nonvacuous :
    ∃ (A B xt yt P cJ : ℝ) (_ : xt ^ 2 + yt ^ 2 ≤ 1) (_ : 0 ≤ P) (_ : P ≤ 1)
      (_ : 0 ≤ A) (_ : 0 ≤ B) (_ : 0 < A - B) (_ : 0 ≤ cJ) (_ : 2 * cJ ≤ A - B), True :=
  ⟨2, 1, 0, 0, 1, 0, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, le_rfl, by norm_num, trivial⟩

theorem cohn_SC2_general_nonvacuous :
    ∃ (m : ℕ) (z : Fin m → ℂ) (_ : ∀ j, ‖z j‖ ≤ 1), True :=
  ⟨1, fun _ => 0, fun _ => by simp, trivial⟩

theorem quartic_golden_identity_nonvacuous :
    ∃ (p : Polynomial ℂ) (a R : ℝ) (z w : Fin 3 → ℂ) (_ : 0 < R)
      (_ : p = (X - C (a : ℂ)) * ∏ k : Fin 3, (X - C (z k)))
      (_ : p.derivative = C (4 : ℂ) * ∏ j : Fin 3, (X - C (w j)))
      (_ : ∀ k, ‖z k‖ ≤ 1) (_ : ∀ j, R ≤ ‖w j - (a : ℂ)‖), True := by
  let a : ℝ := 1
  let R : ℝ := 1 / 4
  let z : Fin 3 → ℂ := fun _ => 0
  let w : Fin 3 → ℂ := fun j => if j.val = 2 then ((3 / 4 : ℝ) : ℂ) else 0
  let p : Polynomial ℂ := (X - C (a : ℂ)) * ∏ k : Fin 3, (X - C (z k))
  refine ⟨p, a, R, z, w, by norm_num [R], rfl, ?_, ?_, ?_, trivial⟩
  · have hval : (3 : ℂ) = 4 * ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    have hC := congrArg Polynomial.C hval
    simp only [map_mul, map_ofNat] at hC
    dsimp only [p, a, z, w]
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have hw0 : (0 : Fin 3).val ≠ 2 := by decide
    have hw1 : (1 : Fin 3).val ≠ 2 := by decide
    have hw2 : (2 : Fin 3).val = 2 := rfl
    simp only [hw0, hw1, hw2, ↓reduceIte]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one]
    simp only [Complex.ofReal_one, map_zero, map_one, sub_zero]
    have h4 : C (4 : ℂ) = (4 : Polynomial ℂ) := map_ofNat C 4
    rw [h4]
    linear_combination -(X ^ 2) * hC
  · intro _k; simp [z]
  · intro j
    fin_cases j
    · dsimp only [w, a, R]
      have hw0 : (0 : Fin 3).val ≠ 2 := by decide
      simp only [hw0, ↓reduceIte, zero_sub, norm_neg, Complex.ofReal_one, norm_one]
      norm_num
    · dsimp only [w, a, R]
      have hw1 : (1 : Fin 3).val ≠ 2 := by decide
      simp only [hw1, ↓reduceIte, zero_sub, norm_neg, Complex.ofReal_one, norm_one]
      norm_num
    · dsimp only [w, a, R]
      have hw2 : (2 : Fin 3).val = 2 := rfl
      simp only [hw2, ↓reduceIte]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      norm_num

theorem quartic_polar_secant_majorant_nonvacuous :
    ∃ (a R xt : ℝ) (_ : 0 < a) (_ : a < 1) (_ : 0 < R) (_ : -1 ≤ xt) (_ : xt ≤ 1)
      (_ : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((3 : ℝ) / 2)), True := by
  refine ⟨1 / 2, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_, trivial⟩
  have hint : ∫ t in (0 : ℝ)..1, (polarQuad (1 / 2) (1 / 2) 1 t) ^ ((3 : ℝ) / 2) = 255 / 96 := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (polarQuad (1 / 2) (1 / 2) 1 t) ^ ((3 : ℝ) / 2) = (1 / 2 + 3 / 2 * t) ^ (3 : ℕ) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hbase_nn : 0 ≤ 1 / 2 + 3 / 2 * t := by linarith [ht.1]
      have hquad : polarQuad (1 / 2) (1 / 2) 1 t = (1 / 2 + 3 / 2 * t) ^ (2 : ℕ) := by
        unfold polarQuad; ring
      rw [hquad, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_nn]
      have hexp : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t => (1 / 2 + 3 / 2 * t) ^ (4 : ℕ) / 6
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 / 2 + 3 / 2 * t) ^ (3 : ℕ)) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => 1 / 2 + 3 / 2 * x) (3 / 2) t :=
        (((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).const_add (1 / 2 : ℝ)).congr_deriv (by ring)
      exact ((hlin.pow 4).div_const 6).congr_deriv (by push_cast; ring)
    have hint_c : IntervalIntegrable (fun t : ℝ => (1 / 2 + 3 / 2 * t) ^ (3 : ℕ)) volume 0 1 := by
      exact ((continuous_const.add (continuous_const.mul continuous_id)).pow 3).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_c]
    dsimp only [F]
    norm_num
  linarith

theorem schurCohn_step_open_disk_nonvacuous :
    ∃ (d : ℕ) (p q : Polynomial ℂ) (_ : 1 ≤ d) (_ : p.natDegree ≤ d)
      (_ : ‖p.coeff 0‖ < ‖p.coeff d‖)
      (_ : X * q = C (conj (p.coeff d)) * p - C (p.coeff 0) * polyRev d p)
      (_ : ∀ z : ℂ, q.eval z = 0 → ‖z‖ < 1) (z : ℂ) (_ : p.eval z = 0), True := by
  refine ⟨1, X, 1, le_rfl, by simp, by simp, by simp, by simp, 0, by simp, trivial⟩

theorem xiOrig_lt_xiPol_iff_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (c : ℝ), True :=
  ⟨3, le_rfl, 0, trivial⟩

theorem borcea_two_variance_implies_inv_n_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n)
      (_ : ∀ (p : Polynomial ℂ) (a : ℝ), HasUnitDiskRoots p n a →
        ∀ (z : Fin n → ℂ), p = ∏ k : Fin n, (X - C (z k)) →
          ∃ ζ : ℂ, p.derivative.IsRoot ζ ∧ ‖ζ - (a : ℂ)‖ ^ 2 ≤ rootTwoVarianceSq z)
      (p : Polynomial ℂ) (a : ℝ) (_ : HasUnitDiskRoots p n a), True := by
  refine ⟨2, le_rfl, ?_, (X - C (0 : ℂ)) * X, 0, x_sq_hasUnitDiskRoots, trivial⟩
  intro p a hp z hp_fac
  have hp_eq : p = (X - C (z 0)) * (X - C (z 1)) := by
    simpa [Fin.prod_univ_two] using hp_fac
  let ζ : ℂ := ((1 / 2 : ℝ) : ℂ) * (z 0 + z 1)
  refine ⟨ζ, ?_, ?_⟩
  · simp only [Polynomial.IsRoot, hp_eq, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    dsimp only [ζ]
    push_cast
    ring
  · have ha_root : (a : ℂ) = z 0 ∨ (a : ℂ) = z 1 := by
      have h := hp.2.2.2.2.2.1
      simp only [Polynomial.IsRoot, hp_eq, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at h
      exact h
    have hcent : rootCentroid z = ζ := by
      unfold rootCentroid
      rw [Fin.sum_univ_two]
      dsimp only [ζ]
      push_cast
      ring
    have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hvar : rootTwoVarianceSq z = (1 / 4 : ℝ) * ‖z 0 - z 1‖ ^ 2 := by
      unfold rootTwoVarianceSq
      rw [hcent, Fin.sum_univ_two, hnorm (z 0), hnorm (z 1), hnorm ζ, hnorm (z 0 - z 1)]
      dsimp only [ζ]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      push_cast
      ring
    have hdist : ‖ζ - (a : ℂ)‖ ^ 2 = (1 / 4 : ℝ) * ‖z 0 - z 1‖ ^ 2 := by
      rcases ha_root with ha0 | ha1
      · rw [ha0, hnorm (ζ - z 0), hnorm (z 0 - z 1)]
        dsimp only [ζ]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
        ring
      · rw [ha1, hnorm (ζ - z 1), hnorm (z 0 - z 1)]
        dsimp only [ζ]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
        ring
    linarith

theorem isValidSendovGapConst_iff_le_sendovGapConst_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem quartic_scalar_polar_sharp_one_sixth_nonvacuous :
    ∃ (c : ℝ) (_ : 1 / 6 < c), True :=
  ⟨1, by norm_num, trivial⟩

theorem two_channel_boundary_feasible_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n) (c : ℝ) (_ : twoChannelBdryThreshold n < c) (_ : c ≤ 1), True :=
  ⟨4, le_rfl, 1, by rw [twoChannelBdryThreshold_at_4]; norm_num, le_rfl, trivial⟩

theorem quarter_window_third_inv_n_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (a : ℝ) (_ : 0 ≤ a) (_ : a ≤ 1 / (2 * (n : ℝ))), True :=
  ⟨3, le_rfl, 0, le_rfl, by norm_num, trivial⟩

end SendovGap.Sanity
