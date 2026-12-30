/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.EReal.Basic
public import SendovGap.Basic
public import SendovGap.BoundaryAndWindows

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith

/-!
# SendovGap.Supporting

Pure-kernel Lean 4 formalizations closing the remaining written supporting propositions:
- `C14` (Lemma 2.1): exact equivalence between `IsValidSendovGapConst n c` and
  `(c : EReal) ≤ sendovGapConst n` via `nearestCritDist` and `sendovRadius`
- `C22` (Proposition 2.5): sharpness of the degree-4 scalar polar bound `J_3` at `c = 1 / 6`
- `C26` (Proposition 4.2): all-degree (`n ≥ 4`, `twoChannelBdryThreshold n < c ≤ 1`)
  constructive boundary feasibility of the scalar two-channel relaxation (`|Jt| = |μ| = 1`,
  combining the polar integral inequality with the scalar origin relaxation)
- `C29` (Proposition 4.5): all-degree (`n ≥ 3`) quarter-window bound
  `r_n(a) ≤ 1 - 1 / (3 n) < 1 - 1 / (4 n)` on `a ∈ [0, 1 / (2 n)]`.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate
open Polynomial Complex MeasureTheory

namespace SendovGap

/-! ## `C14` (Lemma 2.1): Admissible Constants Characterization -/

/-- For every `p ∈ S_n(a)` (`n ≥ 2`), `nearestCritDist p a ≤ R` holds iff `SatisfiesSendovGap p a R`. -/
theorem nearestCritDist_le_iff {p : Polynomial ℂ} {n : ℕ} {a R : ℝ}
    (hp : HasUnitDiskRoots p n a) :
    nearestCritDist p a ≤ R ↔ SatisfiesSendovGap p a R := by
  have hn2 : 2 ≤ n := hp.2.2.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨_, w, _, hp'_fac, _, _, _, _⟩ := exists_roots_and_crit_tuples hm hp
  have hroot : ∀ ζ : ℂ, p.derivative.IsRoot ζ ↔ ∃ j : Fin m, ζ = w j := by
    intro ζ
    rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hm1 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [mul_eq_zero, hm1, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin m => ‖w j - (a : ℂ)‖) hne_fin
  have hmin : nearestCritDist p a = ‖w j₀ - (a : ℂ)‖ := by
    unfold nearestCritDist
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨w j₀, (hroot (w j₀)).mpr ⟨j₀, rfl⟩, rfl⟩
      rintro r ⟨ζ, _, rfl⟩
      exact norm_nonneg _
    · refine le_csInf ⟨‖w j₀ - (a : ℂ)‖, w j₀, (hroot (w j₀)).mpr ⟨j₀, rfl⟩, rfl⟩ ?_
      rintro r ⟨ζ, hζ, rfl⟩
      obtain ⟨j, rfl⟩ := (hroot ζ).mp hζ
      exact hj₀ j (Finset.mem_univ j)
  constructor
  · intro hle
    exact ⟨w j₀, (hroot (w j₀)).mpr ⟨j₀, rfl⟩, hmin ▸ hle⟩
  · rintro ⟨ζ, hζ, hle⟩
    obtain ⟨j, rfl⟩ := (hroot ζ).mp hζ
    rw [hmin]
    exact le_trans (hj₀ j (Finset.mem_univ j)) hle

/-- The class `S_n(a)` is nonempty for every `n ≥ 2` and `a ∈ [0, 1]`. -/
theorem exists_hasUnitDiskRoots {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ p : Polynomial ℂ, HasUnitDiskRoots p n a := by
  refine ⟨(X - C (a : ℂ)) * X ^ (n - 1), ?_, ?_, hn, ha0, ha1, ?_, ?_⟩
  · exact (Polynomial.monic_X_sub_C (a : ℂ)).mul (Polynomial.monic_X_pow (n - 1))
  · rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]
    omega
  · simp [Polynomial.IsRoot]
  · intro z hz
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, mul_eq_zero, sub_eq_zero,
      pow_eq_zero_iff (by omega : n - 1 ≠ 0)] at hz
    rcases hz with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
      exact ha1
    · simp

/-- For every `n ≥ 2` and `a ∈ [0, 1]`, `sendovRadius n a ≤ R` iff every `p ∈ S_n(a)` satisfies
`SatisfiesSendovGap p a R`. -/
theorem sendovRadius_le_iff {n : ℕ} (hn : 2 ≤ n) {a R : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    sendovRadius n a ≤ R ↔ ∀ p : Polynomial ℂ, HasUnitDiskRoots p n a → SatisfiesSendovGap p a R := by
  let T : Set ℝ := { r : ℝ | ∃ p : Polynomial ℂ, HasUnitDiskRoots p n a ∧ r = nearestCritDist p a }
  have hT_ne : T.Nonempty := by
    obtain ⟨p, hp⟩ := exists_hasUnitDiskRoots hn ha0 ha1
    exact ⟨nearestCritDist p a, p, hp, rfl⟩
  have hT_bdd : BddAbove T := by
    refine ⟨2, ?_⟩
    rintro r ⟨p, hp, rfl⟩
    refine (nearestCritDist_le_iff hp).mpr ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨_, w, _, hp'_fac, _, _, _, _⟩ := exists_roots_and_crit_tuples (by omega : 1 ≤ m) hp
    let j₀ : Fin m := ⟨0, by omega⟩
    have hw₀ : p.derivative.IsRoot (w j₀) := by
      rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp))
    have hgl : ‖w j₀‖ ≤ 1 := gauss_lucas_unit_disk hp hw₀
    refine ⟨w j₀, hw₀, ?_⟩
    calc ‖w j₀ - (a : ℂ)‖ ≤ ‖w j₀‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
        linarith
      _ = 2 := by norm_num
  change sSup T ≤ R ↔ _
  constructor
  · intro hle p hp
    exact (nearestCritDist_le_iff hp).mp (le_trans (le_csSup hT_bdd ⟨p, hp, rfl⟩) hle)
  · intro hall
    refine csSup_le hT_ne ?_
    rintro r ⟨p, hp, rfl⟩
    exact (nearestCritDist_le_iff hp).mpr (hall p hp)

/-- Lemma 2.1 (`C14`): for `n ≥ 2` (allowing `c_n = ⊥` in `EReal`), a real `c` is admissible
for degree `n` iff `(c : EReal) ≤ sendovGapConst n`; any upper bound on all admissible constants
bounds `sendovGapConst n`; and if the admissible constants are nonempty, their real supremum
equals `sendovGapConst n`. -/
theorem isValidSendovGapConst_iff_le_sendovGapConst {n : ℕ} (hn : 2 ≤ n) :
    (∀ c : ℝ, IsValidSendovGapConst n c ↔ (c : EReal) ≤ sendovGapConst n) ∧
    (∀ U : ℝ, (∀ c : ℝ, IsValidSendovGapConst n c → c ≤ U) → sendovGapConst n ≤ (U : EReal)) ∧
    (({ c : ℝ | IsValidSendovGapConst n c }).Nonempty →
      ((sSup { c : ℝ | IsValidSendovGapConst n c } : ℝ) : EReal) = sendovGapConst n) := by
  have hpart1 : ∀ c : ℝ, IsValidSendovGapConst n c ↔ (c : EReal) ≤ sendovGapConst n := by
    intro c
    constructor
    · intro hc
      refine le_sInf ?_
      rintro x ⟨a, ha0, ha1, rfl⟩
      rw [EReal.coe_le_coe_iff, le_div_iff₀ (mul_pos ha0 (sub_pos.mpr ha1))]
      have hr : sendovRadius n a ≤ 1 - c * a * (1 - a) :=
        (sendovRadius_le_iff hn ha0.le ha1.le).mpr (fun p hp => hc p a hp)
      linarith
    · intro hle p a hp
      have ha0 : 0 ≤ a := hp.2.2.2.1
      have ha1 : a ≤ 1 := hp.2.2.2.2.1
      rcases eq_or_lt_of_le ha0 with rfl | ha0'
      · simpa using satisfiesSendovGap_zero hp
      rcases eq_or_lt_of_le ha1 with rfl | ha1'
      · simpa using satisfiesSendovGap_one hp
      have hx : (c : EReal) ≤ (((1 - sendovRadius n a) / (a * (1 - a)) : ℝ) : EReal) :=
        le_trans hle (sInf_le ⟨a, ha0', ha1', rfl⟩)
      rw [EReal.coe_le_coe_iff, le_div_iff₀ (mul_pos ha0' (sub_pos.mpr ha1'))] at hx
      exact (sendovRadius_le_iff hn ha0 ha1).mp (by linarith) p hp
  have htop : sendovGapConst n ≠ ⊤ := by
    intro h
    have hle : sendovGapConst n ≤
        (((1 - sendovRadius n (1 / 2)) / ((1 / 2) * (1 - 1 / 2)) : ℝ) : EReal) :=
      sInf_le ⟨1 / 2, by norm_num, by norm_num, rfl⟩
    rw [h] at hle
    have heq := top_le_iff.mp hle
    simp at heq
  refine ⟨hpart1, ?_, ?_⟩
  · intro U hU
    cases hx : sendovGapConst n with
    | bot => exact bot_le
    | top => exact absurd hx htop
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      exact hU r ((hpart1 r).mpr hx.symm.le)
  · rintro ⟨c₁, hc₁⟩
    cases hx : sendovGapConst n with
    | bot =>
      have hle := (hpart1 c₁).mp hc₁
      rw [hx] at hle
      exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot c₁)
    | top => exact absurd hx htop
    | coe r =>
      have hmem : r ∈ { c : ℝ | IsValidSendovGapConst n c } := (hpart1 r).mpr hx.symm.le
      have hub : ∀ c ∈ { c : ℝ | IsValidSendovGapConst n c }, c ≤ r := fun c hc =>
        EReal.coe_le_coe_iff.mp (hx ▸ (hpart1 c).mp hc)
      have hs : sSup { c : ℝ | IsValidSendovGapConst n c } = r :=
        le_antisymm (csSup_le ⟨r, hmem⟩ hub) (le_csSup ⟨r, hub⟩ hmem)
      rw [hs]

/-! ## `C22` (Proposition 2.5): Limit of the Degree-4 Scalar Polar Method `J_3` at `1 / 6` -/

/-- Proposition 2.5 (`C22`): for every `c > 1 / 6` there exists `a₀ < 1` such that
`1 < quarticScalarPolarJ3 a (1 - c * a * (1 - a))` for all `a ∈ (a₀, 1)`. -/
theorem quartic_scalar_polar_sharp_one_sixth {c : ℝ} (hc : 1 / 6 < c) :
    ∃ a₀ < (1 : ℝ), ∀ a ∈ Set.Ioo a₀ 1,
      1 < quarticScalarPolarJ3 a (1 - c * a * (1 - a)) := by
  let q : ℝ → ℝ := fun ε =>
    -4 * (6 * c ^ 2 + c + 1)
    + 2 * (6 * c ^ 3 + 27 * c ^ 2 - 6 * c + 1) * ε
    - 2 * (24 * c ^ 3 + 12 * c ^ 2 + 2 * c - 1) * ε ^ 2
    + (76 * c ^ 3 - 24 * c ^ 2 + 12 * c - 1) * ε ^ 3
    - 4 * c * (15 * c ^ 2 - 6 * c + 1) * ε ^ 4
    + 6 * c ^ 2 * (4 * c - 1) * ε ^ 5
    - 4 * c ^ 3 * ε ^ 6
  let g : ℝ → ℝ := fun ε => 2 * (6 * c - 1) + ε * q ε
  have hcont : Continuous g := by
    dsimp only [g, q]
    fun_prop
  have hg0 : g 0 = 2 * (6 * c - 1) := by simp [g]
  have hpos : 0 < 2 * (6 * c - 1) := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (2 * (6 * c - 1)) hpos
  let η : ℝ := min δ (min (1 / 2) (1 / (2 * (|c| + 1))))
  have hη_pos : 0 < η := by
    refine lt_min hδ_pos (lt_min (by norm_num) ?_)
    positivity
  refine ⟨1 - η, by linarith, fun a ha => ?_⟩
  set ε : ℝ := 1 - a
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [ha.2]
  have hε_lt : ε < η := by dsimp only [ε]; linarith [ha.1]
  have hε_lt_δ : ε < δ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_half : ε < 1 / 2 :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt_c : ε < 1 / (2 * (|c| + 1)) :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have ha_pos : 0 < a := by linarith
  have ha_lt1 : a < 1 := ha.2
  have h1ma2_pos : 0 < 1 - a ^ 2 := by nlinarith
  set R : ℝ := 1 - c * a * (1 - a)
  have hR_pos : 0 < R := by
    have hca : |c * a * ε| ≤ |c| * ε := by
      rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hε_pos]
      have hca1 : |c| * a ≤ |c| := mul_le_of_le_one_right (abs_nonneg c) ha_lt1.le
      exact mul_le_mul_of_nonneg_right hca1 hε_pos.le
    have hmul : |c| * ε < 1 / 2 := by
      have hden_pos : 0 < 2 * (|c| + 1) := by positivity
      have h1 : ε * (2 * (|c| + 1)) < 1 := (lt_div_iff₀ hden_pos).mp hε_lt_c
      nlinarith [abs_nonneg c]
    have hle := le_abs_self (c * a * ε)
    dsimp only [R]
    change 0 < 1 - c * a * ε
    linarith
  have hdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε_lt_δ
  have hg_pos : 0 < g ε := by
    have h1 := hδ hdist
    rw [Real.dist_eq, hg0] at h1
    linarith [(abs_lt.mp h1).1]
  have hid : ((a * R + (1 - a ^ 2)) ^ 4 - (a * R) ^ 4) - 4 * R ^ 3 * (1 - a ^ 2) =
      (1 - a ^ 2) * ε ^ 2 * g ε := by
    have ha_eq : a = 1 - ε := by dsimp only [ε]; ring
    have hR_eq : R = 1 - c * (1 - ε) * ε := by dsimp only [R, ε]; ring
    rw [ha_eq, hR_eq]
    dsimp only [g, q]
    ring
  have hden_pos : 0 < 4 * R ^ 3 * (1 - a ^ 2) := by positivity
  unfold quarticScalarPolarJ3
  change 1 < ((a * R + (1 - a ^ 2)) ^ 4 - (a * R) ^ 4) / (4 * R ^ 3 * (1 - a ^ 2))
  rw [one_lt_div hden_pos]
  have hrhs_pos : 0 < (1 - a ^ 2) * ε ^ 2 * g ε := by positivity
  linarith

/-! ## `C29` (Proposition 4.5): Quarter Window `r_n(a) ≤ 1 - 1 / (3 n) < 1 - 1 / (4 n)` -/

private theorem one_sub_mul_le_pow_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow_real hx0 hx1 k
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((k + 1 : ℕ) : ℝ) * x
        ≤ (1 - (k : ℝ) * x) * (1 - x) := by
          push_cast
          have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
          nlinarith
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (k + 1) := by rw [pow_succ]

/-- Proposition 4.5 (`C29`): for every `n ≥ 3` and `0 ≤ a ≤ 1 / (2 n)`,
`sendovRadius n a ≤ 1 - 1 / (3 n)` and in particular `sendovRadius n a < 1 - 1 / (4 n)`. -/
theorem quarter_window_third_inv_n {n : ℕ} (hn : 3 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha_hi : a ≤ 1 / (2 * (n : ℝ))) :
    sendovRadius n a ≤ 1 - 1 / (3 * (n : ℝ)) ∧
      sendovRadius n a < 1 - 1 / (4 * (n : ℝ)) := by
  have hN_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_lt1 : a < 1 := by
    have h1 : 1 / (2 * (n : ℝ)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have hgap : 1 - 1 / (3 * (n : ℝ)) < 1 - 1 / (4 * (n : ℝ)) := by
    have hlt : 1 / (4 * (n : ℝ)) < 1 / (3 * (n : ℝ)) :=
      div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
    linarith
  have hle_rad : sendovRadius n a ≤ 1 - 1 / (3 * (n : ℝ)) := by
    rw [sendovRadius_le_iff (by omega) ha0 ha_lt1.le]
    intro p hp
    set R₁ : ℝ := 1 - 1 / (3 * (n : ℝ))
    have hR₁_pos : 0 < R₁ := by
      have h1 : 1 / (3 * (n : ℝ)) ≤ 1 / 9 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      dsimp only [R₁]; linarith
    by_contra hno
    simp only [SatisfiesSendovGap, not_exists, not_and, not_le] at hno
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, _, _⟩ :=
      exists_roots_and_crit_tuples (by omega : 1 ≤ m) hp
    have hd : ∀ j : Fin m, R₁ ≤ ‖w j - (a : ℂ)‖ := by
      intro j
      have hw_root : p.derivative.IsRoot (w j) := by
        rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
      exact (hno (w j) hw_root).le
    rcases eq_or_lt_of_le ha0 with rfl | ha0'
    · -- Endpoint `a = 0`: `n * ∏ ‖w j‖ = ‖p'(0)‖ = ∏ ‖z k‖ ≤ 1`, whereas `n * R₁^m > 1`.
      let Q : Polynomial ℂ := ∏ k : Fin m, (X - C (z k))
      have hderiv0 : p.derivative.eval 0 = Q.eval 0 := by
        rw [hp_fac, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        simp [Q]
      have hQ0 : ‖Q.eval 0‖ ≤ 1 := by
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, zero_sub, norm_prod, norm_neg]
        exact Finset.prod_le_one₀ (fun k _ => norm_nonneg _) (fun k _ => hz_norm k)
      have hp'0 : ‖p.derivative.eval 0‖ = ((m + 1 : ℕ) : ℝ) * ∏ j : Fin m, ‖w j‖ := by
        rw [hp'_fac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          norm_mul, Complex.norm_natCast, norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        simp
      have hprod_ge : R₁ ^ m ≤ ∏ j : Fin m, ‖w j‖ := by
        have h1 : ∏ _j : Fin m, R₁ ≤ ∏ j : Fin m, ‖w j‖ :=
          Finset.prod_le_prod₀ (fun _ _ => hR₁_pos.le) (fun j _ => by
            simpa using hd j)
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
      have hprod_le : ((m + 1 : ℕ) : ℝ) * R₁ ^ m ≤ 1 := by
        have h2 : ((m + 1 : ℕ) : ℝ) * ∏ j : Fin m, ‖w j‖ ≤ 1 := by
          rw [← hp'0, hderiv0]; exact hQ0
        have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hx0 : (0 : ℝ) ≤ 1 / (3 * ((m + 1 : ℕ) : ℝ)) := by positivity
      have hx1 : 1 / (3 * ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hbern := one_sub_mul_le_pow_real hx0 hx1 m
      have hgt1 : 1 < ((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) * (1 / (3 * ((m + 1 : ℕ) : ℝ)))) := by
        have hNne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
        have heq : ((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) * (1 / (3 * ((m + 1 : ℕ) : ℝ)))) =
            (2 * ((m + 1 : ℕ) : ℝ) + 1) / 3 := by
          field_simp [hNne]
          push_cast
          ring
        rw [heq]
        linarith
      have hgt2 : 1 < ((m + 1 : ℕ) : ℝ) * R₁ ^ m := by
        have : ((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) * (1 / (3 * ((m + 1 : ℕ) : ℝ)))) ≤
            ((m + 1 : ℕ) : ℝ) * R₁ ^ m :=
          mul_le_mul_of_nonneg_left hbern hN_pos.le
        linarith
      linarith
    · -- Interior `0 < a ≤ 1 / (2 n)`: scalar polar bound gives `3 < n (1 - a^2) / R₁ < (1 + 1/n)^n < 3`.
      have hsc := polar_channel_scalar_bound (by omega : 1 ≤ m) ha0' ha_lt1 hR₁_pos
        hp_fac hp'_fac hz_norm hd
      set N : ℝ := ((m + 1 : ℕ) : ℝ)
      have haR_pos : 0 < (a * R₁) ^ (m + 1) := pow_pos (mul_pos ha0' hR₁_pos) (m + 1)
      have hRm1_pos : 0 < R₁ ^ (m + 1) := pow_pos hR₁_pos (m + 1)
      have hdiv_sc : N * (1 - a ^ 2) / R₁ < ((a * R₁ + (1 - a ^ 2)) / R₁) ^ (m + 1) := by
        have hstrict : N * R₁ ^ m * (1 - a ^ 2) < (a * R₁ + (1 - a ^ 2)) ^ (m + 1) := by
          dsimp only [N]; linarith
        rw [div_pow, lt_div_iff₀ hRm1_pos]
        have hlhs : N * (1 - a ^ 2) / R₁ * R₁ ^ (m + 1) = N * R₁ ^ m * (1 - a ^ 2) := by
          rw [pow_succ]; field_simp [hR₁_pos.ne']; ring
        linarith
      have hbase_le : (a * R₁ + (1 - a ^ 2)) / R₁ ≤ 1 + 1 / N := by
        rw [div_le_iff₀ hR₁_pos]
        have ha_le : a ≤ 1 / (2 * N) := ha_hi
        have hprod : 1 ≤ (1 + 1 / (2 * N)) * R₁ := by
          dsimp only [R₁]
          have hNne : N ≠ 0 := hN_pos.ne'
          have hid : (1 + 1 / (2 * N)) * (1 - 1 / (3 * N)) - 1 = (N - 1) / (6 * N ^ 2) := by
            field_simp [hNne]; ring
          have hnn : 0 ≤ (N - 1) / (6 * N ^ 2) := by
            exact div_nonneg (by linarith) (by positivity)
          linarith
        have hsplit : (1 + 1 / N) * R₁ = (1 / (2 * N)) * R₁ + (1 + 1 / (2 * N)) * R₁ := by ring
        nlinarith [sq_nonneg a]
      have hbase_nn : 0 ≤ (a * R₁ + (1 - a ^ 2)) / R₁ := by
        have : 0 < 1 - a ^ 2 := by nlinarith
        positivity
      have hpow_lt3 : ((a * R₁ + (1 - a ^ 2)) / R₁) ^ (m + 1) < 3 := by
        have h1 : ((a * R₁ + (1 - a ^ 2)) / R₁) ^ (m + 1) ≤ (1 + 1 / N) ^ (m + 1) :=
          pow_le_pow_left₀ hbase_nn hbase_le (m + 1)
        have h2 : (1 + 1 / N) ^ (m + 1) < 3 := one_add_inv_pow_lt_three (by omega : 1 ≤ m + 1)
        linarith
      have h3_lt : 3 < N * (1 - a ^ 2) / R₁ := by
        rw [lt_div_iff₀ hR₁_pos]
        have ha2_le : a ^ 2 ≤ 1 / (4 * N ^ 2) := by
          have h1 : a ^ 2 ≤ (1 / (2 * N)) ^ 2 := by nlinarith
          have h2 : (1 / (2 * N)) ^ 2 = 1 / (4 * N ^ 2) := by ring
          linarith
        have hNne : N ≠ 0 := hN_pos.ne'
        have hdiff : N * (1 - 1 / (4 * N ^ 2)) - 3 * R₁ =
            (4 * (N - 3) ^ 2 + 12 * (N - 3) + 3) / (4 * N) := by
          dsimp only [R₁]
          field_simp [hNne]
          ring
        have hpos_diff : 0 < (4 * (N - 3) ^ 2 + 12 * (N - 3) + 3) / (4 * N) := by
          refine div_pos ?_ (by linarith)
          nlinarith
        nlinarith
      linarith
  exact ⟨hle_rad, lt_of_le_of_lt hle_rad hgap⟩

/-! ## `C26` (Proposition 4.2): All-Degree Scalar Two-Channel Boundary Feasibility (`twoChannelBdryThreshold n < c ≤ 1`, `|Jt| = |μ| = 1`) -/

private theorem one_add_pow_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    ∀ n : ℕ,
      1 + (n : ℝ) * u + (n : ℝ) * ((n : ℝ) - 1) / 2 * u ^ 2 +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * u ^ 3 ≤ (1 + u) ^ n
  | 0 => by norm_num
  | k + 1 => by
    have ih := one_add_pow_ge_cubic hu k
    have h1u : 0 ≤ 1 + u := by linarith
    have hk_term : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * u ^ 4 := by
      rcases k with _ | _ | k
      · simp
      · simp
      · have hpos : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            (((k + 2 : ℕ) : ℝ) - 2) := by
          have heq : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (((k + 2 : ℕ) : ℝ) - 2) =
              ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k : ℝ) := by push_cast; ring
          rw [heq]; positivity
        positivity
    have hid : (1 + (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2 +
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * u ^ 3) * (1 + u) =
        (1 + ((k + 1 : ℕ) : ℝ) * u + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * u ^ 2 +
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / 6 * u ^ 3) +
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * u ^ 4 := by
      push_cast; ring
    calc 1 + ((k + 1 : ℕ) : ℝ) * u + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * u ^ 2 +
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / 6 * u ^ 3
        ≤ (1 + (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2 +
            (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * u ^ 3) * (1 + u) := by linarith
      _ ≤ (1 + u) ^ k * (1 + u) := mul_le_mul_of_nonneg_right ih h1u
      _ = (1 + u) ^ (k + 1) := by rw [pow_succ]

private theorem one_sub_pow_le_quartic {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ n : ℕ,
      (1 - ε) ^ n ≤ 1 - (n : ℝ) * ε + (n : ℝ) * ((n : ℝ) - 1) / 2 * ε ^ 2 -
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * ε ^ 3 +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 * ε ^ 4
  | 0 => by norm_num
  | k + 1 => by
    have ih := one_sub_pow_le_quartic hε0 hε1 k
    have h1e : 0 ≤ 1 - ε := by linarith
    have hk_term : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 * ε ^ 5 := by
      rcases k with _ | _ | _ | k
      · simp
      · simp
      · simp
      · have hpos : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) *
            (((k + 3 : ℕ) : ℝ) - 2) * (((k + 3 : ℕ) : ℝ) - 3) := by
          have heq : ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) *
              (((k + 3 : ℕ) : ℝ) - 2) * (((k + 3 : ℕ) : ℝ) - 3) =
              ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k : ℝ) := by push_cast; ring
          rw [heq]; positivity
        positivity
    have hid : (1 - (k : ℝ) * ε + (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 2 -
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * ε ^ 3 +
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 * ε ^ 4) * (1 - ε) =
        (1 - ((k + 1 : ℕ) : ℝ) * ε + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * ε ^ 2 -
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / 6 * ε ^ 3 +
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) *
            (((k + 1 : ℕ) : ℝ) - 3) / 24 * ε ^ 4) -
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 * ε ^ 5 := by
      push_cast; ring
    calc (1 - ε) ^ (k + 1) = (1 - ε) ^ k * (1 - ε) := by rw [pow_succ]
      _ ≤ (1 - (k : ℝ) * ε + (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 2 -
            (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * ε ^ 3 +
            (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 * ε ^ 4) * (1 - ε) :=
          mul_le_mul_of_nonneg_right ih h1e
      _ ≤ 1 - ((k + 1 : ℕ) : ℝ) * ε + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * ε ^ 2 -
            ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / 6 * ε ^ 3 +
            ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) *
              (((k + 1 : ℕ) : ℝ) - 3) / 24 * ε ^ 4 := by linarith

private theorem hasDerivAt_real_sqrt_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
  have h1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')
  have hfun : Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  have hderiv : (1 : ℝ) / (2 * Real.sqrt t) = (1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) - 1) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp
  rw [hderiv, hfun]
  exact h1

private theorem rpow_tangent_lower_bound {u h p : ℝ} (hu : 0 < u) (hh : 0 ≤ h) (hp : 1 ≤ p) :
    u ^ p + p * u ^ (p - 1) * h ≤ (u + h) ^ p := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp
  have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc u (u + h)) :=
    (continuous_id.rpow_const fun _ => Or.inr (by linarith : 0 ≤ p)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo u (u + h), HasDerivAt (fun x : ℝ => x ^ p) (p * x ^ (p - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt (lt_trans hu hx.1)))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ p) (fun x : ℝ => p * x ^ (p - 1))
      (by linarith : u < u + h) hcont hderiv
  have hpow_le : u ^ (p - 1) ≤ ξ ^ (p - 1) :=
    Real.rpow_le_rpow hu.le hξ_mem.1.le (by linarith)
  have hslope_ge : p * u ^ (p - 1) ≤ ((u + h) ^ p - u ^ p) / h := by
    have hsub : u + h - u = h := by ring
    rw [hsub] at hξ_eq
    rw [← hξ_eq]
    exact mul_le_mul_of_nonneg_left hpow_le (by linarith)
  have hmul := (le_div_iff₀ hh_pos).mp hslope_ge
  linarith

private theorem two_channel_polar_feasible {k : ℕ} {c ξ : ℝ}
    (hξ_pos : 0 < ξ) (hξ_lt : ξ < xiPol (k + 4) c) :
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₁,
      let a : ℝ := 1 - ε
      let R : ℝ := 1 - c * a * ε
      let xt : ℝ := 1 - ξ * ε
      1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ (((k + 3 : ℕ) : ℝ) / 2) := by
  let n : ℕ := k + 4
  let N : ℝ := (n : ℝ)
  let Rfn : ℝ → ℝ := fun ε => 1 - c * (1 - ε) * ε
  let q1 : ℝ → ℝ := fun ε => ((2 - ε) * (1 - ξ * ε) - Rfn ε) / Rfn ε
  let q2 : ℝ → ℝ := fun ε => ((2 * c - 1 - 2 * ξ) + (ξ - 2 * c) * ε) / Rfn ε
  let H : ℝ → ℝ := fun ε =>
    N * (N - 1) / 2 * q2 ε * (q1 ε + 1) +
    N * (N - 1) * (N - 2) / 6 * (q1 ε ^ 3 + 1) -
    N * (N - 1) * (N - 2) * (N - 3) / 24 * ε
  have hR0 : Rfn 0 = 1 := by simp [Rfn]
  have hR_cont : ContinuousAt Rfn 0 := by
    dsimp only [Rfn]; fun_prop
  have hq1_cont : ContinuousAt q1 0 := by
    have hnum : ContinuousAt (fun ε : ℝ => (2 - ε) * (1 - ξ * ε) - Rfn ε) 0 := by
      dsimp only [Rfn]; fun_prop
    exact hnum.div hR_cont (by rw [hR0]; norm_num)
  have hq2_cont : ContinuousAt q2 0 := by
    have hnum : ContinuousAt (fun ε : ℝ => (2 * c - 1 - 2 * ξ) + (ξ - 2 * c) * ε) 0 := by fun_prop
    exact hnum.div hR_cont (by rw [hR0]; norm_num)
  have hH_cont : ContinuousAt H 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => N * (N - 1) / 2 * q2 ε * (q1 ε + 1)) 0 :=
      ((continuousAt_const.mul hq2_cont).mul (hq1_cont.add continuousAt_const))
    have h2 : ContinuousAt (fun ε : ℝ => N * (N - 1) * (N - 2) / 6 * (q1 ε ^ 3 + 1)) 0 :=
      continuousAt_const.mul ((hq1_cont.pow 3).add continuousAt_const)
    have h3 : ContinuousAt (fun ε : ℝ => N * (N - 1) * (N - 2) * (N - 3) / 24 * ε) 0 := by fun_prop
    exact (h1.add h2).sub h3
  have hq1_0 : q1 0 = 1 := by dsimp only [q1, Rfn]; norm_num
  have hq2_0 : q2 0 = 2 * c - 1 - 2 * ξ := by dsimp only [q2, Rfn]; ring
  have hH0 : H 0 = 2 * N * (N - 1) * (xiPol n c - ξ) := by
    dsimp only [H]
    rw [hq1_0, hq2_0]
    unfold xiPol
    change N * (N - 1) / 2 * (2 * c - 1 - 2 * ξ) * (1 + 1) +
        N * (N - 1) * (N - 2) / 6 * (1 ^ 3 + 1) -
        N * (N - 1) * (N - 2) * (N - 3) / 24 * 0 =
      2 * N * (N - 1) * (c + (N - 5) / 6 - ξ)
    ring
  have hH0_pos : 0 < H 0 := by
    rw [hH0]
    have hN4 : (4 : ℝ) ≤ N := by dsimp only [N, n]; exact_mod_cast (by omega : 4 ≤ k + 4)
    have hN_pos : 0 < N := by linarith
    have hN1_pos : 0 < N - 1 := by linarith
    have hpol : 0 < xiPol n c - ξ := sub_pos.mpr hξ_lt
    positivity
  obtain ⟨δH, hδH_pos, hδH⟩ := Metric.continuousAt_iff.mp hH_cont (H 0) hH0_pos
  obtain ⟨δq, hδq_pos, hδq⟩ := Metric.continuousAt_iff.mp hq1_cont (1 / 2) (by norm_num)
  let ε₁ : ℝ := min (min δH δq) (min (1 / 2) (min (1 / (2 * (|c| + 1))) (1 / (2 * (ξ + 1)))))
  have hε₁_pos : 0 < ε₁ := by
    refine lt_min (lt_min hδH_pos hδq_pos) (lt_min (by norm_num) (lt_min ?_ ?_)) <;> positivity
  refine ⟨ε₁, hε₁_pos, fun ε hε => ?_⟩
  dsimp only
  set a : ℝ := 1 - ε
  set R : ℝ := 1 - c * a * ε
  set xt : ℝ := 1 - ξ * ε
  have hε_pos : 0 < ε := hε.1
  have hε_lt_δH : ε < δH := lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_lt_δq : ε < δq := lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_lt_half : ε < 1 / 2 :=
    lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt_c : ε < 1 / (2 * (|c| + 1)) :=
    lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_lt_ξ : ε < 1 / (2 * (ξ + 1)) :=
    lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha_lt1 : a < 1 := by dsimp only [a]; linarith
  have hR_pos : 0 < R := by
    have hca : |c * a * ε| ≤ |c| * ε := by
      rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hε_pos]
      have hca1 : |c| * a ≤ |c| := mul_le_of_le_one_right (abs_nonneg c) ha_lt1.le
      exact mul_le_mul_of_nonneg_right hca1 hε_pos.le
    have hmul : |c| * ε < 1 / 2 := by
      have h1 : ε * (2 * (|c| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hε_lt_c
      nlinarith [abs_nonneg c]
    have hle := le_abs_self (c * a * ε)
    dsimp only [R]; linarith
  have hxt_pos : 0 < xt := by
    have h1 : ε * (2 * (ξ + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hε_lt_ξ
    dsimp only [xt]; nlinarith
  have hxt_lt1 : xt < 1 := by dsimp only [xt]; nlinarith
  set s₁ : ℝ := (1 - a ^ 2) / R
  have hs₁_pos : 0 < s₁ := div_pos (by nlinarith) hR_pos
  have hdist_q : dist ε 0 < δq := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δq
  have hq1_pos : 0 < q1 ε := by
    have h1 := hδq hdist_q
    rw [Real.dist_eq, hq1_0] at h1
    linarith [(abs_lt.mp h1).1]
  have hdist_H : dist ε 0 < δH := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δH
  have hH_pos : 0 < H ε := by
    have h1 := hδH hdist_H
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  -- Pointwise lower bound `polarQuad a R xt t ≥ (a + s₁ * xt * t)^2`
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (a + s₁ * xt * t) ^ (k + 3) ≤ (polarQuad a R xt t) ^ (((k + 3 : ℕ) : ℝ) / 2) := by
    intro t ht
    have hlin_pos : 0 ≤ a + s₁ * xt * t := by
      have ht0 : 0 ≤ t := ht.1
      have hterm : 0 ≤ s₁ * xt * t := by positivity
      linarith
    have hsq_le : (a + s₁ * xt * t) ^ 2 ≤ polarQuad a R xt t := by
      have hdiff : polarQuad a R xt t - (a + s₁ * xt * t) ^ 2 =
          s₁ ^ 2 * (1 - xt ^ 2) * t ^ 2 := by
        unfold polarQuad; dsimp only [s₁]; ring
      have hnn : 0 ≤ s₁ ^ 2 * (1 - xt ^ 2) * t ^ 2 := by
        have : 0 ≤ 1 - xt ^ 2 := by nlinarith
        positivity
      linarith
    have hpow_le : ((a + s₁ * xt * t) ^ 2) ^ (((k + 3 : ℕ) : ℝ) / 2) ≤
        (polarQuad a R xt t) ^ (((k + 3 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hsq_le (by positivity)
    have hpow_eq : ((a + s₁ * xt * t) ^ 2) ^ (((k + 3 : ℕ) : ℝ) / 2) = (a + s₁ * xt * t) ^ (k + 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlin_pos]
      have hexp : ((2 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) / 2) = ((k + 3 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    linarith
  have hcont_lhs : Continuous (fun t : ℝ => (a + s₁ * xt * t) ^ (k + 3)) := by fun_prop
  have hcont_rhs : Continuous (fun t : ℝ => (polarQuad a R xt t) ^ (((k + 3 : ℕ) : ℝ) / 2)) := by
    have hcp : Continuous (fun t : ℝ => polarQuad a R xt t) := by unfold polarQuad; fun_prop
    exact hcp.rpow_const fun _ => Or.inr (by positivity)
  have hint_mono : ∫ t in (0 : ℝ)..1, (a + s₁ * xt * t) ^ (k + 3) ≤
      ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ (((k + 3 : ℕ) : ℝ) / 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) hpt
  have hint_val : ∫ t in (0 : ℝ)..1, (a + s₁ * xt * t) ^ (k + 3) =
      ((a + s₁ * xt) ^ (k + 4) - a ^ (k + 4)) / (N * (s₁ * xt)) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (a + s₁ * xt * t) ^ (k + 4) / (N * (s₁ * xt)))
          ((a + s₁ * xt * t) ^ (k + 3)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => a + s₁ * xt * x) (s₁ * xt) t :=
        ((hasDerivAt_id t).const_mul (s₁ * xt)).const_add a |>.congr_deriv (by ring)
      have h2 := (h1.pow (k + 4)).div_const (N * (s₁ * xt))
      refine h2.congr_deriv ?_
      have hNne : N ≠ 0 := by dsimp only [N, n]; positivity
      have hsxt : s₁ * xt ≠ 0 := (mul_pos hs₁_pos hxt_pos).ne'
      have hcast : ((k + 4 : ℕ) : ℝ) = N := rfl
      have hk41 : k + 4 - 1 = k + 3 := by omega
      rw [hk41, hcast]
      have hnum : N * (a + s₁ * xt * t) ^ (k + 3) * (s₁ * xt) =
          (a + s₁ * xt * t) ^ (k + 3) * (N * (s₁ * xt)) := by ring
      rw [hnum, mul_div_cancel_right₀ _ (mul_ne_zero hNne hsxt)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_lhs.intervalIntegrable 0 1)
    rw [hftc]
    simp only [mul_one, mul_zero, add_zero]
    ring
  -- Now show `N * (s₁ * xt) ≤ (a + s₁ * xt)^(k + 4) - a^(k + 4)`
  set u : ℝ := a + s₁ * xt - 1
  have hRfn_ne : Rfn ε ≠ 0 := hR_pos.ne'
  have hu_eq : u = ε * q1 ε := by
    dsimp only [u, q1, s₁, a, R, xt]
    change (1 - ε) + (1 - (1 - ε) ^ 2) / Rfn ε * (1 - ξ * ε) - 1 =
      ε * (((2 - ε) * (1 - ξ * ε) - Rfn ε) / Rfn ε)
    field_simp [hRfn_ne]
    dsimp only [Rfn]
    ring
  have hu_pos : 0 < u := by rw [hu_eq]; exact mul_pos hε_pos hq1_pos
  have hum_eq : u - ε = ε ^ 2 * q2 ε := by
    dsimp only [u, q2, s₁, a, R, xt]
    change (1 - ε) + (1 - (1 - ε) ^ 2) / Rfn ε * (1 - ξ * ε) - 1 - ε =
      ε ^ 2 * (((2 * c - 1 - 2 * ξ) + (ξ - 2 * c) * ε) / Rfn ε)
    field_simp [hRfn_ne]
    dsimp only [Rfn]
    ring
  have hlo : 1 + N * u + N * (N - 1) / 2 * u ^ 2 + N * (N - 1) * (N - 2) / 6 * u ^ 3 ≤
      (1 + u) ^ n := one_add_pow_ge_cubic hu_pos.le n
  have hhi : (1 - ε) ^ n ≤ 1 - N * ε + N * (N - 1) / 2 * ε ^ 2 -
      N * (N - 1) * (N - 2) / 6 * ε ^ 3 + N * (N - 1) * (N - 2) * (N - 3) / 24 * ε ^ 4 :=
    one_sub_pow_le_quartic hε_pos.le (by linarith : ε ≤ 1) n
  have h1u : 1 + u = a + s₁ * xt := by dsimp only [u]; ring
  have h1e : 1 - ε = a := rfl
  have hsxt_eq : s₁ * xt = u + ε := by dsimp only [u, a]; ring
  have hdiff_ge : ε ^ 3 * H ε ≤ (a + s₁ * xt) ^ n - a ^ n - N * (s₁ * xt) := by
    rw [← h1u, ← h1e, hsxt_eq]
    have hcomb :
        (N * (N - 1) / 2 * (u ^ 2 - ε ^ 2) +
          N * (N - 1) * (N - 2) / 6 * (u ^ 3 + ε ^ 3) -
          N * (N - 1) * (N - 2) * (N - 3) / 24 * ε ^ 4) = ε ^ 3 * H ε := by
      have hu2 : u ^ 2 - ε ^ 2 = ε ^ 3 * q2 ε * (q1 ε + 1) := by
        have : u ^ 2 - ε ^ 2 = (u - ε) * (u + ε) := by ring
        rw [this, hum_eq, hu_eq]; ring
      have hu3 : u ^ 3 + ε ^ 3 = ε ^ 3 * (q1 ε ^ 3 + 1) := by
        rw [hu_eq]; ring
      rw [hu2, hu3]
      dsimp only [H]
      ring
    linarith
  have hnum_ge : N * (s₁ * xt) ≤ (a + s₁ * xt) ^ (k + 4) - a ^ (k + 4) := by
    have hε3H : 0 < ε ^ 3 * H ε := by positivity
    change N * (s₁ * xt) ≤ (a + s₁ * xt) ^ n - a ^ n
    linarith
  have h1_le : 1 ≤ ((a + s₁ * xt) ^ (k + 4) - a ^ (k + 4)) / (N * (s₁ * xt)) := by
    have hden_pos : 0 < N * (s₁ * xt) := by
      have hNpos : 0 < N := by dsimp only [N, n]; positivity
      exact mul_pos hNpos (mul_pos hs₁_pos hxt_pos)
    rw [one_le_div hden_pos]
    exact hnum_ge
  linarith

private theorem originA_add4 (k : ℕ) (a : ℝ) :
    originA (k + 4) a = ((k + 3 : ℕ) : ℝ) * a ^ 2 + 1 := by
  unfold originA
  rw [show k + 4 - 1 = k + 3 by omega]

private theorem originB_add4 (k : ℕ) (a R : ℝ) :
    originB (k + 4) a R = a * (((k + 4 : ℕ) : ℝ) * R - ((k + 3 : ℕ) : ℝ) / R) := by
  unfold originB
  rw [show k + 4 - 1 = k + 3 by omega]

private noncomputable def originRad (k : ℕ) (c ξ ε : ℝ) : ℝ :=
  (originA (k + 4) (1 - ε) - originB (k + 4) (1 - ε) (1 - c * (1 - ε) * ε)) ^ 2 +
    2 * originA (k + 4) (1 - ε) * originB (k + 4) (1 - ε) (1 - c * (1 - ε) * ε) * (ξ * ε)

private noncomputable def originTerm2 (k : ℕ) (c ε : ℝ) : ℝ :=
  (1 - c * (1 - ε) * ε) ^ (k + 3) *
    (1 - (1 - (1 - ε) / (1 - c * (1 - ε) * ε)) ^ (k + 3) *
      (1 + ((k + 3 : ℕ) : ℝ) * ((1 - ε) / (1 - c * (1 - ε) * ε))))

private noncomputable def originTerm3 (k : ℕ) (c ξ ε : ℝ) : ℝ :=
  (2 * ((k + 4 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (1 - c * (1 - ε) * ε) ^ (k + 3) *
    ((1 - ε) / (1 - c * (1 - ε) * ε)) ^ 3 * (ξ * ε)

private noncomputable def originG (k : ℕ) (c ξ ε : ℝ) : ℝ :=
  Real.sqrt (originRad k c ξ ε) + originTerm2 k c ε + originTerm3 k c ξ ε -
    ((k + 4 : ℕ) : ℝ) * (1 - c * (1 - ε) * ε) ^ (k + 3)

private theorem originG_zero (k : ℕ) (c ξ : ℝ) : originG k c ξ 0 = 0 := by
  unfold originG originRad originTerm2 originTerm3
  rw [originA_add4, originB_add4]
  have hM_nn : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by positivity
  have hA0 : ((k + 3 : ℕ) : ℝ) * (1 - (0 : ℝ)) ^ 2 + 1 = ((k + 3 : ℕ) : ℝ) + 1 := by ring
  have hB0 : (1 - (0 : ℝ)) * (((k + 4 : ℕ) : ℝ) * (1 - c * (1 - 0) * 0) -
      ((k + 3 : ℕ) : ℝ) / (1 - c * (1 - 0) * 0)) = 1 := by
    push_cast; ring
  rw [hA0, hB0]
  have hrad0 : (((k + 3 : ℕ) : ℝ) + 1 - 1) ^ 2 +
      2 * (((k + 3 : ℕ) : ℝ) + 1) * 1 * (ξ * 0) = ((k + 3 : ℕ) : ℝ) ^ 2 := by ring
  rw [hrad0, Real.sqrt_sq hM_nn]
  simp only [mul_zero, sub_zero, div_one, sub_self, one_pow,
    zero_pow (by omega : k + 3 ≠ 0), zero_mul, mul_one]
  push_cast
  ring

private theorem originG_hasDerivAt (k : ℕ) (c ξ : ℝ) :
    HasDerivAt (originG k c ξ)
      ((((k + 4 : ℕ) : ℝ) * (3 * ((k + 4 : ℕ) : ℝ) - 5) /
        (((k + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) * (ξ - xiOrig (k + 4) c)) 0 := by
  have hM_pos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
  have ha_d : HasDerivAt (fun ε : ℝ => 1 - ε) (-1) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  have hR_d : HasDerivAt (fun ε : ℝ => 1 - c * (1 - ε) * ε) (-c) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => c * (1 - ε) * ε) c 0 :=
      ((ha_d.const_mul c).fun_mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by
        dsimp only [id]; ring)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1).congr_deriv (by ring)
  have hat_d : HasDerivAt (fun ε : ℝ => (1 - ε) / (1 - c * (1 - ε) * ε)) (c - 1) 0 :=
    (ha_d.fun_div hR_d (by norm_num)).congr_deriv (by ring)
  have hA_d : HasDerivAt (fun ε : ℝ => originA (k + 4) (1 - ε))
      (-2 * ((k + 3 : ℕ) : ℝ)) 0 := by
    have hfn : (fun ε : ℝ => originA (k + 4) (1 - ε)) =
        (fun ε : ℝ => ((k + 3 : ℕ) : ℝ) * (1 - ε) ^ 2 + 1) := by
      funext ε; exact originA_add4 k (1 - ε)
    rw [hfn]
    exact (((ha_d.pow 2).const_mul ((k + 3 : ℕ) : ℝ)).add_const (1 : ℝ)).congr_deriv
      (by push_cast; ring)
  have hA0 : originA (k + 4) (1 - (0 : ℝ)) = ((k + 3 : ℕ) : ℝ) + 1 := by
    rw [originA_add4]; ring
  have hB_d : HasDerivAt (fun ε : ℝ => originB (k + 4) (1 - ε) (1 - c * (1 - ε) * ε))
      (-1 - c * (2 * ((k + 3 : ℕ) : ℝ) + 1)) 0 := by
    have hfn : (fun ε : ℝ => originB (k + 4) (1 - ε) (1 - c * (1 - ε) * ε)) =
        (fun ε : ℝ => (1 - ε) * (((k + 4 : ℕ) : ℝ) * (1 - c * (1 - ε) * ε) -
          ((k + 3 : ℕ) : ℝ) / (1 - c * (1 - ε) * ε))) := by
      funext ε; exact originB_add4 k (1 - ε) (1 - c * (1 - ε) * ε)
    rw [hfn]
    have hinv : HasDerivAt (fun ε : ℝ => ((k + 3 : ℕ) : ℝ) / (1 - c * (1 - ε) * ε))
        (((k + 3 : ℕ) : ℝ) * c) 0 :=
      ((hasDerivAt_const (0 : ℝ) ((k + 3 : ℕ) : ℝ)).fun_div hR_d (by norm_num)).congr_deriv
        (by ring)
    have hinner := (hR_d.const_mul ((k + 4 : ℕ) : ℝ)).fun_sub hinv
    exact (ha_d.fun_mul hinner).congr_deriv (by push_cast; ring)
  have hB0 : originB (k + 4) (1 - (0 : ℝ)) (1 - c * (1 - 0) * 0) = 1 := by
    rw [originB_add4]; push_cast; ring
  have hrad0 : originRad k c ξ 0 = ((k + 3 : ℕ) : ℝ) ^ 2 := by
    unfold originRad; rw [hA0, hB0]; ring
  have hrad_d : HasDerivAt (originRad k c ξ)
      (2 * ((k + 3 : ℕ) : ℝ) * (-2 * ((k + 3 : ℕ) : ℝ) + 1 + c * (2 * ((k + 3 : ℕ) : ℝ) + 1)) +
        2 * (((k + 3 : ℕ) : ℝ) + 1) * ξ) 0 := by
    have h1 := (hA_d.fun_sub hB_d).pow 2
    have hAB := (hA_d.const_mul (2 : ℝ)).fun_mul hB_d
    have hxe : HasDerivAt (fun ε : ℝ => ξ * ε) ξ 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul ξ).congr_deriv (by ring)
    have h2 := hAB.fun_mul hxe
    exact (h1.fun_add h2).congr_deriv (by rw [hA0, hB0]; push_cast; ring)
  have hterm1_d : HasDerivAt (fun ε : ℝ => Real.sqrt (originRad k c ξ ε))
      (-2 * ((k + 3 : ℕ) : ℝ) + 1 + c * (2 * ((k + 3 : ℕ) : ℝ) + 1) +
        (((k + 3 : ℕ) : ℝ) + 1) / ((k + 3 : ℕ) : ℝ) * ξ) 0 := by
    have hrad0_pos : 0 < originRad k c ξ 0 := by rw [hrad0]; positivity
    have hsq := hasDerivAt_real_sqrt_pos hrad0_pos
    exact (HasDerivAt.comp (0 : ℝ) hsq hrad_d).congr_deriv (by
      rw [hrad0, Real.sqrt_sq hM_pos.le]
      field_simp [hM_pos.ne'])
  have hRm_d : HasDerivAt (fun ε : ℝ => (1 - c * (1 - ε) * ε) ^ (k + 3))
      (-((k + 3 : ℕ) : ℝ) * c) 0 :=
    (hR_d.pow (k + 3)).congr_deriv (by
      simp only [mul_zero, sub_zero, one_pow]
      ring)
  have hterm2_d : HasDerivAt (originTerm2 k c) (-((k + 3 : ℕ) : ℝ) * c) 0 := by
    have h1mat : HasDerivAt (fun ε : ℝ => 1 - (1 - ε) / (1 - c * (1 - ε) * ε)) (1 - c) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hat_d).congr_deriv (by ring)
    have hpow : HasDerivAt (fun ε : ℝ => (1 - (1 - ε) / (1 - c * (1 - ε) * ε)) ^ (k + 3)) 0 0 :=
      (h1mat.pow (k + 3)).congr_deriv (by
        simp only [mul_zero, sub_zero, div_one, sub_self,
          zero_pow (by omega : k + 3 - 1 ≠ 0)]
        ring)
    have hfac := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hat_d.const_mul ((k + 3 : ℕ) : ℝ))
    have hprod : HasDerivAt (fun ε : ℝ =>
        (1 - (1 - ε) / (1 - c * (1 - ε) * ε)) ^ (k + 3) *
          (1 + ((k + 3 : ℕ) : ℝ) * ((1 - ε) / (1 - c * (1 - ε) * ε)))) 0 0 :=
      (hpow.fun_mul hfac).congr_deriv (by
        simp only [mul_zero, sub_zero, div_one, sub_self,
          zero_pow (by omega : k + 3 ≠ 0)]
        ring)
    have hsub : HasDerivAt (fun ε : ℝ =>
        1 - (1 - (1 - ε) / (1 - c * (1 - ε) * ε)) ^ (k + 3) *
          (1 + ((k + 3 : ℕ) : ℝ) * ((1 - ε) / (1 - c * (1 - ε) * ε)))) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hprod).congr_deriv (by ring)
    exact (hRm_d.fun_mul hsub).congr_deriv (by
      simp only [mul_zero, sub_zero, div_one, sub_self, one_pow,
        zero_pow (by omega : k + 3 ≠ 0)]
      ring)
  have hterm3_d : HasDerivAt (originTerm3 k c ξ)
      ((2 * ((k + 4 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ξ) 0 := by
    have hpre := (hRm_d.const_mul (2 * ((k + 4 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))).fun_mul (hat_d.pow 3)
    have hxe : HasDerivAt (fun ε : ℝ => ξ * ε) ξ 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul ξ).congr_deriv (by ring)
    exact (hpre.fun_mul hxe).congr_deriv (by
      simp only [Pi.pow_apply, mul_zero, sub_zero, div_one, one_pow, mul_one, zero_add])
  have hG := ((hterm1_d.fun_add hterm2_d).fun_add hterm3_d).fun_sub
    (hRm_d.const_mul ((k + 4 : ℕ) : ℝ))
  exact hG.congr_deriv (by
    unfold xiOrig
    push_cast
    have h3N5_pos : 0 < 3 * ((k : ℝ) + 4) - 5 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 4 ≠ 0 := by positivity
    have h5 : 3 * ((k : ℝ) + 4) - 5 ≠ 0 := h3N5_pos.ne'
    have h45 : ((k : ℝ) + 4) * (3 * ((k : ℝ) + 4) - 5) ≠ 0 := mul_ne_zero h4 h5
    have h31 : ((k : ℝ) + 3) * ((k : ℝ) + 1) ≠ 0 := mul_ne_zero h3 h1
    field_simp [h1, h3, h4, h5, h45, h31]
    ring)

private theorem origin_int1_eq {k : ℕ} {at_ : ℝ} (hat_pos : 0 < at_) :
    ∫ t in (0 : ℝ)..1, t * (1 - at_ * t) ^ (k + 2) =
      (1 - (1 - at_) ^ (k + 3) * (1 + ((k + 3 : ℕ) : ℝ) * at_)) /
        (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ) * at_ ^ 2) := by
  have hM_pos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
  have hcont : Continuous (fun t : ℝ => t * (1 - at_ * t) ^ (k + 2)) := by fun_prop
  let F1 : ℝ → ℝ := fun t =>
    -((1 - at_ * t) ^ (k + 3) * (1 + ((k + 3 : ℕ) : ℝ) * at_ * t)) /
      (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ) * at_ ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F1 (t * (1 - at_ * t) ^ (k + 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - at_ * x) (-at_) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul at_)).congr_deriv (by ring)
    have h2 := h1.pow (k + 3)
    have h3 : HasDerivAt (fun x : ℝ => 1 + ((k + 3 : ℕ) : ℝ) * at_ * x)
        (((k + 3 : ℕ) : ℝ) * at_) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add
        ((hasDerivAt_id t).const_mul (((k + 3 : ℕ) : ℝ) * at_))).congr_deriv (by ring)
    have h4 := (h2.fun_mul h3).fun_neg.div_const (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ) * at_ ^ 2)
    refine h4.congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [show k + 3 - 1 = k + 2 by omega]
    have hpow : (1 - at_ * t) ^ (k + 3) = (1 - at_ * t) * (1 - at_ * t) ^ (k + 2) := by
      rw [pow_succ]; ring
    rw [hpow]
    field_simp [hM_pos.ne', hN_pos.ne', hat_pos.ne']
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp only [F1]
  simp only [mul_one, mul_zero, sub_zero, add_zero, one_pow]
  ring

private theorem origin_int2_eq (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) ^ k =
      2 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
  have hcont : Continuous (fun t : ℝ => t ^ 2 * (1 - t) ^ k) := by fun_prop
  let F2 : ℝ → ℝ := fun t =>
    -(1 - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) +
    2 * (1 - t) ^ (k + 2) / ((k + 2 : ℕ) : ℝ) -
    (1 - t) ^ (k + 3) / ((k + 3 : ℕ) : ℝ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F2 (t ^ 2 * (1 - t) ^ k) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd1 := (h1.pow (k + 1)).fun_neg.div_const ((k + 1 : ℕ) : ℝ)
    have hd2 := ((h1.pow (k + 2)).const_mul 2).div_const ((k + 2 : ℕ) : ℝ)
    have hd3 := (h1.pow (k + 3)).div_const ((k + 3 : ℕ) : ℝ)
    refine ((hd1.fun_add hd2).fun_sub hd3).congr_deriv ?_
    rw [show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega,
      show k + 3 - 1 = k + 2 by omega]
    have hp1 : (1 - t) ^ (k + 1) = (1 - t) ^ k * (1 - t) := pow_succ (1 - t) k
    have hp2 : (1 - t) ^ (k + 2) = (1 - t) ^ k * (1 - t) ^ 2 := by
      rw [pow_succ, pow_succ]; ring
    rw [hp1, hp2]
    field_simp [hk1_pos.ne', hk2_pos.ne', hM_pos.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp only [F2]
  rw [sub_self, zero_pow (by omega : k + 1 ≠ 0), zero_pow (by omega : k + 2 ≠ 0),
    zero_pow (by omega : k + 3 ≠ 0)]
  simp only [neg_zero, zero_div, mul_zero, add_zero, sub_zero, one_pow, mul_one]
  field_simp [hk1_pos.ne', hk2_pos.ne', hM_pos.ne']
  push_cast
  ring

private theorem origin_pointwise_lb {k : ℕ} {a R xt t : ℝ}
    (ha0 : 0 < a) (haR : a < R) (hxt : xt < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * (1 - (a / R) * t) ^ (k + 2) +
      ((k + 2 : ℕ) : ℝ) * (a / R) * (1 - xt) * (t ^ 2 * (1 - t) ^ k) ≤
    t * (originQuad a R xt t) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
  have hR_pos : 0 < R := lt_trans ha0 haR
  set at_ : ℝ := a / R
  have hat_pos : 0 < at_ := div_pos ha0 hR_pos
  have hat_lt1 : at_ < 1 := (div_lt_one hR_pos).mpr haR
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hat_t_le : at_ * t ≤ t := mul_le_of_le_one_left ht0 hat_lt1.le
  have h1att_pos : 0 < 1 - at_ * t := by
    have : at_ * t < 1 := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp
      · calc at_ * t < 1 * t := mul_lt_mul_of_pos_right hat_lt1 ht_pos
          _ ≤ 1 := by linarith
    linarith
  have h1t_nn : 0 ≤ 1 - t := by linarith
  have h1t_le : 1 - t ≤ 1 - at_ * t := by linarith
  set u : ℝ := (1 - at_ * t) ^ 2
  set h : ℝ := 2 * at_ * (1 - xt) * t
  set p : ℝ := ((k + 2 : ℕ) : ℝ) / 2
  have hu_pos : 0 < u := sq_pos_of_pos h1att_pos
  have hh_nn : 0 ≤ h := by
    have : 0 ≤ 1 - xt := by linarith
    dsimp only [h]; positivity
  have hp1 : 1 ≤ p := by
    dsimp only [p]
    have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    linarith
  have hq_eq : originQuad a R xt t = u + h := by
    unfold originQuad; dsimp only [u, h, at_]; ring
  have htan := rpow_tangent_lower_bound hu_pos hh_nn hp1
  have hup : u ^ p = (1 - at_ * t) ^ (k + 2) := by
    dsimp only [u, p]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1att_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / 2) = ((k + 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hup1 : u ^ (p - 1) = (1 - at_ * t) ^ k := by
    dsimp only [u, p]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1att_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / 2 - 1) = (k : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hpow_mono : (1 - t) ^ k ≤ (1 - at_ * t) ^ k := pow_le_pow_left₀ h1t_nn h1t_le k
  have hbase_le : (1 - at_ * t) ^ (k + 2) +
      ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * t * (1 - t) ^ k ≤
      (originQuad a R xt t) ^ p := by
    rw [hq_eq]
    have hcoeff_nn : 0 ≤ ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * t := by
      have : 0 ≤ 1 - xt := by linarith
      positivity
    have hterm_le : ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * t * (1 - t) ^ k ≤ p * u ^ (p - 1) * h := by
      rw [hup1]
      have heq : p * (1 - at_ * t) ^ k * h =
          ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * t * (1 - at_ * t) ^ k := by
        dsimp only [p, h]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpow_mono hcoeff_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hbase_le ht0
  have hlhs_eq : t * ((1 - at_ * t) ^ (k + 2) +
      ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * t * (1 - t) ^ k) =
      t * (1 - at_ * t) ^ (k + 2) +
      ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * (t ^ 2 * (1 - t) ^ k) := by ring
  linarith

private theorem two_channel_origin_feasible {k : ℕ} {c ξ : ℝ}
    (hc_hi : c ≤ 1) (hξ_pos : 0 < ξ) (hξ_gt : xiOrig (k + 4) c < ξ) :
    ∃ ε₂ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₂,
      let a : ℝ := 1 - ε
      let R : ℝ := 1 - c * a * ε
      let xt : ℝ := 1 - ξ * ε
      ((k + 4 : ℕ) : ℝ) * R ^ (k + 3) ≤
        Real.sqrt ((originA (k + 4) a - originB (k + 4) a R * xt) ^ 2 +
          (originB (k + 4) a R) ^ 2 * (1 - xt ^ 2)) +
        ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * R ^ (k + 3) * (a / R) ^ 2 *
          ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
  have hM_pos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  set D : ℝ := (((k + 4 : ℕ) : ℝ) * (3 * ((k + 4 : ℕ) : ℝ) - 5) /
    (((k + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) * (ξ - xiOrig (k + 4) c)
  have hD_pos : 0 < D := by
    have h3N5 : 0 < 3 * ((k + 4 : ℕ) : ℝ) - 5 := by
      have : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 4)
      linarith
    have hdiff : 0 < ξ - xiOrig (k + 4) c := sub_pos.mpr hξ_gt
    dsimp only [D]; positivity
  have hG_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < originG k c ξ ε := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < ε⁻¹ • (originG k c ξ (0 + ε) - originG k c ξ 0) :=
      (originG_hasDerivAt k c ξ).tendsto_slope_zero_right.eventually (Ioi_mem_nhds hD_pos)
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε hpos
    rw [zero_add, originG_zero, sub_zero, smul_eq_mul] at hε
    have hpos' : (0 : ℝ) < ε := hpos
    nlinarith [inv_pos.mpr hpos']
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hG_ev
  obtain ⟨δG, hδG_pos, hδG⟩ := hG_ev
  let ε₂ : ℝ := min δG (min (1 / 2) (1 / (2 * (|c| + 1))))
  have hε₂_pos : 0 < ε₂ := by
    refine lt_min hδG_pos (lt_min (by norm_num) ?_)
    positivity
  refine ⟨ε₂, hε₂_pos, fun ε hε => ?_⟩
  dsimp only
  set a : ℝ := 1 - ε
  set R : ℝ := 1 - c * a * ε
  set xt : ℝ := 1 - ξ * ε
  have hε_pos : 0 < ε := hε.1
  have hε_lt_δG : ε < δG := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_lt_half : ε < 1 / 2 :=
    lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt_c : ε < 1 / (2 * (|c| + 1)) :=
    lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha_lt1 : a < 1 := by dsimp only [a]; linarith
  have hR_pos : 0 < R := by
    have hca : |c * a * ε| ≤ |c| * ε := by
      rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hε_pos]
      have hca1 : |c| * a ≤ |c| := mul_le_of_le_one_right (abs_nonneg c) ha_lt1.le
      exact mul_le_mul_of_nonneg_right hca1 hε_pos.le
    have hmul : |c| * ε < 1 / 2 := by
      have h1 : ε * (2 * (|c| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hε_lt_c
      nlinarith [abs_nonneg c]
    have hle := le_abs_self (c * a * ε)
    dsimp only [R]; linarith
  have hxt_lt1 : xt < 1 := by dsimp only [xt]; nlinarith
  have ha_lt_R : a < R := by
    have hca_lt1 : c * a < 1 := by nlinarith
    have : R - a = ε * (1 - c * a) := by dsimp only [R, a]; ring
    nlinarith
  set at_ : ℝ := a / R
  have hat_pos : 0 < at_ := div_pos ha_pos hR_pos
  have hG_pos : 0 < originG k c ξ ε := by
    have hdist : dist ε 0 < δG := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δG
    exact hδG hdist hε_pos
  have hcont_l1 : Continuous (fun t : ℝ => t * (1 - at_ * t) ^ (k + 2)) := by fun_prop
  have hcont_l2s : Continuous (fun t : ℝ =>
      ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * (t ^ 2 * (1 - t) ^ k)) := by fun_prop
  have hcont_lhs : Continuous (fun t : ℝ => t * (1 - at_ * t) ^ (k + 2) +
      ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * (t ^ 2 * (1 - t) ^ k)) := by fun_prop
  have hcont_rhs : Continuous (fun t : ℝ => t * (originQuad a R xt t) ^ (((k + 2 : ℕ) : ℝ) / 2)) := by
    have hq : Continuous (fun t : ℝ => originQuad a R xt t) := by unfold originQuad; fun_prop
    exact continuous_id.mul (hq.rpow_const fun _ => Or.inr (by positivity))
  have hint_mono :
      (∫ t in (0 : ℝ)..1, t * (1 - at_ * t) ^ (k + 2)) +
        ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) * (∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t) ^ k) ≤
      ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable (μ := volume) 0 1)
      (hcont_rhs.intervalIntegrable (μ := volume) 0 1)
      (fun t ht => origin_pointwise_lb ha_pos ha_lt_R hxt_lt1 ht)
    rw [intervalIntegral.integral_add (hcont_l1.intervalIntegrable (μ := volume) 0 1)
      (hcont_l2s.intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_const_mul] at h1
    exact h1
  have hrad_eq : (originA (k + 4) a - originB (k + 4) a R * xt) ^ 2 +
      (originB (k + 4) a R) ^ 2 * (1 - xt ^ 2) = originRad k c ξ ε := by
    unfold originRad
    have h1mxt : 1 - xt = ξ * ε := by dsimp only [xt]; ring
    have hdiff : (originA (k + 4) a - originB (k + 4) a R * xt) ^ 2 +
        (originB (k + 4) a R) ^ 2 * (1 - xt ^ 2) =
        (originA (k + 4) a - originB (k + 4) a R) ^ 2 +
        2 * originA (k + 4) a * originB (k + 4) a R * (1 - xt) := by ring
    rw [hdiff, h1mxt]
  have hfac_nn : 0 ≤ ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * R ^ (k + 3) * at_ ^ 2 := by
    positivity
  have hmul_int : originTerm2 k c ε + originTerm3 k c ξ ε ≤
      ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * R ^ (k + 3) * at_ ^ 2 *
        ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
    have hscaled := mul_le_mul_of_nonneg_left hint_mono hfac_nn
    rw [origin_int1_eq hat_pos, origin_int2_eq k] at hscaled
    have heq : ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * R ^ (k + 3) * at_ ^ 2 *
        ((1 - (1 - at_) ^ (k + 3) * (1 + ((k + 3 : ℕ) : ℝ) * at_)) /
          (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ) * at_ ^ 2) +
          ((k + 2 : ℕ) : ℝ) * at_ * (1 - xt) *
            (2 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)))) =
        originTerm2 k c ε + originTerm3 k c ξ ε := by
      unfold originTerm2 originTerm3
      have h1mxt : 1 - xt = ξ * ε := by dsimp only [xt]; ring
      rw [h1mxt]
      change ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * R ^ (k + 3) * at_ ^ 2 *
          ((1 - (1 - at_) ^ (k + 3) * (1 + ((k + 3 : ℕ) : ℝ) * at_)) /
            (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ) * at_ ^ 2) +
            ((k + 2 : ℕ) : ℝ) * at_ * (ξ * ε) *
              (2 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)))) =
        R ^ (k + 3) * (1 - (1 - at_) ^ (k + 3) * (1 + ((k + 3 : ℕ) : ℝ) * at_)) +
          (2 * ((k + 4 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * R ^ (k + 3) * at_ ^ 3 * (ξ * ε)
      field_simp [hM_pos.ne', hN_pos.ne', hat_pos.ne', hk1_pos.ne', hk2_pos.ne']
    linarith
  rw [hrad_eq]
  unfold originG at hG_pos
  change ((k + 4 : ℕ) : ℝ) * R ^ (k + 3) ≤
    Real.sqrt (originRad k c ξ ε) +
      ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * R ^ (k + 3) * at_ ^ 2 * _
  linarith

/-- Proposition 4.2 (`C26`): for every `n ≥ 4` and `twoChannelBdryThreshold n < c ≤ 1`,
setting `ξ = (max 0 (xiOrig n c) + xiPol n c) / 2`, there exists `ε₀ > 0` such that for every
`ε ∈ (0, ε₀)`, the point `(a, xt) = (1 - ε, 1 - ξ * ε)` with `R = 1 - c * a * ε` satisfies both
the polar integral inequality and the origin integral inequality with `|J| = 1`, `|μ₁| = 1`. -/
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
  dsimp only
  set ξ : ℝ := (max 0 (xiOrig n c) + xiPol n c) / 2
  have hxi_lt : xiOrig n c < xiPol n c := (xiOrig_lt_xiPol_iff (by omega) c).mpr hc_lo
  have hxipol_pos : 0 < xiPol n c := by
    by_cases hn4 : n = 4
    · subst hn4
      rw [twoChannelBdryThreshold_at_4] at hc_lo
      unfold xiPol
      norm_num at hc_lo ⊢
      linarith
    · have hn5 : 5 ≤ n := by omega
      have hthr_pos : 0 < twoChannelBdryThreshold n := twoChannelBdryThreshold_pos (by omega)
      have hn5' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      unfold xiPol
      linarith
  have hmax_lt : max 0 (xiOrig n c) < xiPol n c := max_lt hxipol_pos hxi_lt
  have hξ_pos : 0 < ξ := by
    have : 0 ≤ max 0 (xiOrig n c) := le_max_left _ _
    dsimp only [ξ]; linarith
  have hξ_gt : xiOrig n c < ξ := by
    have : xiOrig n c ≤ max 0 (xiOrig n c) := le_max_right _ _
    dsimp only [ξ]; linarith
  have hξ_lt : ξ < xiPol n c := by dsimp only [ξ]; linarith
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨ε₁, hε₁_pos, hpol⟩ := two_channel_polar_feasible hξ_pos hξ_lt
  obtain ⟨ε₂, hε₂_pos, horig⟩ := two_channel_origin_feasible hc_hi hξ_pos hξ_gt
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun ε hε => ?_⟩
  have hε1 : ε ∈ Set.Ioo (0 : ℝ) ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε2 : ε ∈ Set.Ioo (0 : ℝ) ε₂ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  exact ⟨hpol ε hε1, horig ε hε2⟩

/-! ## All-Degree Unconditional Admissibility (`c = -2 n`) -/

private theorem pow_sub_pow_lt_mul_sub {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, x ^ (m + 2) - y ^ (m + 2) < ((m + 2 : ℕ) : ℝ) * (x - y) := by
  intro m
  induction m with
  | zero =>
    have hxy_pos : 0 < x - y := by linarith
    have hsum_lt : x + y < 2 := by linarith
    have hid : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
    push_cast
    nlinarith
  | succ m ih =>
    have hxy_pos : 0 < x - y := by linarith
    have hx0 : 0 ≤ x := by linarith
    have hpow_ge : y ^ (m + 2) ≤ x ^ (m + 2) := pow_le_pow_left₀ hy0 hyx.le (m + 2)
    have hy_pow_le : y ^ (m + 2) ≤ 1 := pow_le_one₀ hy0 (by linarith)
    have hid : x ^ (m + 3) - y ^ (m + 3) =
        x * (x ^ (m + 2) - y ^ (m + 2)) + y ^ (m + 2) * (x - y) := by
      rw [show m + 3 = (m + 2) + 1 from rfl, pow_succ, pow_succ]
      ring
    have h1 : x * (x ^ (m + 2) - y ^ (m + 2)) ≤ x ^ (m + 2) - y ^ (m + 2) := by nlinarith
    have h2 : y ^ (m + 2) * (x - y) ≤ x - y := by nlinarith
    have hcast : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

private theorem one_add_pow_sub_lin_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ m : ℕ, (1 + δ) ^ (m + 2) - 1 - ((m + 2 : ℕ) : ℝ) * δ ≤
      (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * (1 + δ) ^ m * δ ^ 2 := by
  intro m
  induction m with
  | zero =>
    have h0 : (1 + δ) ^ (0 + 2) - 1 - ((0 + 2 : ℕ) : ℝ) * δ =
        (((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) / 2) * (1 + δ) ^ 0 * δ ^ 2 := by
      push_cast; ring
    linarith
  | succ m ih =>
    have h1δ : 1 ≤ 1 + δ := by linarith
    have hpow_ge : (1 : ℝ) ≤ (1 + δ) ^ (m + 1) := one_le_pow₀ h1δ
    have hid : (1 + δ) ^ (m + 3) - 1 - ((m + 3 : ℕ) : ℝ) * δ =
        (1 + δ) * ((1 + δ) ^ (m + 2) - 1 - ((m + 2 : ℕ) : ℝ) * δ) +
          ((m + 2 : ℕ) : ℝ) * δ ^ 2 := by
      rw [show m + 3 = (m + 2) + 1 from rfl, pow_succ]
      push_cast; ring
    have hstep1 : (1 + δ) * ((1 + δ) ^ (m + 2) - 1 - ((m + 2 : ℕ) : ℝ) * δ) ≤
        (1 + δ) * ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * (1 + δ) ^ m * δ ^ 2) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hstep2 : ((m + 2 : ℕ) : ℝ) * δ ^ 2 ≤ ((m + 2 : ℕ) : ℝ) * (1 + δ) ^ (m + 1) * δ ^ 2 := by
      have hm2 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
      have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
      have h1 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * (1 + δ) ^ (m + 1) := by
        simpa using mul_le_mul_of_nonneg_left hpow_ge hm2
      exact mul_le_mul_of_nonneg_right h1 hsq
    have hcomb : (1 + δ) * ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * (1 + δ) ^ m * δ ^ 2) +
        ((m + 2 : ℕ) : ℝ) * (1 + δ) ^ (m + 1) * δ ^ 2 =
        (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) / 2) * (1 + δ) ^ (m + 1) * δ ^ 2 := by
      rw [pow_succ]
      push_cast; ring
    linarith

private theorem one_sub_pow_add_lin_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ m : ℕ, (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * (1 - ε) ^ m * ε ^ 2 ≤
      (1 - ε) ^ (m + 2) - 1 + ((m + 2 : ℕ) : ℝ) * ε := by
  intro m
  induction m with
  | zero =>
    have h0 : (((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) / 2) * (1 - ε) ^ 0 * ε ^ 2 =
        (1 - ε) ^ (0 + 2) - 1 + ((0 + 2 : ℕ) : ℝ) * ε := by
      push_cast; ring
    linarith
  | succ m ih =>
    have h1ε0 : 0 ≤ 1 - ε := by linarith
    have h1ε1 : 1 - ε ≤ 1 := by linarith
    have hpow_le : (1 - ε) ^ (m + 1) ≤ 1 := pow_le_one₀ h1ε0 h1ε1
    have hid : (1 - ε) ^ (m + 3) - 1 + ((m + 3 : ℕ) : ℝ) * ε =
        (1 - ε) * ((1 - ε) ^ (m + 2) - 1 + ((m + 2 : ℕ) : ℝ) * ε) +
          ((m + 2 : ℕ) : ℝ) * ε ^ 2 := by
      rw [show m + 3 = (m + 2) + 1 from rfl, pow_succ]
      push_cast; ring
    have hstep1 : (1 - ε) * ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * (1 - ε) ^ m * ε ^ 2) ≤
        (1 - ε) * ((1 - ε) ^ (m + 2) - 1 + ((m + 2 : ℕ) : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left ih h1ε0
    have hstep2 : ((m + 2 : ℕ) : ℝ) * (1 - ε) ^ (m + 1) * ε ^ 2 ≤ ((m + 2 : ℕ) : ℝ) * ε ^ 2 := by
      have hm2 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
      have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
      have h1 : ((m + 2 : ℕ) : ℝ) * (1 - ε) ^ (m + 1) ≤ ((m + 2 : ℕ) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hpow_le hm2
      exact mul_le_mul_of_nonneg_right h1 hsq
    have hcomb : (1 - ε) * ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * (1 - ε) ^ m * ε ^ 2) +
        ((m + 2 : ℕ) : ℝ) * (1 - ε) ^ (m + 1) * ε ^ 2 =
        (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) / 2) * (1 - ε) ^ (m + 1) * ε ^ 2 := by
      rw [pow_succ]
      push_cast; ring
    linarith

/-- For every `n ≥ 2`, `c = -(2 * n)` is an unconditional admissible quadratic critical-gap
constant (`IsValidSendovGapConst n (-(2 * n))`), proved directly from `polar_channel_scalar_bound`.
In particular, `{ c : ℝ | IsValidSendovGapConst n c }` is nonempty and `sendovGapConst n ≠ ⊥`
for every degree `n ≥ 2`. -/
theorem isValidSendovGapConst_neg_two_mul {n : ℕ} (hn : 2 ≤ n) :
    IsValidSendovGapConst n (-(2 * (n : ℝ))) := by
  intro p a hp
  have ha0 : 0 ≤ a := hp.2.2.2.1
  have ha1 : a ≤ 1 := hp.2.2.2.2.1
  rcases ha0.eq_or_lt with rfl | ha0_pos
  · have hR : 1 - -(2 * (n : ℝ)) * 0 * (1 - 0) = 1 := by ring
    rw [hR]; exact satisfiesSendovGap_zero hp
  rcases ha1.eq_or_lt with rfl | ha1_lt
  · have hR : 1 - -(2 * (n : ℝ)) * 1 * (1 - 1) = 1 := by ring
    rw [hR]; exact satisfiesSendovGap_one hp
  set R : ℝ := 1 - -(2 * (n : ℝ)) * a * (1 - a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hR_gt1 : 1 < R := by
    have : 0 < 2 * (n : ℝ) * a * (1 - a) := by positivity
    dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  by_contra hno
  simp only [SatisfiesSendovGap, not_exists, not_and, not_le] at hno
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, _, _⟩ :=
    exists_roots_and_crit_tuples (by omega : 1 ≤ m + 1) hp
  have hd : ∀ j : Fin (m + 1), R ≤ ‖w j - (a : ℂ)‖ := by
    intro j
    have hw_root : p.derivative.IsRoot (w j) := by
      rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    exact (hno (w j) hw_root).le
  have hsc := polar_channel_scalar_bound (by omega : 1 ≤ m + 1) ha0_pos ha1_lt hR_pos
    hp_fac hp'_fac hz_norm hd
  set s1 : ℝ := (1 - a ^ 2) / R
  have hsc_s1 : ((m + 2 : ℕ) : ℝ) * s1 ≤ (a + s1) ^ (m + 2) - a ^ (m + 2) := by
    have hRn_pos : 0 < R ^ (m + 2) := pow_pos hR_pos (m + 2)
    have hlhs : ((m + 2 : ℕ) : ℝ) * s1 * R ^ (m + 2) =
        ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * (1 - a ^ 2) := by
      dsimp only [s1]
      rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ]
      field_simp [hR_pos.ne']
      ring
    have hrhs : ((a + s1) ^ (m + 2) - a ^ (m + 2)) * R ^ (m + 2) =
        (a * R + (1 - a ^ 2)) ^ (m + 2) - (a * R) ^ (m + 2) := by
      rw [sub_mul, ← mul_pow, ← mul_pow]
      have h1 : (a + s1) * R = a * R + (1 - a ^ 2) := by
        dsimp only [s1]; field_simp [hR_pos.ne']
      rw [h1]
    nlinarith
  have hs1_pos : 0 < s1 := div_pos (by nlinarith) hR_pos
  set ε : ℝ := 1 - a
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt1 : ε < 1 := by dsimp only [ε]; linarith
  have hε_le1 : ε ≤ 1 := hε_lt1.le
  have has1_sub : a + s1 - 1 = ε * a * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) / R := by
    dsimp only [s1, ε]
    field_simp [hR_pos.ne']
    dsimp only [R]
    ring
  have hlt_goal : (a + s1) ^ (m + 2) - a ^ (m + 2) < ((m + 2 : ℕ) : ℝ) * s1 := by
    by_cases hcase : 1 - 2 * ((m + 2 : ℕ) : ℝ) * ε ≤ 0
    · have has1_le1 : a + s1 ≤ 1 := by
        have hnum : ε * a * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hcase
        have hdiv : ε * a * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) / R ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum hR_pos.le
        linarith
      have hlt := pow_sub_pow_lt_mul_sub ha0_pos.le (by linarith : a < a + s1) has1_le1 m
      have hsub : (a + s1) - a = s1 := by ring
      rwa [hsub] at hlt
    · have hcase : 0 < 1 - 2 * ((m + 2 : ℕ) : ℝ) * ε := lt_of_not_ge hcase
      set δ : ℝ := a + s1 - 1
      have hδ_eq : δ = ε * a * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) / R := has1_sub
      have hδ_pos : 0 < δ := by
        rw [hδ_eq]; positivity
      have hδ_lt_lin : δ < ε * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) := by
        rw [hδ_eq, div_lt_iff₀ hR_pos]
        have hpos : 0 < ε * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) := by positivity
        have h1 : ε * a * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) <
            ε * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) :=
          mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right hε_pos ha1_lt) hcase
        have h2 : ε * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) <
            ε * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) * R :=
          lt_mul_of_one_lt_right hpos hR_gt1
        linarith
      have hδ_lt_ε : δ < ε := by
        have h1 : 1 - 2 * ((m + 2 : ℕ) : ℝ) * ε < 1 := by
          have : 0 < 2 * ((m + 2 : ℕ) : ℝ) * ε := by positivity
          linarith
        nlinarith
      have h2ε_lt1 : 2 * ε < 1 := by
        have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
        nlinarith
      have h12ε_prod : (1 - 2 * ε) * (1 + δ) ≤ 1 - ε := by
        have h12ε_pos : 0 < 1 - 2 * ε := by linarith
        nlinarith
      have hpow_cmp : (1 - 2 * ε) ^ m * (1 + δ) ^ m ≤ (1 - ε) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by nlinarith) h12ε_prod m
      have hbern : 1 - (m : ℝ) * (2 * ε) ≤ (1 - 2 * ε) ^ m :=
        one_sub_mul_le_pow_real (by linarith) h2ε_lt1.le m
      have hlin_lt : 1 - 2 * ((m + 2 : ℕ) : ℝ) * ε < 1 - (m : ℝ) * (2 * ε) := by
        push_cast; linarith
      have hδ2_lt : δ ^ 2 < (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) * ε ^ 2 := by
        have hmul := mul_lt_mul'' hδ_lt_lin hδ_lt_ε hδ_pos.le hδ_pos.le
        calc δ ^ 2 = δ * δ := sq δ
          _ < (ε * (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε)) * ε := hmul
          _ = (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) * ε ^ 2 := by ring
      have h1δm_pos : 0 < (1 + δ) ^ m := pow_pos (by linarith) m
      have hmain : (1 + δ) ^ m * δ ^ 2 < (1 - ε) ^ m * ε ^ 2 := by
        have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
        calc (1 + δ) ^ m * δ ^ 2
            < (1 + δ) ^ m * ((1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) * ε ^ 2) :=
              mul_lt_mul_of_pos_left hδ2_lt h1δm_pos
          _ ≤ (1 + δ) ^ m * ((1 - (m : ℝ) * (2 * ε)) * ε ^ 2) := by
              have : (1 - 2 * ((m + 2 : ℕ) : ℝ) * ε) * ε ^ 2 ≤ (1 - (m : ℝ) * (2 * ε)) * ε ^ 2 :=
                mul_le_mul_of_nonneg_right hlin_lt.le hε2_pos.le
              exact mul_le_mul_of_nonneg_left this h1δm_pos.le
          _ ≤ (1 + δ) ^ m * ((1 - 2 * ε) ^ m * ε ^ 2) := by
              have : (1 - (m : ℝ) * (2 * ε)) * ε ^ 2 ≤ (1 - 2 * ε) ^ m * ε ^ 2 :=
                mul_le_mul_of_nonneg_right hbern hε2_pos.le
              exact mul_le_mul_of_nonneg_left this h1δm_pos.le
          _ = ((1 - 2 * ε) ^ m * (1 + δ) ^ m) * ε ^ 2 := by ring
          _ ≤ (1 - ε) ^ m * ε ^ 2 := mul_le_mul_of_nonneg_right hpow_cmp hε2_pos.le
      have hcoeff_pos : 0 < ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by positivity
      have hub := one_add_pow_sub_lin_le hδ_pos.le m
      have hlb := one_sub_pow_add_lin_ge hε_pos.le hε_le1 m
      have hcmp : (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * (1 + δ) ^ m * δ ^ 2 <
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2) * (1 - ε) ^ m * ε ^ 2 := by
        have := mul_lt_mul_of_pos_left hmain hcoeff_pos
        linarith
      have has1_eq : a + s1 = 1 + δ := by dsimp only [δ]; ring
      have ha_eq : a = 1 - ε := by dsimp only [ε]; ring
      have hs1_eq : s1 = ε + δ := by dsimp only [δ, ε]; ring
      rw [has1_eq, ha_eq, hs1_eq]
      linarith
  linarith

end SendovGap
