/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap.Basic
public import SendovGap.QuarticCert

public import Mathlib.Tactic.LinearCombination

/-!
# SendovGap.CubicAndQuartic

Pure-kernel Lean 4 formalization of:
1. **Theorem 1.1 (Self-Contained Complex Cubic `c_3 = 1 / 3`):**
   - Unconditional `IsValidSendovGapConst 3 (1 / 3)` via the exact Polar SOS identity
     `36 * R^2 * (1 - J_2) = (1 - a^2) * (1 - a)^2 * ((2a - 3)^2 + 15)` (Bernstein `[24, 18, 16]`).
   - Rational closed-unit-disk sharpness family `p_a(z) = (z - a)(z^2 - ((a^2 - 3)/2) z + 1)` (interior root `a`, two unit-circle roots)
     proving `c_3 ≤ 2779/8325` at `a = 999/1000`, `∀ c, IsValidSendovGapConst 3 c → c ≤ 1 / 3`,
     and `sSup { c | IsValidSendovGapConst 3 c } = 1 / 3`.
2. **Theorem 1.2 (5-Line Computer-Free Complex Quartic SOS `c_4 ≥ 1 / 6`):**
   - Unconditional `IsValidSendovGapConst 4 (1 / 6)` via `P_6(a) ≥ 89 > 0`.
3. **Lemmas 2.7–2.8 (`Golden-Quartic` Inequality & Degree-4 Polar Secant Majorant):**
   - Exact division-free polynomial Schur–Cohn inequality (`quartic_golden_identity`)
     `‖conj Pi_ * E2P + CE1_bar * Jt‖ ≤ ‖Pi_‖^2 - ‖Jt‖^2` and degree-4 Polar secant majorant.
4. **Theorem 1.3 (Unconditional Complex Quartic `c_4 ≥ 31 / 100`):**
   - Pure-kernel certification across all `12` exact 1D rational intervals (`q4_cert_piece1`..`12`)
     proving `IsValidSendovGapConst 4 (31 / 100)`, strictly exceeding `1/4`, `59/228`, and `3/10`,
     plus the Two-Channel defeat witness `(99999/100000, 999999/1000000)`.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate
open Polynomial Complex MeasureTheory

namespace SendovGap

/-! ## Theorem 1.1: Self-Contained Complex Cubic (`c_3 = 1 / 3`) -/

/-- Exact cubic scalar-polar SOS identity for `R = 1 - (1/3) a (1 - a)`. -/
theorem cubic_polar_sos_identity (a : ℝ) :
    let R : ℝ := 1 - (1 / 3 : ℝ) * a * (1 - a)
    12 * (3 * R ^ 2 * (1 - a ^ 2) - ((a * R + (1 - a ^ 2)) ^ 3 - (a * R) ^ 3)) =
      (1 - a ^ 2) ^ 2 * (1 - a) ^ 2 * ((2 * a - 3) ^ 2 + 15) := by
  dsimp only; ring

/-- Exact rational Bernstein control polygon of `(2a - 3)^2 + 15 = 24 - 12a + 4a^2` on `[0, 1]`:
`[24, 18, 16]` (minimum `16`). -/
theorem cubic_polar_bernstein_coeffs :
    bernsteinCoeffs01 [24, -12, 4] = [24, 18, 16] := by
  simp [bernsteinCoeffs01, List.range, List.range.loop]
  norm_num

/-- Theorem 1.1 (Upper bound on `r_3(a)`): every monic complex cubic with roots in the
closed unit disk and root `a ∈ [0, 1]` has a critical point within `1 - (1/3) a (1 - a)` of `a`. -/
theorem cubic_sendov_gap_one_third : IsValidSendovGapConst 3 (1 / 3) := by
  intro p a hp
  have ha0 : 0 ≤ a := hp.2.2.2.1
  have ha1 : a ≤ 1 := hp.2.2.2.2.1
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · simpa using satisfiesSendovGap_zero hp
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · simpa using satisfiesSendovGap_one hp
  set R : ℝ := 1 - (1 / 3 : ℝ) * a * (1 - a)
  have hR : 0 < R := by dsimp only [R]; nlinarith
  by_contra hno
  simp only [SatisfiesSendovGap, not_exists, not_and, not_le] at hno
  obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, _, _⟩ := exists_roots_and_crit_tuples (by omega : 1 ≤ 2) hp
  have hd : ∀ j : Fin 2, R ≤ ‖w j - (a : ℂ)‖ := by
    intro j
    have hw_root : p.derivative.IsRoot (w j) := by
      rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    exact (hno (w j) hw_root).le
  have hsc := polar_channel_scalar_bound (by omega : 1 ≤ 2) ha0' ha1' hR hp_fac hp'_fac hz_norm hd
  have hident := cubic_polar_sos_identity a
  dsimp only at hident
  have hrhs_pos : 0 < (1 - a ^ 2) ^ 2 * (1 - a) ^ 2 * ((2 * a - 3) ^ 2 + 15) := by
    have h1 : 0 < 1 - a ^ 2 := by nlinarith
    have h2 : 0 < (1 - a) ^ 2 := sq_pos_of_pos (by linarith)
    have h3 : 0 < (2 * a - 3) ^ 2 + 15 := by positivity
    positivity
  have hcast : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hcast] at hsc
  dsimp only [R] at hsc
  linarith

/-- Explicit rational closed-unit-disk sharpness family for complex cubics (Theorem 1.1; interior root `a ∈ (0, 1)`, two unit-circle roots):
`p_a(z) = (z - a) * (z^2 - ((a^2 - 3)/2) z + 1)`. -/
noncomputable def cubicSharpPoly (a : ℝ) : Polynomial ℂ :=
  (X - C (a : ℂ)) * (X ^ 2 - C ((((a ^ 2 - 3) / 2 : ℝ) : ℂ)) * X + 1)

/-- Helper: every root `z` of a real-coefficient monic quadratic `X^2 - 2u X + 1` with `u^2 < 1`
lies on the unit circle `‖z‖ = 1`. -/
theorem unit_circle_roots_of_quad {u : ℝ} (hu : u ^ 2 < 1) {z : ℂ}
    (hz : (X ^ 2 - C (((2 * u : ℝ) : ℂ)) * X + 1).IsRoot z) :
    ‖z‖ = 1 := by
  have hev : z ^ 2 - ((2 * u : ℝ) : ℂ) * z + 1 = 0 := by
    simpa [Polynomial.IsRoot] using hz
  have hre := congrArg Complex.re hev
  have him := congrArg Complex.im hev
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.zero_re, sq, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.one_im, Complex.zero_im] at hre him
  have him_ne : z.im ≠ 0 := by
    intro h0; rw [h0] at hre; nlinarith [sq_nonneg (z.re - u)]
  have hre_eq : z.re = u := by
    have : 2 * z.im * (z.re - u) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exfalso; exact him_ne (by linarith)
    · linarith
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply, hre_eq]; rw [hre_eq] at hre; nlinarith
  have hsq : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq]
  nlinarith [norm_nonneg z]

/-- `cubicSharpPoly a` satisfies `HasUnitDiskRoots (cubicSharpPoly a) 3 a` for all `a ∈ [0, 1]`. -/
theorem cubicSharpPoly_hasUnitDiskRoots {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    HasUnitDiskRoots (cubicSharpPoly a) 3 a := by
  set Q : Polynomial ℂ := X ^ 2 - C ((((a ^ 2 - 3) / 2 : ℝ) : ℂ)) * X + 1
  have hd : (C ((((a ^ 2 - 3) / 2 : ℝ) : ℂ)) * X).degree < (X ^ 2 : Polynomial ℂ).degree := by
    calc (C ((((a ^ 2 - 3) / 2 : ℝ) : ℂ)) * X).degree
        ≤ (C ((((a ^ 2 - 3) / 2 : ℝ) : ℂ))).degree + X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < (2 : WithBot ℕ) := by decide
      _ = (X ^ 2 : Polynomial ℂ).degree := by simp
  have heq : (X ^ 2 - C ((((a ^ 2 - 3) / 2 : ℝ) : ℂ)) * X).degree = (2 : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hd]; simp
  have hQ_mon : Q.Monic :=
    ((Polynomial.monic_X_pow 2).sub_of_left hd).add_of_left (by rw [heq]; simp)
  have hQ_deg : Q.natDegree = 2 := by
    have hdegQ : Q.degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by rw [heq]; simp), heq]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdegQ
  refine ⟨?_, ?_, by omega, ha0, ha1, ?_, ?_⟩
  · exact (Polynomial.monic_X_sub_C _).mul hQ_mon
  · rw [cubicSharpPoly, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hQ_mon.ne_zero,
      Polynomial.natDegree_X_sub_C, hQ_deg]
  · simp [cubicSharpPoly, Polynomial.IsRoot]
  · intro z hz
    rw [cubicSharpPoly, Polynomial.IsRoot, Polynomial.eval_mul] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · have hza : z = (a : ℂ) := sub_eq_zero.mp (by simpa using h1)
      rw [hza, Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1
    · have hu : ((a ^ 2 - 3) / 4 : ℝ) ^ 2 < 1 := by
        have h1 : -3 ≤ a ^ 2 - 3 := by nlinarith
        have h2 : a ^ 2 - 3 ≤ -2 := by nlinarith
        nlinarith
      have hQeq : Q = X ^ 2 - C (((2 * ((a ^ 2 - 3) / 4 : ℝ) : ℝ) : ℂ)) * X + 1 := by
        have hc : (a ^ 2 - 3) / 2 = 2 * ((a ^ 2 - 3) / 4) := by ring
        simp only [Q, hc]
      exact (unit_circle_roots_of_quad hu (by rw [← hQeq]; exact h2)).le

/-- Exact squared distance from `a` of EVERY critical point of `cubicSharpPoly a` (`a ∈ [0, 1)`):
`‖ζ - a‖^2 = (2 + 3*a + 2*a^2 - a^3) / 6`. -/
theorem cubicSharpPoly_crit_dist_sq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {ζ : ℂ}
    (hζ : (cubicSharpPoly a).derivative.IsRoot ζ) :
    ‖ζ - (a : ℂ)‖ ^ 2 = (2 + 3 * a + 2 * a ^ 2 - a ^ 3) / 6 := by
  set u : ℝ := (a ^ 2 - 3) / 4
  set δ : ℂ := ζ - (a : ℂ)
  have hζ_eq : ζ = (a : ℂ) + δ := by simp [δ]
  have hder : (cubicSharpPoly a).derivative =
      (X ^ 2 - C (((2 * u : ℝ) : ℂ)) * X + 1) +
        (X - C (a : ℂ)) * (2 * X - C (((2 * u : ℝ) : ℂ))) := by
    have h2u : (2 * u : ℝ) = (a ^ 2 - 3) / 2 := by simp only [u]; ring
    simp only [cubicSharpPoly, ← h2u, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_C, Polynomial.derivative_one, Nat.cast_ofNat, mul_one, one_mul,
      sub_zero, zero_mul, zero_add, add_zero, Nat.add_one_sub_one, pow_one, C_ofNat]
  have hδ_eq : 3 * δ ^ 2 + ((4 * (a - u) : ℝ) : ℂ) * δ + ((a ^ 2 - 2 * a * u + 1 : ℝ) : ℂ) = 0 := by
    have hroot : (cubicSharpPoly a).derivative.eval ζ = 0 := hζ
    rw [hder, hζ_eq] at hroot
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat] at hroot
    push_cast at hroot ⊢
    linear_combination hroot
  have hre := congrArg Complex.re hδ_eq
  have him := congrArg Complex.im hδ_eq
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, sq, Complex.add_im, Complex.mul_im,
    Complex.zero_im, add_zero] at hre him
  have hdisc_neg : 4 * (a - u) ^ 2 - 3 * (a ^ 2 - 2 * a * u + 1) =
      -((1 - a) ^ 2 * (3 - a ^ 2)) / 4 := by simp only [u]; ring
  have hdisc_lt : 4 * (a - u) ^ 2 - 3 * (a ^ 2 - 2 * a * u + 1) < 0 := by
    rw [hdisc_neg]
    have h1 : 0 < (1 - a) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 < 3 - a ^ 2 := by nlinarith
    nlinarith
  have him_ne : δ.im ≠ 0 := by
    intro h0; rw [h0] at hre; nlinarith [sq_nonneg (3 * δ.re + 2 * (a - u))]
  have hre_eq : 3 * δ.re = -2 * (a - u) := by
    have hfac : δ.im * (6 * δ.re + 4 * (a - u)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd h1 him_ne
    · linarith
  have hnsq : Complex.normSq δ = (a ^ 2 - 2 * a * u + 1) / 3 := by
    rw [Complex.normSq_apply]
    have h1 : 3 * (δ.re * δ.re + δ.im * δ.im) = a ^ 2 - 2 * a * u + 1 := by
      have hre2 : 6 * (δ.re * δ.re) + 4 * (a - u) * δ.re = 0 := by
        linear_combination 2 * δ.re * hre_eq
      linarith [hre, hre2]
    linarith
  have heq_val : (a ^ 2 - 2 * a * u + 1) / 3 = (2 + 3 * a + 2 * a ^ 2 - a ^ 3) / 6 := by
    simp only [u]; ring
  rw [← Complex.normSq_eq_norm_sq, hnsq, heq_val]

/-- Concrete rational cubic sharpness witness at `a = 999 / 1000` (Theorem 1.1):
`c_3 ≤ 2779 / 8325`. -/
theorem cubic_sharpness_at_999_1000 (c : ℝ) (hc : IsValidSendovGapConst 3 c) :
    c ≤ 2779 / 8325 := by
  set a : ℝ := 999 / 1000
  have hp := cubicSharpPoly_hasUnitDiskRoots (a := a) (by norm_num [a]) (by norm_num [a])
  obtain ⟨ζ, hζ, hle⟩ := hc (cubicSharpPoly a) a hp
  have hdist2 := cubicSharpPoly_crit_dist_sq (a := a) (by norm_num [a]) (by norm_num [a]) hζ
  have hR_lo : (99966652 / 100000000 : ℝ) ≤ ‖ζ - (a : ℂ)‖ := by
    have hsq : (99966652 / 100000000 : ℝ) ^ 2 ≤ ‖ζ - (a : ℂ)‖ ^ 2 := by
      rw [hdist2]; norm_num [a]
    nlinarith [norm_nonneg (ζ - (a : ℂ))]
  have h1 : (99966652 / 100000000 : ℝ) ≤ 1 - c * a * (1 - a) := hR_lo.trans hle
  norm_num [a] at h1
  linarith

/-- Asymptotic sharpness of `c_3 = 1 / 3` (Theorem 1.1):
no constant `c > 1 / 3` is valid across all complex cubics. -/
theorem cubic_sendov_gap_le_one_third (c : ℝ) (hc : IsValidSendovGapConst 3 c) :
    c ≤ 1 / 3 := by
  by_contra hgt; push Not at hgt
  set δ : ℝ := c - 1 / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set ε : ℝ := min (1 / 2) (δ / (1 + (2 * c + c ^ 2) + 2 * c ^ 2 + c ^ 2 + 1))
  have hden_pos : 0 < 1 + (2 * c + c ^ 2) + 2 * c ^ 2 + c ^ 2 + 1 := by
    have : 0 < c := by linarith
    nlinarith
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hden_pos)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_div : ε ≤ δ / (1 + (2 * c + c ^ 2) + 2 * c ^ 2 + c ^ 2 + 1) := min_le_right _ _
  set a : ℝ := 1 - ε
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have hp := cubicSharpPoly_hasUnitDiskRoots ha0 ha1.le
  obtain ⟨ζ, hζ, hle⟩ := hc (cubicSharpPoly a) a hp
  have hdist2 := cubicSharpPoly_crit_dist_sq ha0 ha1 hζ
  have hdiff_id : (2 + 3 * a + 2 * a ^ 2 - a ^ 3) / 6 - (1 - c * a * (1 - a)) ^ 2 =
      ε * (2 * δ - (2 * c + c ^ 2 + 1 / 6) * ε + (2 * c ^ 2 + 1 / 6) * ε ^ 2 - c ^ 2 * ε ^ 3) := by
    simp only [a, δ]; ring
  have hbound : (2 * c + c ^ 2 + 1 / 6) * ε - (2 * c ^ 2 + 1 / 6) * ε ^ 2 + c ^ 2 * ε ^ 3 < 2 * δ := by
    have hc_pos : 0 < c := by linarith
    have hε2 : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
    have h2 : 0 ≤ (2 * c ^ 2 + 1 / 6) * ε ^ 2 := by positivity
    have h3 : c ^ 2 * ε ^ 3 ≤ c ^ 2 * ε := by nlinarith [sq_nonneg c]
    have h4 : ((2 * c + c ^ 2 + 1 / 6) + c ^ 2) * ε ≤ δ := by
      have hm := (le_div_iff₀ hden_pos).mp hε_le_div; nlinarith
    linarith
  have hstrict : (1 - c * a * (1 - a)) ^ 2 < ‖ζ - (a : ℂ)‖ ^ 2 := by
    rw [hdist2]
    have hpos : 0 < ε * (2 * δ - (2 * c + c ^ 2 + 1 / 6) * ε + (2 * c ^ 2 + 1 / 6) * ε ^ 2 - c ^ 2 * ε ^ 3) :=
      mul_pos hε_pos (by linarith)
    linarith
  have hR_nonneg : 0 ≤ 1 - c * a * (1 - a) := le_trans (norm_nonneg _) hle
  nlinarith [norm_nonneg (ζ - (a : ℂ))]

/-- Theorem 1.1 combined exact characterization: `sSup { c | IsValidSendovGapConst 3 c } = 1 / 3`. -/
theorem cubic_sendov_gap_exact : sSup { c : ℝ | IsValidSendovGapConst 3 c } = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨1 / 3, cubic_sendov_gap_one_third⟩ cubic_sendov_gap_le_one_third
  · exact le_csSup ⟨1 / 3, cubic_sendov_gap_le_one_third⟩ cubic_sendov_gap_one_third

/-! ## Theorem 1.2: 5-Line Computer-Free Complex Quartic SOS (`c_4 ≥ 1 / 6`) -/

/-- Exact quartic scalar-polar SOS identity for `R = 1 - (1/6) a (1 - a)`. -/
theorem quartic_scalar_polar_sos_identity (a : ℝ) :
    let R : ℝ := 1 - (1 / 6 : ℝ) * a * (1 - a)
    216 * (4 * R ^ 3 * (1 - a ^ 2) - ((a * R + (1 - a ^ 2)) ^ 4 - (a * R) ^ 4)) =
      4 * (1 - a ^ 2) * (1 - a) ^ 3 * (a ^ 6 - 9 * a ^ 5 + 45 * a ^ 4 - 73 * a ^ 3 + 162 * a + 162) := by
  dsimp only; ring

/-- `P_6(a) = a^6 - 9 a^5 + 45 a^4 - 73 a^3 + 162 a + 162 ≥ 89 > 0` for all `a ∈ [0, 1]`. -/
theorem quartic_P6_ge_89 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (89 : ℝ) ≤ a ^ 6 - 9 * a ^ 5 + 45 * a ^ 4 - 73 * a ^ 3 + 162 * a + 162 := by
  have hid : a ^ 6 - 9 * a ^ 5 + 45 * a ^ 4 - 73 * a ^ 3 + 162 * a + 162 =
      a ^ 6 + 9 * a ^ 4 * (5 - a) + 73 * (1 - a ^ 3) + 162 * a + 89 := by ring
  rw [hid]
  have h1 : 0 ≤ a ^ 6 := by positivity
  have h2 : 0 ≤ 9 * a ^ 4 * (5 - a) := mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ 73 * (1 - a ^ 3) := mul_nonneg (by norm_num) (by nlinarith [sq_nonneg a])
  linarith

/-- Theorem 1.2 (Computer-Free Complex Quartic SOS):
`IsValidSendovGapConst 4 (1 / 6)` across all complex quartics. -/
theorem quartic_sendov_gap_one_sixth : IsValidSendovGapConst 4 (1 / 6) := by
  intro p a hp
  have ha0 : 0 ≤ a := hp.2.2.2.1
  have ha1 : a ≤ 1 := hp.2.2.2.2.1
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · simpa using satisfiesSendovGap_zero hp
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · simpa using satisfiesSendovGap_one hp
  set R : ℝ := 1 - (1 / 6 : ℝ) * a * (1 - a)
  have hR : 0 < R := by dsimp only [R]; nlinarith
  by_contra hno
  simp only [SatisfiesSendovGap, not_exists, not_and, not_le] at hno
  obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, _, _⟩ := exists_roots_and_crit_tuples (by omega : 1 ≤ 3) hp
  have hd : ∀ j : Fin 3, R ≤ ‖w j - (a : ℂ)‖ := by
    intro j
    have hw_root : p.derivative.IsRoot (w j) := by
      rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    exact (hno (w j) hw_root).le
  have hsc := polar_channel_scalar_bound (by omega : 1 ≤ 3) ha0' ha1' hR hp_fac hp'_fac hz_norm hd
  have hident := quartic_scalar_polar_sos_identity a
  dsimp only at hident
  have hP6 := quartic_P6_ge_89 ha0 ha1
  have hrhs_pos : 0 < 4 * (1 - a ^ 2) * (1 - a) ^ 3 *
      (a ^ 6 - 9 * a ^ 5 + 45 * a ^ 4 - 73 * a ^ 3 + 162 * a + 162) := by
    have h1 : 0 < 1 - a ^ 2 := by nlinarith
    have h2 : 0 < (1 - a) ^ 3 := pow_pos (by linarith) 3
    positivity
  have hcast : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
  rw [hcast] at hsc
  dsimp only [R] at hsc
  linarith

/-! ## Lemmas 2.7–2.8: `Golden-Quartic` Inequality & Degree-4 Polar Secant Majorant -/

/-- Lemma 2.7 (Exact Division-Free Quartic `Golden-Quartic` Inequality, `quartic_golden_identity`). -/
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
  intro q μ₁ μ₂ Pi_ Jt E2P CE1_bar
  have hw_ne : ∀ j : Fin 3, (a : ℂ) - w j ≠ 0 := by
    intro j h0
    have : ‖w j - (a : ℂ)‖ = 0 := by rw [norm_sub_rev, h0, norm_zero]
    linarith [hd j]
  set e₁ : ℂ := z 0 + z 1 + z 2
  set e₂ : ℂ := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
  set e₃ : ℂ := z 0 * z 1 * z 2
  set δ : Fin 3 → ℂ := fun j => w j - (a : ℂ)
  set σ₁ : ℂ := δ 0 + δ 1 + δ 2
  set σ₂ : ℂ := δ 0 * δ 1 + δ 1 * δ 2 + δ 2 * δ 0
  set σ₃ : ℂ := δ 0 * δ 1 * δ 2
  have hQ_exp : (∏ k : Fin 3, (X - C (z k))) = X ^ 3 - C e₁ * X ^ 2 + C e₂ * X - C e₃ := by
    rw [Fin.prod_univ_three]; simp only [e₁, e₂, e₃, map_add, map_mul]; ring
  have hp'_z : p.derivative =
      C (4 : ℂ) * X ^ 3 - C (3 * ((a : ℂ) + e₁)) * X ^ 2 +
        C (2 * ((a : ℂ) * e₁ + e₂)) * X - C ((a : ℂ) * e₂ + e₃) := by
    rw [hp, hQ_exp]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_ofNat, mul_one, one_mul,
      sub_zero, map_add, map_mul, map_ofNat]
    ring
  have hp'_w : p.derivative =
      C (4 : ℂ) * X ^ 3 - C (4 * (3 * (a : ℂ) + σ₁)) * X ^ 2 +
        C (4 * (3 * (a : ℂ) ^ 2 + 2 * (a : ℂ) * σ₁ + σ₂)) * X -
        C (4 * ((a : ℂ) ^ 3 + (a : ℂ) ^ 2 * σ₁ + (a : ℂ) * σ₂ + σ₃)) := by
    rw [hp', Fin.prod_univ_three]
    have hw_eq : ∀ j : Fin 3, w j = (a : ℂ) + δ j := fun j => by simp [δ]
    rw [hw_eq 0, hw_eq 1, hw_eq 2]
    simp only [σ₁, σ₂, σ₃, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hcoeff_eq := hp'_z.symm.trans hp'_w
  have hc2 : 3 * ((a : ℂ) + e₁) = 4 * (3 * (a : ℂ) + σ₁) := by
    have h := congrArg (fun f : Polynomial ℂ => f.coeff 2) hcoeff_eq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; exact h
  have hc1 : 2 * ((a : ℂ) * e₁ + e₂) = 4 * (3 * (a : ℂ) ^ 2 + 2 * (a : ℂ) * σ₁ + σ₂) := by
    have h := congrArg (fun f : Polynomial ℂ => f.coeff 1) hcoeff_eq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; linear_combination h
  have hc0 : (a : ℂ) * e₂ + e₃ = 4 * ((a : ℂ) ^ 3 + (a : ℂ) ^ 2 * σ₁ + (a : ℂ) * σ₂ + σ₃) := by
    have h := congrArg (fun f : Polynomial ℂ => f.coeff 0) hcoeff_eq
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; linear_combination -h
  have he1 : e₁ = 3 * (a : ℂ) + (4 / 3 : ℂ) * σ₁ := by linear_combination hc2 / 3
  have he2 : e₂ = 3 * (a : ℂ) ^ 2 + (8 / 3 : ℂ) * (a : ℂ) * σ₁ + 2 * σ₂ := by
    linear_combination hc1 / 2 - (a : ℂ) * he1
  have he3 : e₃ = (a : ℂ) ^ 3 + (4 / 3 : ℂ) * (a : ℂ) ^ 2 * σ₁ + 2 * (a : ℂ) * σ₂ + 4 * σ₃ := by
    linear_combination hc0 - (a : ℂ) * he2
  have hδq : ∀ j : Fin 3, δ j * q j = -(R : ℂ) := by
    intro j; simp only [δ, q]; field_simp [hw_ne j]; ring
  have hPi_σ3 : Pi_ * σ₃ = -(R : ℂ) ^ 3 := by
    calc Pi_ * σ₃ = (δ 0 * q 0) * (δ 1 * q 1) * (δ 2 * q 2) := by simp only [Pi_, σ₃]; ring
      _ = (-(R : ℂ)) * (-(R : ℂ)) * (-(R : ℂ)) := by rw [hδq 0, hδq 1, hδq 2]
      _ = -(R : ℂ) ^ 3 := by ring
  have hPi_σ2 : Pi_ * σ₂ = 3 * (R : ℂ) ^ 2 * μ₁ := by
    calc Pi_ * σ₂ = q 2 * (δ 0 * q 0) * (δ 1 * q 1) + q 0 * (δ 1 * q 1) * (δ 2 * q 2) +
          q 1 * (δ 2 * q 2) * (δ 0 * q 0) := by simp only [Pi_, σ₂]; ring
      _ = q 2 * (-(R : ℂ)) * (-(R : ℂ)) + q 0 * (-(R : ℂ)) * (-(R : ℂ)) +
          q 1 * (-(R : ℂ)) * (-(R : ℂ)) := by rw [hδq 0, hδq 1, hδq 2]
      _ = 3 * (R : ℂ) ^ 2 * μ₁ := by simp only [μ₁]; ring
  have hPi_σ1 : Pi_ * σ₁ = -3 * (R : ℂ) * μ₂ := by
    calc Pi_ * σ₁ = q 1 * q 2 * (δ 0 * q 0) + q 2 * q 0 * (δ 1 * q 1) +
          q 0 * q 1 * (δ 2 * q 2) := by simp only [Pi_, σ₁]; ring
      _ = q 1 * q 2 * (-(R : ℂ)) + q 2 * q 0 * (-(R : ℂ)) +
          q 0 * q 1 * (-(R : ℂ)) := by rw [hδq 0, hδq 1, hδq 2]
      _ = -3 * (R : ℂ) * μ₂ := by simp only [μ₂]; ring
  have hJt_eq : Jt = -Pi_ * e₃ := by
    rw [he3]
    linear_combination (a : ℂ) ^ 2 * (4 / 3 : ℂ) * hPi_σ1 + 2 * (a : ℂ) * hPi_σ2 + 4 * hPi_σ3
  have hE2P_eq : E2P = Pi_ * e₂ := by
    rw [he2]
    linear_combination -(8 / 3 : ℂ) * (a : ℂ) * hPi_σ1 - 2 * hPi_σ2
  have hCE1_eq : CE1_bar = conj Pi_ * conj e₁ := by
    have hpre : Pi_ * e₁ = 3 * (a : ℂ) * Pi_ - 4 * (R : ℂ) * μ₂ := by
      rw [he1]; linear_combination (4 / 3 : ℂ) * hPi_σ1
    have hconj := congrArg (starRingEnd ℂ) hpre
    simpa [CE1_bar, map_mul, map_sub, map_ofNat, Complex.conj_ofReal] using hconj.symm
  have hsc2 := cohn_SC2_general z hz
  have he1_sum : ∑ j : Fin 3, z j = e₁ := by simp [e₁, Fin.sum_univ_three]
  have he3_prod : ∏ j : Fin 3, z j = e₃ := by simp [e₃, Fin.prod_univ_three]
  have he2_sum : (∑ j : Fin 3, ∏ k ∈ Finset.univ.erase j, z k) = e₂ := by
    rw [Fin.sum_univ_three]
    have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [h0, h1, h2]
    simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), e₂]
    ring
  rw [he1_sum, he2_sum, he3_prod] at hsc2
  have hlhs_fac : conj Pi_ * E2P + CE1_bar * Jt = (conj Pi_ * Pi_) * (e₂ - conj e₁ * e₃) := by
    rw [hE2P_eq, hCE1_eq, hJt_eq]; ring
  have hnorm_fac : ‖conj Pi_ * E2P + CE1_bar * Jt‖ = ‖Pi_‖ ^ 2 * ‖e₂ - conj e₁ * e₃‖ := by
    rw [hlhs_fac, norm_mul, norm_mul, Complex.norm_conj, sq]
  have hJt_norm : ‖Jt‖ ^ 2 = ‖Pi_‖ ^ 2 * ‖e₃‖ ^ 2 := by
    rw [hJt_eq, norm_mul, norm_neg, mul_pow]
  rw [hnorm_fac, hJt_norm]
  have hmul := mul_le_mul_of_nonneg_left hsc2 (sq_nonneg ‖Pi_‖)
  linarith

/-- Lemma 2.8 pointwise algebra: for `A > 0` and `0 ≤ δ ≤ A^2`,
`(A^2 - δ)^(3/2) ≤ A^3 - (3/2) A δ + δ^2 / (2 A)`. -/
theorem rpow_three_halves_secant_le {A δ : ℝ} (hA : 0 < A) (_hδ0 : 0 ≤ δ) (hδA : δ ≤ A ^ 2) :
    (A ^ 2 - δ) ^ ((3 : ℝ) / 2) ≤ A ^ 3 - (3 / 2 : ℝ) * A * δ + δ ^ 2 / (2 * A) := by
  have hbase_nn : 0 ≤ A ^ 2 - δ := by linarith
  have hrhs_pos : 0 ≤ A ^ 3 - (3 / 2 : ℝ) * A * δ + δ ^ 2 / (2 * A) := by
    have hid : A ^ 3 - (3 / 2 : ℝ) * A * δ + δ ^ 2 / (2 * A) =
        (A / 2) * (A ^ 2 - δ) + (A ^ 2 - δ) ^ 2 / (2 * A) := by
      field_simp [hA.ne']; ring
    rw [hid]
    have h1 : 0 ≤ (A / 2) * (A ^ 2 - δ) := mul_nonneg (by linarith) hbase_nn
    have h2 : 0 ≤ (A ^ 2 - δ) ^ 2 / (2 * A) := div_nonneg (by positivity) (by linarith)
    linarith
  have hsq_le : ((A ^ 2 - δ) ^ ((3 : ℝ) / 2)) ^ 2 ≤
      (A ^ 3 - (3 / 2 : ℝ) * A * δ + δ ^ 2 / (2 * A)) ^ 2 := by
    have hlhs_sq : ((A ^ 2 - δ) ^ ((3 : ℝ) / 2)) ^ 2 = (A ^ 2 - δ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_nn]
      have : ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    rw [hlhs_sq]
    have hid : (A ^ 3 - (3 / 2 : ℝ) * A * δ + δ ^ 2 / (2 * A)) ^ 2 - (A ^ 2 - δ) ^ 3 =
        (δ * (A ^ 2 - δ) / (2 * A)) ^ 2 := by
      field_simp [hA.ne']; ring
    have hgap : 0 ≤ (δ * (A ^ 2 - δ) / (2 * A)) ^ 2 := sq_nonneg _
    linarith
  nlinarith [Real.rpow_nonneg hbase_nn ((3 : ℝ) / 2)]

/-- Lemma 2.8 (Degree-4 Polar Secant Majorant, cleared-denominator form). -/
theorem quartic_polar_secant_majorant {a R xt : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R) (hx0 : -1 ≤ xt) (hx1 : xt ≤ 1)
    (hint : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((3 : ℝ) / 2)) :
    12 * R ^ 3 * (1 - a ^ 3) ≤
      18 * a ^ 2 * R ^ 2 * (1 - a ^ 2) * xt +
        12 * a * R * (1 - a ^ 2) ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) +
        3 * (1 - a ^ 2) ^ 3 := by
  set s₁ : ℝ := (1 - a ^ 2) / R
  have hs1_pos : 0 < s₁ := div_pos (by nlinarith) hR
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (polarQuad a R xt t) ^ ((3 : ℝ) / 2) ≤
        (a + s₁ * t) ^ 3 - (3 / 2 : ℝ) * (a + s₁ * t) * (2 * a * s₁ * (1 - xt) * t) +
          2 * a * s₁ ^ 2 * (1 - xt) ^ 2 * t ^ 2 := by
    intro t ht
    set A : ℝ := a + s₁ * t
    set δ : ℝ := 2 * a * s₁ * (1 - xt) * t
    have hA_ge : a ≤ A := by simp only [A]; nlinarith [ht.1]
    have hA_pos : 0 < A := lt_of_lt_of_le ha0 hA_ge
    have hδ0 : 0 ≤ δ := by
      have h1x : 0 ≤ 1 - xt := by linarith
      have ht0 : 0 ≤ t := ht.1
      simp only [δ]; positivity
    have hPeq : polarQuad a R xt t = A ^ 2 - δ := by simp only [polarQuad, A, δ, s₁]; ring
    have hδA : δ ≤ A ^ 2 := by linarith [polarQuad_nonneg hR ha0.le ha1.le ht.1 hx0]
    have hsec := rpow_three_halves_secant_le hA_pos hδ0 hδA
    have hdiv : δ ^ 2 / (2 * A) ≤ 2 * a * s₁ ^ 2 * (1 - xt) ^ 2 * t ^ 2 := by
      have h1 : δ ^ 2 / (2 * A) ≤ δ ^ 2 / (2 * a) :=
        div_le_div_of_nonneg_left (sq_nonneg δ) (by linarith) (by linarith)
      have h2 : δ ^ 2 / (2 * a) = 2 * a * s₁ ^ 2 * (1 - xt) ^ 2 * t ^ 2 := by
        simp only [δ]; field_simp [ha0.ne']
      linarith
    rw [hPeq]; linarith
  have hpoly_int : ∫ t in (0 : ℝ)..1,
      ((a + s₁ * t) ^ 3 - (3 / 2 : ℝ) * (a + s₁ * t) * (2 * a * s₁ * (1 - xt) * t) +
        2 * a * s₁ ^ 2 * (1 - xt) ^ 2 * t ^ 2) =
      a ^ 3 + (3 / 2 : ℝ) * a ^ 2 * s₁ * xt +
        a * s₁ ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) + (1 / 4 : ℝ) * s₁ ^ 3 := by
    let F : ℝ → ℝ := fun t =>
      a ^ 3 * t + (3 / 2 : ℝ) * a ^ 2 * s₁ * xt * t ^ 2 +
        a * s₁ ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) * t ^ 3 + (1 / 4 : ℝ) * s₁ ^ 3 * t ^ 4
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((a + s₁ * t) ^ 3 - (3 / 2 : ℝ) * (a + s₁ * t) * (2 * a * s₁ * (1 - xt) * t) +
          2 * a * s₁ ^ 2 * (1 - xt) ^ 2 * t ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => a ^ 3 * u) (a ^ 3) t := by
        simpa using (hasDerivAt_id t).const_mul (a ^ 3)
      have h2 : HasDerivAt (fun u : ℝ => (3 / 2 : ℝ) * a ^ 2 * s₁ * xt * u ^ 2)
          ((3 / 2 : ℝ) * a ^ 2 * s₁ * xt * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul ((3 / 2 : ℝ) * a ^ 2 * s₁ * xt))
      have h3 : HasDerivAt (fun u : ℝ => a * s₁ ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) * u ^ 3)
          (a * s₁ ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) * (3 * t ^ 2)) t := by
        simpa using ((hasDerivAt_pow 3 t).const_mul (a * s₁ ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2)))
      have h4 : HasDerivAt (fun u : ℝ => (1 / 4 : ℝ) * s₁ ^ 3 * u ^ 4)
          ((1 / 4 : ℝ) * s₁ ^ 3 * (4 * t ^ 3)) t := by
        simpa using ((hasDerivAt_pow 4 t).const_mul ((1 / 4 : ℝ) * s₁ ^ 3))
      convert ((h1.add h2).add h3).add h4 using 1
      ring
    have hcont : Continuous (fun t : ℝ =>
        (a + s₁ * t) ^ 3 - (3 / 2 : ℝ) * (a + s₁ * t) * (2 * a * s₁ * (1 - xt) * t) +
          2 * a * s₁ ^ 2 * (1 - xt) ^ 2 * t ^ 2) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [hftc]; simp only [F]; ring
  have hmono : ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((3 : ℝ) / 2) ≤
      a ^ 3 + (3 / 2 : ℝ) * a ^ 2 * s₁ * xt +
        a * s₁ ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) + (1 / 4 : ℝ) * s₁ ^ 3 := by
    rw [← hpoly_int]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ hpt
    · have hc : Continuous (fun t : ℝ => polarQuad a R xt t) := by unfold polarQuad; fun_prop
      exact (hc.rpow_const fun _ => Or.inr (by norm_num)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (a + s₁ * t) ^ 3 - (3 / 2 : ℝ) * (a + s₁ * t) * (2 * a * s₁ * (1 - xt) * t) +
          2 * a * s₁ ^ 2 * (1 - xt) ^ 2 * t ^ 2).intervalIntegrable 0 1
  have h1le := hint.trans hmono
  have hmul := mul_le_mul_of_nonneg_left h1le (by positivity : 0 ≤ 12 * R ^ 3)
  have hclear : 12 * R ^ 3 * (a ^ 3 + (3 / 2 : ℝ) * a ^ 2 * s₁ * xt +
        a * s₁ ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) + (1 / 4 : ℝ) * s₁ ^ 3) =
      12 * R ^ 3 * a ^ 3 + 18 * a ^ 2 * R ^ 2 * (1 - a ^ 2) * xt +
        12 * a * R * (1 - a ^ 2) ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) +
        3 * (1 - a ^ 2) ^ 3 := by
    simp only [s₁]; field_simp [hR.ne']; ring
  linarith

/-- Monotone Polar secant specialization at an upper cut `xt ≤ xt_cut ≤ 1`:
monotonicity of `polarQuad` is applied BEFORE the secant bound! -/
theorem quartic_polar_secant_at_cut {a R xt xt_cut : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R)
    (hx0 : -1 ≤ xt) (hcut : xt ≤ xt_cut) (hcut1 : xt_cut ≤ 1)
    (hint : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((3 : ℝ) / 2)) :
    12 * R ^ 3 * (1 - a ^ 3) ≤
      18 * a ^ 2 * R ^ 2 * (1 - a ^ 2) * xt_cut +
        12 * a * R * (1 - a ^ 2) ^ 2 * (xt_cut + (2 / 3 : ℝ) * (1 - xt_cut) ^ 2) +
        3 * (1 - a ^ 2) ^ 3 := by
  have hmono : ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((3 : ℝ) / 2) ≤
      ∫ t in (0 : ℝ)..1, (polarQuad a R xt_cut t) ^ ((3 : ℝ) / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht => ?_
    · have hc : Continuous (fun t : ℝ => polarQuad a R xt t) := by unfold polarQuad; fun_prop
      exact (hc.rpow_const fun _ => Or.inr (by norm_num)).intervalIntegrable 0 1
    · have hc : Continuous (fun t : ℝ => polarQuad a R xt_cut t) := by unfold polarQuad; fun_prop
      exact (hc.rpow_const fun _ => Or.inr (by norm_num)).intervalIntegrable 0 1
    · exact Real.rpow_le_rpow (polarQuad_nonneg hR ha0.le ha1.le ht.1 hx0)
        (polarQuad_mono_x hR ha0.le ha1.le ht.1 hcut) (by norm_num)
  exact quartic_polar_secant_majorant ha0 ha1 hR (hx0.trans hcut) hcut1 (hint.trans hmono)

/-- Exact quartic (`n = 4`) cleared-denominator Origin inequality evaluated at a lower cut `xt_cut ≤ xt`. -/
theorem quartic_origin_poly_at_cut {p : Polynomial ℂ} {a R xt_cut : ℝ} {z w : Fin 3 → ℂ}
    (ha0 : 0 < a) (haR : a < R) (hR1 : R ≤ 1)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin 3, (X - C (z k)))
    (hp' : p.derivative = C (4 : ℂ) * ∏ j : Fin 3, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1) (hd : ∀ j, R ≤ ‖w j - (a : ℂ)‖)
    (hxt_ge : xt_cut ≤ (((1 / 3 : ℝ) : ℂ) * ∑ j : Fin 3, (R : ℂ) / ((a : ℂ) - w j)).re)
    (hBR : 0 ≤ a * (4 * R ^ 2 - 3))
    (hDp : 0 < (3 * a ^ 2 + 1) * R - a * (4 * R ^ 2 - 3))
    (hcJ : 0 < 3 * ((3 * a ^ 2 + 1) * R - a * (4 * R ^ 2 - 3)) - 8 * a * R) :
    let A : ℝ := 3 * a ^ 2 + 1
    let BR : ℝ := a * (4 * R ^ 2 - 3)
    let Dp : ℝ := A * R - BR
    let KR_num : ℝ := Dp ^ 2 + A * BR * R * (1 - xt_cut)
    let RI_orig : ℝ := 6 * R ^ 2 * a ^ 2 - 8 * R * a ^ 3 * xt_cut + 3 * a ^ 4
    4 * Dp * R ^ 4 ≤ KR_num + Dp * RI_orig := by
  intro A BR Dp KR_num RI_orig
  have hR : 0 < R := lt_trans ha0 haR
  have horig := origin_channel_exact (m := 3) (by omega) ha0 haR hR1 hp (by simpa using hp') hz hd
  set qt : Fin 3 → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
  set mu : ℂ := ((1 / (3 : ℝ) : ℝ) : ℂ) * ∑ j : Fin 3, qt j
  set xt : ℝ := mu.re
  set yt : ℝ := mu.im
  set Jt : ℂ := (∏ j : Fin 3, qt j) * (∏ k : Fin 3, z k)
  have hq_norm : ∀ j : Fin 3, ‖qt j‖ ≤ 1 := by
    intro j
    simp only [qt, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [div_le_one (by rw [norm_sub_rev]; linarith [hd j]), norm_sub_rev]
    exact hd j
  have hmu_norm : ‖mu‖ ≤ 1 := by
    simp only [mu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hsum : ‖∑ j : Fin 3, qt j‖ ≤ 3 :=
      (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hq_norm j)
    linarith
  have hxy : xt ^ 2 + yt ^ 2 ≤ 1 := by
    have h1 := Complex.normSq_eq_norm_sq mu
    rw [Complex.normSq_apply] at h1
    nlinarith [hmu_norm, norm_nonneg mu]
  have hJ1 : ‖Jt‖ ≤ 1 := by
    simp only [Jt, norm_mul, norm_prod]
    have h1 : ∏ j : Fin 3, ‖qt j‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hq_norm j)
    have h2 : ∏ k : Fin 3, ‖z k‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hz k)
    nlinarith [Finset.prod_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => norm_nonneg (qt j),
      Finset.prod_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => norm_nonneg (z k)]
  have hA_eq : originA (3 + 1) a = A := by unfold originA; simp [A]
  have hB_eq : originB (3 + 1) a R = BR / R := by
    unfold originB; simp only [BR]; push_cast; field_simp [hR.ne']
  have hAB_eq : originA (3 + 1) a - originB (3 + 1) a R = Dp / R := by
    rw [hA_eq, hB_eq]; simp only [Dp]; field_simp [hR.ne']
  have hW_norm : ‖((originA (3 + 1) a : ℝ) : ℂ) - ((originB (3 + 1) a R : ℝ) : ℂ) * mu‖ =
      Real.sqrt ((originA (3 + 1) a - originB (3 + 1) a R * xt) ^ 2 +
        (originB (3 + 1) a R * yt) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_sub, xt, yt]
    congr 1; ring
  have htan := origin_channel_tangent_elim hxy (norm_nonneg Jt) hJ1
    (by rw [hA_eq]; positivity : 0 ≤ originA (3 + 1) a)
    (by rw [hB_eq]; exact div_nonneg hBR hR.le : 0 ≤ originB (3 + 1) a R)
    (by rw [hAB_eq]; exact div_pos hDp hR : 0 < originA (3 + 1) a - originB (3 + 1) a R)
    (by positivity : 0 ≤ a * ((3 + 1 : ℕ) : ℝ) / (3 : ℝ))
    (by rw [hAB_eq, le_div_iff₀ hR]; push_cast; linarith :
      2 * (a * ((3 + 1 : ℕ) : ℝ) / (3 : ℝ)) ≤ originA (3 + 1) a - originB (3 + 1) a R)
  have hint_eval : ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((3 - 1 : ℕ) : ℝ) / 2) =
      1 / 2 - (2 / 3 : ℝ) * (a / R) * xt + (1 / 4 : ℝ) * (a / R) ^ 2 := by
    have hexp : (((3 - 1 : ℕ) : ℝ) / 2) = 1 := by norm_num
    simp only [hexp, Real.rpow_one, originQuad]
    let F : ℝ → ℝ := fun t => (1 / 2 : ℝ) * t ^ 2 - (2 / 3 : ℝ) * (a / R) * xt * t ^ 3 +
      (1 / 4 : ℝ) * (a / R) ^ 2 * t ^ 4
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (t * (1 - 2 * (a / R) * xt * t + (a / R) ^ 2 * t ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2) ((1 / 2 : ℝ) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * (a / R) * xt * u ^ 3)
          ((2 / 3 : ℝ) * (a / R) * xt * (3 * t ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).const_mul ((2 / 3 : ℝ) * (a / R) * xt)
      have h3 : HasDerivAt (fun u : ℝ => (1 / 4 : ℝ) * (a / R) ^ 2 * u ^ 4)
          ((1 / 4 : ℝ) * (a / R) ^ 2 * (4 * t ^ 3)) t := by
        simpa using (hasDerivAt_pow 4 t).const_mul ((1 / 4 : ℝ) * (a / R) ^ 2)
      convert (h1.sub h2).add h3 using 1; ring
    have hcont : Continuous (fun t : ℝ => t * (1 - 2 * (a / R) * xt * t + (a / R) ^ 2 * t ^ 2)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp only [F]; ring
  dsimp only at horig
  change ((3 + 1 : ℕ) : ℝ) * R ^ 3 ≤
    ‖Jt‖ * ‖((originA (3 + 1) a : ℝ) : ℂ) - ((originB (3 + 1) a R : ℝ) : ℂ) * mu‖ +
    (a * ((3 + 1 : ℕ) : ℝ) / (3 : ℝ)) * (1 - ‖Jt‖ ^ 2) +
    ((3 + 1 : ℕ) : ℝ) * (3 : ℝ) * R ^ 3 * (a / R) ^ 2 *
      ∫ t in (0 : ℝ)..1, t * (originQuad a R xt t) ^ (((3 - 1 : ℕ) : ℝ) / 2) at horig
  rw [hW_norm, hint_eval] at horig
  have hcomb : 4 * R ^ 3 ≤
      ((originA (3 + 1) a - originB (3 + 1) a R) +
        originA (3 + 1) a * originB (3 + 1) a R * (1 - xt) / (originA (3 + 1) a - originB (3 + 1) a R)) +
      12 * R ^ 3 * (a / R) ^ 2 * (1 / 2 - (2 / 3 : ℝ) * (a / R) * xt + (1 / 4 : ℝ) * (a / R) ^ 2) := by
    have h4 : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at horig; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (mul_pos hR hDp).le
  have hDp_ne : Dp ≠ 0 := hDp.ne'
  have hclear_rhs : R * Dp * (((originA (3 + 1) a - originB (3 + 1) a R) +
        originA (3 + 1) a * originB (3 + 1) a R * (1 - xt) / (originA (3 + 1) a - originB (3 + 1) a R)) +
      12 * R ^ 3 * (a / R) ^ 2 * (1 / 2 - (2 / 3 : ℝ) * (a / R) * xt + (1 / 4 : ℝ) * (a / R) ^ 2)) =
      (Dp ^ 2 + A * BR * R * (1 - xt)) + Dp * (6 * R ^ 2 * a ^ 2 - 8 * R * a ^ 3 * xt + 3 * a ^ 4) := by
    rw [hAB_eq, hA_eq, hB_eq]; field_simp [hR.ne', hDp_ne]; ring
  have hmul' : 4 * Dp * R ^ 4 ≤
      (Dp ^ 2 + A * BR * R * (1 - xt)) + Dp * (6 * R ^ 2 * a ^ 2 - 8 * R * a ^ 3 * xt + 3 * a ^ 4) := by
    have hmul_lhs : R * Dp * (4 * R ^ 3) = 4 * Dp * R ^ 4 := by ring
    change R * Dp * (4 * R ^ 3) ≤ _ at hmul
    rw [hmul_lhs, hclear_rhs] at hmul
    exact hmul
  have hxt_mono1 : A * BR * R * (1 - xt) ≤ A * BR * R * (1 - xt_cut) := by
    have hcoeff : 0 ≤ A * BR * R := mul_nonneg (mul_nonneg (by positivity : 0 ≤ A) hBR) hR.le
    exact mul_le_mul_of_nonneg_left (by linarith) hcoeff
  have hxt_mono2 : Dp * (6 * R ^ 2 * a ^ 2 - 8 * R * a ^ 3 * xt + 3 * a ^ 4) ≤ Dp * RI_orig := by
    apply mul_le_mul_of_nonneg_left _ hDp.le
    have hcoeff : 0 ≤ 8 * R * a ^ 3 := by positivity
    have h1 : 8 * R * a ^ 3 * xt_cut ≤ 8 * R * a ^ 3 * xt := mul_le_mul_of_nonneg_left hxt_ge hcoeff
    dsimp only [RI_orig]; linarith
  dsimp only [KR_num]
  linarith

/-! ## `SPoly` Evaluation Bridges for `c = 31 / 100` -/

theorem q4_R_den_pos : 0 < q4_R.den := by decide
theorem q4_C0_den_pos : 0 < q4_C0.den := by decide
theorem q4_C1_den_pos : 0 < q4_C1.den := by decide
theorem q4_C2_den_pos : 0 < q4_C2.den := by decide
theorem q4_D0_den_pos : 0 < q4_D0.den := by decide
theorem q4_D1_den_pos : 0 < q4_D1.den := by decide
theorem q4_D2_den_pos : 0 < q4_D2.den := by decide
theorem q4_H0_den_pos : 0 < q4_H0.den := by decide
theorem q4_H1_den_pos : 0 < q4_H1.den := by decide
theorem q4_H2_den_pos : 0 < q4_H2.den := by decide
theorem q4_A_den_pos : 0 < q4_A.den := by decide
theorem q4_BR_den_pos : 0 < q4_BR.den := by decide
theorem q4_Dp_den_pos : 0 < q4_Dp.den := by decide

theorem q4_R_eval (a : ℝ) : q4_R.eval a = 1 - (31 / 100 : ℝ) * a * (1 - a) := by
  simp [q4_R, SPoly.eval, zPolyEval]; ring

theorem q4_oneMA_eval (a : ℝ) : q4_oneMA.eval a = 1 - a := by
  simp [q4_oneMA, SPoly.eval, zPolyEval]; ring

theorem q4_oneMA2_eval (a : ℝ) : q4_oneMA2.eval a = 1 - a ^ 2 := by
  simp [q4_oneMA2, SPoly.eval, zPolyEval]; ring

theorem q4_xtPoly_eval (x0 x1 xden : ℤ) (a : ℝ) :
    (q4_xtPoly x0 x1 xden).eval a = ((x0 : ℝ) + (x1 : ℝ) * a) / (xden : ℝ) := by
  simp [q4_xtPoly, SPoly.eval, zPolyEval]; ring

theorem q4_dPoly_eval (x0 x1 xden : ℤ) (hxd : (xden : ℝ) ≠ 0) (a : ℝ) :
    (q4_dPoly x0 x1 xden).eval a = 1 - (q4_xtPoly x0 x1 xden).eval a := by
  simp [q4_dPoly, q4_xtPoly, SPoly.eval, zPolyEval]; field_simp [hxd]; ring

theorem q4_C0_eval (a : ℝ) :
    q4_C0.eval a = 4 * (q4_R.eval a) ^ 3 - 6 * a * (q4_R.eval a) ^ 2 + 4 * a ^ 2 * q4_R.eval a - a ^ 3 := by
  simp only [q4_C0, q4_R3, q4_R2, q4_a3, q4_a2, q4_aP]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_add _ _ (by decide) (by decide),
    SPoly.eval_add _ _ (by decide) (by decide), SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale,
    SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_pow,
    SPoly.eval_varX]
  push_cast; ring

theorem q4_C1_eval (a : ℝ) :
    q4_C1.eval a = 2 * a * (q4_R.eval a) ^ 2 - (8 / 3 : ℝ) * a ^ 2 * q4_R.eval a + a ^ 3 := by
  simp only [q4_C1, q4_R2, q4_a3, q4_a2, q4_aP]
  rw [SPoly.eval_add _ _ (by decide) (by decide), SPoly.eval_sub _ _ (by decide) (by decide),
    SPoly.eval_scale, SPoly.eval_scaleQ, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_pow,
    SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_varX]
  push_cast; ring

theorem q4_C2_eval (a : ℝ) :
    q4_C2.eval a = (4 / 3 : ℝ) * a ^ 2 * q4_R.eval a - a ^ 3 := by
  simp only [q4_C2, q4_a3, q4_a2, q4_aP]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_scaleQ, SPoly.eval_mul,
    SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_varX]
  push_cast; ring

theorem q4_D0_eval (a : ℝ) :
    q4_D0.eval a = 6 * (q4_R.eval a) ^ 2 - 8 * a * q4_R.eval a + 3 * a ^ 2 := by
  simp only [q4_D0, q4_R2, q4_a2, q4_aP]
  rw [SPoly.eval_add _ _ (by decide) (by decide), SPoly.eval_sub _ _ (by decide) (by decide),
    SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_mul, SPoly.eval_pow,
    SPoly.eval_pow, SPoly.eval_varX]
  push_cast; ring

theorem q4_D1_eval (a : ℝ) :
    q4_D1.eval a = (16 / 3 : ℝ) * a * q4_R.eval a - 2 * (q4_R.eval a) ^ 2 - 3 * a ^ 2 := by
  simp only [q4_D1, q4_R2, q4_a2, q4_aP]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_add _ _ (by decide) (by decide),
    SPoly.eval_scaleQ, SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_mul, SPoly.eval_pow,
    SPoly.eval_pow, SPoly.eval_varX]
  push_cast; ring

theorem q4_D2_eval (a : ℝ) :
    q4_D2.eval a = 3 * a ^ 2 - (8 / 3 : ℝ) * a * q4_R.eval a := by
  simp only [q4_D2, q4_a2, q4_aP]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_scale, SPoly.eval_scaleQ,
    SPoly.eval_mul, SPoly.eval_pow, SPoly.eval_varX]
  push_cast; ring

theorem q4_H0_eval (a : ℝ) : q4_H0.eval a = 3 * a - 4 * q4_R.eval a := by
  simp only [q4_H0, q4_aP]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_scale, SPoly.eval_scale,
    SPoly.eval_varX]
  push_cast; ring

theorem q4_H1_eval (a : ℝ) : q4_H1.eval a = (8 / 3 : ℝ) * q4_R.eval a - 3 * a := by
  simp only [q4_H1, q4_aP]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_scaleQ, SPoly.eval_scale,
    SPoly.eval_varX]
  push_cast; ring

theorem q4_H2_eval (a : ℝ) : q4_H2.eval a = 3 * a - (4 / 3 : ℝ) * q4_R.eval a := by
  simp only [q4_H2, q4_aP]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_scale, SPoly.eval_scaleQ,
    SPoly.eval_varX]
  push_cast; ring

theorem q4_A_eval (a : ℝ) : q4_A.eval a = 3 * a ^ 2 + 1 := by
  simp [q4_A, SPoly.eval, zPolyEval]; ring

theorem q4_BR_eval (a : ℝ) : q4_BR.eval a = a * (4 * (q4_R.eval a) ^ 2 - 3) := by
  simp only [q4_BR, q4_R2, q4_aP]
  rw [SPoly.eval_mul, SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_scale,
    SPoly.eval_pow, SPoly.eval_ofInt, SPoly.eval_varX]
  push_cast; ring

theorem q4_Dp_eval (a : ℝ) :
    q4_Dp.eval a = (3 * a ^ 2 + 1) * q4_R.eval a - a * (4 * (q4_R.eval a) ^ 2 - 3) := by
  simp only [q4_Dp]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_mul, q4_A_eval, q4_BR_eval]

theorem q4_cJMargin_eval (a : ℝ) :
    q4_cJMargin.eval a = 3 * q4_Dp.eval a - 8 * a * q4_R.eval a := by
  simp only [q4_cJMargin, q4_aP]
  rw [SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_scale, SPoly.eval_scale,
    SPoly.eval_mul, SPoly.eval_varX]
  push_cast; ring

theorem q4_polarSecantMargin_eval (x0 x1 xden : ℤ) (hxd : 0 < xden) (a : ℝ) :
    let R := q4_R.eval a
    let xt := (q4_xtPoly x0 x1 xden).eval a
    (q4_polarSecantMargin x0 x1 xden).eval a =
      12 * R ^ 3 * (1 - a ^ 3) -
        (18 * a ^ 2 * R ^ 2 * (1 - a ^ 2) * xt +
          12 * a * R * (1 - a ^ 2) ^ 2 * (xt + (2 / 3 : ℝ) * (1 - xt) ^ 2) +
          3 * (1 - a ^ 2) ^ 3) := by
  have hxdR : (xden : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hxd.ne'
  have hxt_den : 0 < (q4_xtPoly x0 x1 xden).den := hxd
  have hd_den : 0 < (q4_dPoly x0 x1 xden).den := hxd
  have h1 : 0 < (q4_one.sub q4_a3).den := by decide
  have h2 : 0 < ((q4_R3.mul (q4_one.sub q4_a3)).scale 12).den :=
    SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) h1)
  have h3 : 0 < ((q4_dPoly x0 x1 xden).sq.scaleQ 2 3).den :=
    SPoly.den_pos_scaleQ 2 3 (by decide) _ (SPoly.den_pos_mul _ _ hd_den hd_den)
  have h4 : 0 < ((q4_xtPoly x0 x1 xden).add ((q4_dPoly x0 x1 xden).sq.scaleQ 2 3)).den :=
    SPoly.den_pos_add _ _ hxt_den h3
  have h5 : 0 < (((q4_a2.mul q4_R2).mul (q4_oneMA2.mul (q4_xtPoly x0 x1 xden))).scale 18).den :=
    SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_mul _ _ (by decide) hxt_den))
  have h6 : 0 < (((q4_aP.mul q4_R).mul ((q4_oneMA2.pow 2).mul
      ((q4_xtPoly x0 x1 xden).add ((q4_dPoly x0 x1 xden).sq.scaleQ 2 3)))).scale 12).den :=
    SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_mul _ _ (by decide) h4))
  have h7 : 0 < ((q4_oneMA2.pow 3).scale 3).den := by decide
  unfold q4_polarSecantMargin
  dsimp only
  rw [SPoly.eval_sub _ _ h2 (SPoly.den_pos_add _ _ h5 (SPoly.den_pos_add _ _ h6 h7)),
    SPoly.eval_add _ _ h5 (SPoly.den_pos_add _ _ h6 h7), SPoly.eval_add _ _ h6 h7,
    SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale,
    SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul,
    SPoly.eval_mul, SPoly.eval_mul,
    SPoly.eval_sub _ _ (by decide) (by decide), SPoly.eval_add _ _ hxt_den h3,
    SPoly.eval_scaleQ, SPoly.eval_sq, q4_dPoly_eval x0 x1 xden hxdR]
  simp only [q4_one, q4_a3, q4_a2, q4_aP, q4_R3, q4_R2]
  rw [SPoly.eval_ofInt, SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_pow,
    SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_varX, q4_oneMA2_eval]
  push_cast; ring

theorem q4_originMargin_eval (x0 x1 xden : ℤ) (hxd : 0 < xden) (a : ℝ) :
    let R := q4_R.eval a
    let A := 3 * a ^ 2 + 1
    let BR := a * (4 * R ^ 2 - 3)
    let Dp := A * R - BR
    let xt := (q4_xtPoly x0 x1 xden).eval a
    (q4_originMargin x0 x1 xden).eval a =
      4 * Dp * R ^ 4 -
        ((Dp ^ 2 + A * BR * R * (1 - xt)) + Dp * (6 * R ^ 2 * a ^ 2 - 8 * R * a ^ 3 * xt + 3 * a ^ 4)) := by
  have hxdR : (xden : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hxd.ne'
  have hxt_den : 0 < (q4_xtPoly x0 x1 xden).den := hxd
  have hd_den : 0 < (q4_dPoly x0 x1 xden).den := hxd
  have hDpSq : 0 < q4_Dp.sq.den := by decide
  have hKR : 0 < (q4_Dp.sq.add (((q4_A.mul q4_BR).mul q4_R).mul (q4_dPoly x0 x1 xden))).den :=
    SPoly.den_pos_add _ _ hDpSq (SPoly.den_pos_mul _ _ (by decide) hd_den)
  have hRI1 : 0 < (((q4_R2.mul q4_a2).scale 6).sub (((q4_R.mul q4_a3).mul (q4_xtPoly x0 x1 xden)).scale 8)).den :=
    SPoly.den_pos_sub _ _ (by decide) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hxt_den))
  have hRI : 0 < ((((q4_R2.mul q4_a2).scale 6).sub (((q4_R.mul q4_a3).mul (q4_xtPoly x0 x1 xden)).scale 8)).add
      ((q4_aP.pow 4).scale 3)).den := SPoly.den_pos_add _ _ hRI1 (by decide)
  have hlhs : 0 < ((q4_Dp.mul (q4_R.pow 4)).scale 4).den := by decide
  unfold q4_originMargin
  dsimp only
  rw [SPoly.eval_sub _ _ hlhs (SPoly.den_pos_add _ _ hKR (SPoly.den_pos_mul _ _ q4_Dp_den_pos hRI)),
    SPoly.eval_add _ _ hKR (SPoly.den_pos_mul _ _ q4_Dp_den_pos hRI),
    SPoly.eval_add _ _ hDpSq (SPoly.den_pos_mul _ _ (by decide) hd_den),
    SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul,
    SPoly.eval_add _ _ hRI1 (by decide),
    SPoly.eval_sub _ _ (by decide) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hxt_den)),
    SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale,
    SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_sq,
    q4_dPoly_eval x0 x1 xden hxdR, q4_Dp_eval, q4_A_eval, q4_BR_eval]
  simp only [q4_R2, q4_a2, q4_a3, q4_aP]
  rw [SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_pow, SPoly.eval_varX]
  push_cast; ring

/-! ## Piece Soundness Theorems for `c_4 ≥ 31 / 100` -/

/-- Polar secant piece soundness: if `checkPolarSecantQ4 a0 a1 x0 x1 xden = true`, then
every quartic with `d(p, a) ≥ R(a)` on `[a0/1000, a1/1000] ∩ (0, 1)` satisfies `xt_cut(a) < xt`
(and `xt_cut(a) ∈ [-1, 1]`). -/
theorem quartic_polar_secant_cert_sound {a0 a1 x0 x1 xden : ℤ}
    (hord : a0 < a1) (hcert : checkPolarSecantQ4 a0 a1 x0 x1 xden = true)
    {p : Polynomial ℂ} {a : ℝ} {z w : Fin 3 → ℂ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (halo : (a0 : ℝ) / 1000 ≤ a) (hahi : a ≤ (a1 : ℝ) / 1000)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin 3, (X - C (z k)))
    (hp' : p.derivative = C (4 : ℂ) * ∏ j : Fin 3, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1)
    (hd : ∀ j, q4_R.eval a ≤ ‖w j - (a : ℂ)‖) :
    let qt : Fin 3 → ℂ := fun j => ((q4_R.eval a : ℝ) : ℂ) / ((a : ℂ) - w j)
    let xt : ℝ := (1 / 3 : ℝ) * ∑ j : Fin 3, (qt j).re
    (q4_xtPoly x0 x1 xden).eval a < xt ∧
    -1 ≤ (q4_xtPoly x0 x1 xden).eval a ∧ (q4_xtPoly x0 x1 xden).eval a ≤ 1 := by
  intro qt xt
  have hcert' := hcert
  unfold checkPolarSecantQ4 at hcert'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert'
  rcases hcert' with ⟨⟨⟨hxd, ⟨hlo1, hlo2⟩⟩, ⟨hhi1, hhi2⟩⟩, hmarg⟩
  have hxdR : (0 : ℝ) < (xden : ℝ) := Int.cast_pos.mpr hxd
  have hcut_range : -1 ≤ (q4_xtPoly x0 x1 xden).eval a ∧ (q4_xtPoly x0 x1 xden).eval a ≤ 1 := by
    rw [q4_xtPoly_eval]
    have hlo1' : -(xden : ℝ) ≤ ((x0 : ℝ) + (x1 : ℝ) * ((a0 : ℝ) / 1000)) := by
      have h : -(xden : ℝ) * 1000 ≤ (x0 : ℝ) * 1000 + (x1 : ℝ) * (a0 : ℝ) := by exact_mod_cast hlo1
      linarith
    have hlo2' : ((x0 : ℝ) + (x1 : ℝ) * ((a0 : ℝ) / 1000)) ≤ (xden : ℝ) := by
      have h : (x0 : ℝ) * 1000 + (x1 : ℝ) * (a0 : ℝ) ≤ (xden : ℝ) * 1000 := by exact_mod_cast hlo2
      linarith
    have hhi1' : -(xden : ℝ) ≤ ((x0 : ℝ) + (x1 : ℝ) * ((a1 : ℝ) / 1000)) := by
      have h : -(xden : ℝ) * 1000 ≤ (x0 : ℝ) * 1000 + (x1 : ℝ) * (a1 : ℝ) := by exact_mod_cast hhi1
      linarith
    have hhi2' : ((x0 : ℝ) + (x1 : ℝ) * ((a1 : ℝ) / 1000)) ≤ (xden : ℝ) := by
      have h : (x0 : ℝ) * 1000 + (x1 : ℝ) * (a1 : ℝ) ≤ (xden : ℝ) * 1000 := by exact_mod_cast hhi2
      linarith
    have hmid1 : -(xden : ℝ) ≤ (x0 : ℝ) + (x1 : ℝ) * a := by
      by_cases hx1 : (0 : ℝ) ≤ (x1 : ℝ)
      · nlinarith
      · nlinarith
    have hmid2 : (x0 : ℝ) + (x1 : ℝ) * a ≤ (xden : ℝ) := by
      by_cases hx1 : (0 : ℝ) ≤ (x1 : ℝ)
      · nlinarith
      · nlinarith
    exact ⟨(le_div_iff₀ hxdR).mpr (by linarith), (div_le_iff₀ hxdR).mpr (by linarith)⟩
  refine ⟨?_, hcut_range.1, hcut_range.2⟩
  have hmarg_pos : 0 < (q4_polarSecantMargin x0 x1 xden).eval a := by
    by_cases ha1eq : a1 == 1000
    · simp only [ha1eq, ↓reduceIte] at hmarg
      exact SPoly.eval_pos_of_div1mXPosOn _ 2 a0 a1 1000 (by decide) hord hmarg
        (by simpa using halo) (by simpa using hahi) ha1
    · simp only [ha1eq, Bool.false_eq_true, ↓reduceIte] at hmarg
      exact SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hmarg
        (by simpa using halo) (by simpa using hahi)
  by_contra hle; push Not at hle
  have hR_pos : 0 < q4_R.eval a := by rw [q4_R_eval]; nlinarith
  have hP := polar_channel_P_R (m := 3) (by omega) ha0 ha1 hR_pos hp (by simpa using hp') hz hd
  dsimp only at hP
  have hq_norm : ∀ j : Fin 3, ‖qt j‖ ≤ 1 := by
    intro j
    simp only [qt, norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    rw [div_le_one (by rw [norm_sub_rev]; linarith [hd j]), norm_sub_rev]; exact hd j
  have hx0 : -1 ≤ xt := by
    have h1 : ∀ j : Fin 3, (-1 : ℝ) ≤ (qt j).re := fun j => by
      have := Complex.abs_re_le_norm (qt j); rw [abs_le] at this; linarith [hq_norm j]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    simp only [xt]; linarith
  have hsec := quartic_polar_secant_at_cut ha0 ha1 hR_pos hx0 hle hcut_range.2 (by simpa [qt, xt] using hP)
  rw [q4_polarSecantMargin_eval x0 x1 xden hxd a] at hmarg_pos
  linarith

/-- Soundness of a `polar_origin` piece: rules out `d(p, a) ≥ q4_R.eval a` on `[a0/1000, a1/1000] ∩ (0, 1)`. -/
theorem quartic_polar_origin_cert_sound {a0 a1 x0 x1 xden : ℤ}
    (hord : a0 < a1) (hcert : checkPolarOriginPiece a0 a1 x0 x1 xden = true)
    {p : Polynomial ℂ} {a : ℝ} {z w : Fin 3 → ℂ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (halo : (a0 : ℝ) / 1000 ≤ a) (hahi : a ≤ (a1 : ℝ) / 1000)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin 3, (X - C (z k)))
    (hp' : p.derivative = C (4 : ℂ) * ∏ j : Fin 3, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1)
    (hd : ∀ j, q4_R.eval a ≤ ‖w j - (a : ℂ)‖) :
    False := by
  unfold checkPolarOriginPiece at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨hpol, hBR⟩, hDp⟩, hcJ⟩, horig⟩
  have hxd : 0 < xden := by
    unfold checkPolarSecantQ4 at hpol
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpol
    exact hpol.1.1.1
  have hpol_res := quartic_polar_secant_cert_sound hord hpol ha0 ha1 halo hahi hp hp' hz hd
  have hBR_nn : 0 ≤ a * (4 * (q4_R.eval a) ^ 2 - 3) := by
    rw [← q4_BR_eval]; exact SPoly.eval_nonneg_of_nonnegOn _ a0 a1 1000 (by decide) hord hBR halo hahi
  have hDp_pos : 0 < (3 * a ^ 2 + 1) * q4_R.eval a - a * (4 * (q4_R.eval a) ^ 2 - 3) := by
    rw [← q4_Dp_eval]; exact SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hDp halo hahi
  have hcJ_pos : 0 < 3 * ((3 * a ^ 2 + 1) * q4_R.eval a - a * (4 * (q4_R.eval a) ^ 2 - 3)) -
      8 * a * q4_R.eval a := by
    rw [← q4_Dp_eval, ← q4_cJMargin_eval]
    exact SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hcJ halo hahi
  have haR : a < q4_R.eval a := by rw [q4_R_eval]; nlinarith
  have hR1 : q4_R.eval a ≤ 1 := by rw [q4_R_eval]; nlinarith
  have hxt_ge : (q4_xtPoly x0 x1 xden).eval a ≤
      (((1 / 3 : ℝ) : ℂ) * ∑ j : Fin 3, ((q4_R.eval a : ℝ) : ℂ) / ((a : ℂ) - w j)).re := by
    have h1 : (q4_xtPoly x0 x1 xden).eval a <
        (1 / 3 : ℝ) * ∑ j : Fin 3, (((q4_R.eval a : ℝ) : ℂ) / ((a : ℂ) - w j)).re := hpol_res.1
    have hre : (((1 / 3 : ℝ) : ℂ) * ∑ j : Fin 3, ((q4_R.eval a : ℝ) : ℂ) / ((a : ℂ) - w j)).re =
        (1 / 3 : ℝ) * ∑ j : Fin 3, (((q4_R.eval a : ℝ) : ℂ) / ((a : ℂ) - w j)).re := by
      simp [Complex.mul_re, Complex.re_sum]
    linarith
  have horig_ineq := quartic_origin_poly_at_cut ha0 haR hR1 hp hp' hz hd hxt_ge hBR_nn hDp_pos hcJ_pos
  have horig_pos : 0 < (q4_originMargin x0 x1 xden).eval a :=
    SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord horig halo hahi
  rw [q4_originMargin_eval x0 x1 xden hxd a] at horig_pos
  linarith

/-! ### Golden-Quartic Perturbation Bounds (`u_j = 1 - q_j`) & Case 1 / Case 2 Soundness -/

/-- Exact perturbation identities and algebraic bounds for `q₀, q₁, q₂ ∈ ℂ` with `‖q_j‖ ≤ 1`,
`d = 1 - xt`, `yt = Im μ₁`, `U₁ = ∑ (1 - q_j)`, `V₂ = ∑_{i<j} (1 - q_i)(1 - q_j)`,
`U₃ = ∏ (1 - q_j)`. Zero square roots needed once `6 d ≤ m6^2` and `2 d ≤ m2^2`! -/
theorem quartic_u_perturbation_bounds {q : Fin 3 → ℂ} (hq : ∀ j, ‖q j‖ ≤ 1)
    {m6 m2 : ℝ} (hm6 : 0 < m6) (hm2 : 0 < m2)
    (hd6 : 6 * (1 - ((q 0 + q 1 + q 2) / 3).re) ≤ m6 ^ 2)
    (hd2 : 2 * (1 - ((q 0 + q 1 + q 2) / 3).re) ≤ m2 ^ 2) :
    let u : Fin 3 → ℂ := fun j => 1 - q j
    let μ₁ : ℂ := (q 0 + q 1 + q 2) / 3
    let μ₂ : ℂ := (q 0 * q 1 + q 1 * q 2 + q 2 * q 0) / 3
    let Pi_ : ℂ := q 0 * q 1 * q 2
    let d : ℝ := 1 - μ₁.re
    let yt : ℝ := μ₁.im
    let U₁ : ℂ := u 0 + u 1 + u 2
    let V₂ : ℂ := u 0 * u 1 + u 1 * u 2 + u 2 * u 0
    let U₃ : ℂ := u 0 * u 1 * u 2
    let ab : ℝ := (u 0).re * (u 0).im + (u 1).re * (u 1).im + (u 2).re * (u 2).im
    0 ≤ d ∧
    |yt| ≤ m2 ∧
    U₁.re = 3 * d ∧ U₁.im = -3 * yt ∧
    3 * μ₁ = 3 - U₁ ∧
    3 * μ₂ = 3 - 2 * U₁ + V₂ ∧
    Pi_ = 1 - U₁ + V₂ - U₃ ∧
    -3 * yt ^ 2 ≤ V₂.re ∧ V₂.re ≤ 3 * d + 3 * d ^ 2 ∧
    V₂.im = -9 * d * yt - ab ∧
    |ab| ≤ 3 * m6 * d ∧
    ‖U₃‖ ≤ 2 * m2 * d ∧
    ‖Pi_‖ ≤ 1 := by
  intro u μ₁ μ₂ Pi_ d yt U₁ V₂ U₃ ab
  have hu_bound : ∀ j : Fin 3, (u j).re ^ 2 + (u j).im ^ 2 ≤ 2 * (u j).re := by
    intro j
    have hqsq : (q j).re ^ 2 + (q j).im ^ 2 ≤ 1 := by
      have h1 := Complex.normSq_eq_norm_sq (q j)
      rw [Complex.normSq_apply] at h1
      nlinarith [hq j, norm_nonneg (q j)]
    simp only [u, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hα_nn : ∀ j : Fin 3, 0 ≤ (u j).re := fun j => by
    nlinarith [hu_bound j, sq_nonneg (u j).re, sq_nonneg (u j).im]
  have hU1_re : U₁.re = 3 * d := by
    simp only [U₁, u, d, μ₁, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; ring
  have hU1_im : U₁.im = -3 * yt := by
    simp only [U₁, u, yt, μ₁, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im]; ring
  have hd_nn : 0 ≤ d := by
    have : 0 ≤ (u 0).re + (u 1).re + (u 2).re := by linarith [hα_nn 0, hα_nn 1, hα_nn 2]
    have h1 : U₁.re = (u 0).re + (u 1).re + (u 2).re := by simp [U₁]
    linarith
  have hμ1_norm : ‖μ₁‖ ≤ 1 := by
    have hsum : ‖q 0 + q 1 + q 2‖ ≤ 3 := by
      calc ‖q 0 + q 1 + q 2‖ ≤ ‖q 0 + q 1‖ + ‖q 2‖ := norm_add_le _ _
        _ ≤ ‖q 0‖ + ‖q 1‖ + ‖q 2‖ := by linarith [norm_add_le (q 0) (q 1)]
        _ ≤ 3 := by linarith [hq 0, hq 1, hq 2]
    simp only [μ₁, norm_div, Complex.norm_ofNat]; linarith
  have hyt_sq : yt ^ 2 ≤ 2 * d := by
    have h1 := Complex.normSq_eq_norm_sq μ₁
    rw [Complex.normSq_apply] at h1
    have h2 : μ₁.re ^ 2 + yt ^ 2 ≤ 1 := by nlinarith [hμ1_norm, norm_nonneg μ₁]
    have h3 : μ₁.re = 1 - d := by simp [d]
    rw [h3] at h2; nlinarith [sq_nonneg d]
  have hyt_abs : |yt| ≤ m2 := by
    have : yt ^ 2 ≤ m2 ^ 2 := by linarith
    rw [abs_le]; constructor <;> nlinarith
  have hsum_sq : ((u 0).re ^ 2 + (u 0).im ^ 2) + ((u 1).re ^ 2 + (u 1).im ^ 2) +
      ((u 2).re ^ 2 + (u 2).im ^ 2) ≤ 6 * d := by
    have h1 : (u 0).re + (u 1).re + (u 2).re = 3 * d := by simpa [U₁] using hU1_re
    linarith [hu_bound 0, hu_bound 1, hu_bound 2]
  have hβ_sum : (u 0).im + (u 1).im + (u 2).im = -3 * yt := by simpa [U₁] using hU1_im
  have hβ_sum_sq : ((u 0).im + (u 1).im + (u 2).im) ^ 2 = 9 * yt ^ 2 := by rw [hβ_sum]; ring
  have hβ_sq_lo : 3 * yt ^ 2 ≤ (u 0).im ^ 2 + (u 1).im ^ 2 + (u 2).im ^ 2 := by
    have hid : 3 * ((u 0).im ^ 2 + (u 1).im ^ 2 + (u 2).im ^ 2) -
        ((u 0).im + (u 1).im + (u 2).im) ^ 2 =
        ((u 0).im - (u 1).im) ^ 2 + ((u 1).im - (u 2).im) ^ 2 + ((u 2).im - (u 0).im) ^ 2 := by ring
    have hnn : 0 ≤ ((u 0).im - (u 1).im) ^ 2 + ((u 1).im - (u 2).im) ^ 2 + ((u 2).im - (u 0).im) ^ 2 := by
      positivity
    linarith
  have hβ_sq_hi : (u 0).im ^ 2 + (u 1).im ^ 2 + (u 2).im ^ 2 ≤ 6 * d := by
    nlinarith [sq_nonneg (u 0).re, sq_nonneg (u 1).re, sq_nonneg (u 2).re]
  have hα_prod_nn : 0 ≤ (u 0).re * (u 1).re + (u 1).re * (u 2).re + (u 2).re * (u 0).re := by
    nlinarith [hα_nn 0, hα_nn 1, hα_nn 2]
  have hα_prod_hi : (u 0).re * (u 1).re + (u 1).re * (u 2).re + (u 2).re * (u 0).re ≤ 3 * d ^ 2 := by
    have h1 : (u 0).re + (u 1).re + (u 2).re = 3 * d := by simpa [U₁] using hU1_re
    have hsq : ((u 0).re + (u 1).re + (u 2).re) ^ 2 = 9 * d ^ 2 := by rw [h1]; ring
    have hid : ((u 0).re + (u 1).re + (u 2).re) ^ 2 -
        3 * ((u 0).re * (u 1).re + (u 1).re * (u 2).re + (u 2).re * (u 0).re) =
        (((u 0).re - (u 1).re) ^ 2 + ((u 1).re - (u 2).re) ^ 2 + ((u 2).re - (u 0).re) ^ 2) / 2 := by ring
    have hnn : 0 ≤ (((u 0).re - (u 1).re) ^ 2 + ((u 1).re - (u 2).re) ^ 2 + ((u 2).re - (u 0).re) ^ 2) / 2 := by
      positivity
    linarith
  have hV2_re_eq : V₂.re = ((u 0).re * (u 1).re + (u 1).re * (u 2).re + (u 2).re * (u 0).re) +
      ((u 0).im ^ 2 + (u 1).im ^ 2 + (u 2).im ^ 2) / 2 - (9 / 2 : ℝ) * yt ^ 2 := by
    have hV : V₂.re = ((u 0).re * (u 1).re - (u 0).im * (u 1).im) +
        ((u 1).re * (u 2).re - (u 1).im * (u 2).im) +
        ((u 2).re * (u 0).re - (u 2).im * (u 0).im) := by
      simp [V₂, Complex.add_re, Complex.mul_re]
    rw [hV]; linear_combination -(1 / 2 : ℝ) * hβ_sum_sq
  have hV2_re_lo : -3 * yt ^ 2 ≤ V₂.re := by linarith
  have hV2_re_hi : V₂.re ≤ 3 * d + 3 * d ^ 2 := by nlinarith [sq_nonneg yt]
  have hV2_im_eq : V₂.im = -9 * d * yt - ab := by
    have hV : V₂.im = ((u 0).re * (u 1).im + (u 0).im * (u 1).re) +
        ((u 1).re * (u 2).im + (u 1).im * (u 2).re) +
        ((u 2).re * (u 0).im + (u 2).im * (u 0).re) := by
      simp [V₂, Complex.add_im, Complex.mul_im]
    have hαs : (u 0).re + (u 1).re + (u 2).re = 3 * d := by simpa [U₁] using hU1_re
    have hprod : ((u 0).re + (u 1).re + (u 2).re) * ((u 0).im + (u 1).im + (u 2).im) = -9 * d * yt := by
      rw [hαs, hβ_sum]; ring
    rw [hV]; simp only [ab]; linear_combination hprod
  have hab_bound : |ab| ≤ 3 * m6 * d := by
    have hcs : ab ^ 2 ≤ ((u 0).re ^ 2 + (u 1).re ^ 2 + (u 2).re ^ 2) *
        ((u 0).im ^ 2 + (u 1).im ^ 2 + (u 2).im ^ 2) := by
      have hlag : ((u 0).re ^ 2 + (u 1).re ^ 2 + (u 2).re ^ 2) *
          ((u 0).im ^ 2 + (u 1).im ^ 2 + (u 2).im ^ 2) - ab ^ 2 =
          ((u 0).re * (u 1).im - (u 1).re * (u 0).im) ^ 2 +
          ((u 1).re * (u 2).im - (u 2).re * (u 1).im) ^ 2 +
          ((u 2).re * (u 0).im - (u 0).re * (u 2).im) ^ 2 := by simp only [ab]; ring
      have hnn : 0 ≤ ((u 0).re * (u 1).im - (u 1).re * (u 0).im) ^ 2 +
          ((u 1).re * (u 2).im - (u 2).re * (u 1).im) ^ 2 +
          ((u 2).re * (u 0).im - (u 0).re * (u 2).im) ^ 2 := by positivity
      linarith
    have hαsq : (u 0).re ^ 2 + (u 1).re ^ 2 + (u 2).re ^ 2 ≤ 9 * d ^ 2 := by
      have hαs : (u 0).re + (u 1).re + (u 2).re = 3 * d := by simpa [U₁] using hU1_re
      have hsq : ((u 0).re + (u 1).re + (u 2).re) ^ 2 = 9 * d ^ 2 := by rw [hαs]; ring
      have hexp : ((u 0).re + (u 1).re + (u 2).re) ^ 2 =
          ((u 0).re ^ 2 + (u 1).re ^ 2 + (u 2).re ^ 2) +
          2 * ((u 0).re * (u 1).re + (u 1).re * (u 2).re + (u 2).re * (u 0).re) := by ring
      linarith only [hsq, hexp, hα_prod_nn]
    have hab_sq : ab ^ 2 ≤ (3 * m6 * d) ^ 2 := by
      have h1 : ((u 0).re ^ 2 + (u 1).re ^ 2 + (u 2).re ^ 2) *
          ((u 0).im ^ 2 + (u 1).im ^ 2 + (u 2).im ^ 2) ≤ (9 * d ^ 2) * (6 * d) :=
        mul_le_mul hαsq hβ_sq_hi (by positivity) (by positivity)
      have h2 : (9 * d ^ 2) * (6 * d) ≤ (3 * m6 * d) ^ 2 := by
        have hgap : (3 * m6 * d) ^ 2 - (9 * d ^ 2) * (6 * d) = 9 * d ^ 2 * (m6 ^ 2 - 6 * d) := by ring
        have hnn : 0 ≤ 9 * d ^ 2 * (m6 ^ 2 - 6 * d) := mul_nonneg (by positivity) (by linarith only [hd6])
        linarith only [hgap, hnn]
      linarith only [hcs, h1, h2]
    exact abs_le_of_sq_le_sq hab_sq (by positivity)
  have hU3_bound : ‖U₃‖ ≤ 2 * m2 * d := by
    set s0 := (u 0).re ^ 2 + (u 0).im ^ 2
    set s1 := (u 1).re ^ 2 + (u 1).im ^ 2
    set s2 := (u 2).re ^ 2 + (u 2).im ^ 2
    have hnsq_j : ∀ j : Fin 3, ‖u j‖ ^ 2 = (u j).re ^ 2 + (u j).im ^ 2 := fun j => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hU3_sq : ‖U₃‖ ^ 2 = s0 * s1 * s2 := by
      simp only [U₃, norm_mul, mul_pow, hnsq_j 0, hnsq_j 1, hnsq_j 2, s0, s1, s2]
    -- Elementary 3-variable AM-GM: 27 * s0 * s1 * s2 ≤ (s0 + s1 + s2)^3 for s0, s1, s2 ≥ 0
    have hamgm3 : 27 * (s0 * s1 * s2) ≤ (s0 + s1 + s2) ^ 3 := by
      have hs0 : 0 ≤ s0 := by positivity
      have hs1 : 0 ≤ s1 := by positivity
      have hs2 : 0 ≤ s2 := by positivity
      have h1 : (s0 + s1 + s2) ^ 3 - 27 * (s0 * s1 * s2) =
          (s0 + s1 + s2) * ((s0 - s1) ^ 2 + (s1 - s2) ^ 2 + (s2 - s0) ^ 2) / 2 +
            3 * (s0 * (s1 - s2) ^ 2 + s1 * (s2 - s0) ^ 2 + s2 * (s0 - s1) ^ 2) := by ring
      have hA : 0 ≤ (s0 + s1 + s2) * ((s0 - s1) ^ 2 + (s1 - s2) ^ 2 + (s2 - s0) ^ 2) / 2 := by
        positivity
      have hB : 0 ≤ 3 * (s0 * (s1 - s2) ^ 2 + s1 * (s2 - s0) ^ 2 + s2 * (s0 - s1) ^ 2) := by
        positivity
      linarith
    have hcube : s0 * s1 * s2 ≤ 8 * d ^ 3 := by
      have hpow : (s0 + s1 + s2) ^ 3 ≤ (6 * d) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hsum_sq 3
      linarith
    have hsq : ‖U₃‖ ^ 2 ≤ (2 * m2 * d) ^ 2 := by
      have hgap : (2 * m2 * d) ^ 2 - 8 * d ^ 3 = 4 * d ^ 2 * (m2 ^ 2 - 2 * d) := by ring
      have hnn : 0 ≤ 4 * d ^ 2 * (m2 ^ 2 - 2 * d) := mul_nonneg (by positivity) (by linarith only [hd2])
      linarith only [hU3_sq, hcube, hgap, hnn]
    have habs := abs_le_of_sq_le_sq hsq (by positivity)
    rw [abs_of_nonneg (norm_nonneg U₃)] at habs
    exact habs
  have hPi__norm : ‖Pi_‖ ≤ 1 := by
    simp only [Pi_, norm_mul]
    have h01 : ‖q 0‖ * ‖q 1‖ ≤ 1 := by
      have h := mul_le_mul (hq 0) (hq 1) (norm_nonneg (q 1)) (by norm_num)
      linarith only [h]
    have h012 := mul_le_mul h01 (hq 2) (norm_nonneg (q 2)) (by norm_num)
    linarith only [h012]
  refine ⟨hd_nn, hyt_abs, hU1_re, hU1_im, ?_, ?_, ?_, hV2_re_lo, hV2_re_hi, hV2_im_eq,
    hab_bound, hU3_bound, hPi__norm⟩
  · simp only [μ₁, U₁, u]; ring
  · simp only [μ₂, U₁, V₂, u]; ring
  · simp only [Pi_, U₁, V₂, U₃, u]; ring

/-- Helper: convex quadratic on `[lo, hi]` attains its maximum at one of the endpoints. -/
theorem quad_le_max_endpoints {A B C lo hi x : ℝ} (hA : 0 ≤ A)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    A * x ^ 2 + B * x + C ≤ max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C) := by
  by_cases heq : lo = hi
  · subst heq; have : x = lo := le_antisymm hhi hlo; subst this; exact le_max_left _ _
  · have hlt : lo < hi := lt_of_le_of_ne (hlo.trans hhi) heq
    have hd : 0 < hi - lo := sub_pos.mpr hlt
    set t : ℝ := (x - lo) / (hi - lo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hx : x = (1 - t) * lo + t * hi := by
      simp only [t]; field_simp [hd.ne']; ring
    have hconv : A * x ^ 2 + B * x + C ≤
        (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) := by
      have hid : ((1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C)) -
          (A * x ^ 2 + B * x + C) = A * t * (1 - t) * (hi - lo) ^ 2 := by
        rw [hx]; ring
      have hnn : 0 ≤ A * t * (1 - t) * (hi - lo) ^ 2 := by
        have h1t : 0 ≤ 1 - t := by linarith
        positivity
      linarith
    have hmax : (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) ≤
        max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C) := by
      have h1 : (1 - t) * (A * lo ^ 2 + B * lo + C) ≤
          (1 - t) * max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have h2 : t * (A * hi ^ 2 + B * hi + C) ≤
          t * max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
      linarith
    exact hconv.trans hmax

/-- Helper: quadratic `q0 + q1 * λ + q2 * λ^2` is strictly negative for all `λ ∈ [0, 1]`
whenever the three degree-2 Bernstein control values of its negative, `-q0`, `-(q0 + q1/2)` and
`-(q0 + q1 + q2)`, are strictly positive. -/
theorem quad_neg_on_unit_interval {q0 q1 q2 lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hb0 : 0 < -q0) (hb1 : 0 < -(q0 + q1 / 2)) (hb2 : 0 < -(q0 + q1 + q2)) :
    q0 + q1 * lam + q2 * lam ^ 2 < 0 := by
  have hid : -(q0 + q1 * lam + q2 * lam ^ 2) =
      (-q0) * (1 - lam) ^ 2 + 2 * (-(q0 + q1 / 2)) * lam * (1 - lam) +
        (-(q0 + q1 + q2)) * lam ^ 2 := by ring
  have hpos : 0 < -(q0 + q1 * lam + q2 * lam ^ 2) := by
    rw [hid]
    have h1l : 0 ≤ 1 - lam := by linarith
    have ht1 : 0 ≤ (-q0) * (1 - lam) ^ 2 := by positivity
    have ht2 : 0 ≤ 2 * (-(q0 + q1 / 2)) * lam * (1 - lam) := by positivity
    have ht3 : 0 ≤ (-(q0 + q1 + q2)) * lam ^ 2 := by positivity
    by_cases hl : lam = 1
    · rw [hl]; nlinarith
    · have h1l_pos : 0 < 1 - lam := by
        have : lam < 1 := lt_of_le_of_ne h1 hl; linarith
      have ht1_pos : 0 < (-q0) * (1 - lam) ^ 2 := mul_pos hb0 (sq_pos_of_pos h1l_pos)
      linarith
  linarith

/-- Helper: `sLinEval l` evaluated at `(a, λ)` is `l.1.eval a + l.2.eval a * λ`. -/
noncomputable def sLinEval (l : SLin) (a lam : ℝ) : ℝ :=
  l.1.eval a + l.2.eval a * lam

/-- Helper: `sQuadEval q` evaluated at `(a, λ)` is `q.1.eval a + q.2.1.eval a * λ + q.2.2.eval a * λ^2`. -/
noncomputable def sQuadEval (q : SQuad) (a lam : ℝ) : ℝ :=
  q.1.eval a + q.2.1.eval a * lam + q.2.2.eval a * lam ^ 2

theorem sLinMul_eval (la lb : SLin) (ha1 : 0 < la.1.den) (ha2 : 0 < la.2.den)
    (hb1 : 0 < lb.1.den) (hb2 : 0 < lb.2.den) (a lam : ℝ) :
    sQuadEval (sLinMul la lb) a lam = sLinEval la a lam * sLinEval lb a lam := by
  simp only [sQuadEval, sLinEval, sLinMul]
  rw [SPoly.eval_mul, SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ ha1 hb2) (SPoly.den_pos_mul _ _ ha2 hb1),
    SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul]
  ring

theorem sQuadAdd_eval (qa qb : SQuad)
    (ha0 : 0 < qa.1.den) (ha1 : 0 < qa.2.1.den) (ha2 : 0 < qa.2.2.den)
    (hb0 : 0 < qb.1.den) (hb1 : 0 < qb.2.1.den) (hb2 : 0 < qb.2.2.den) (a lam : ℝ) :
    sQuadEval (sQuadAdd qa qb) a lam = sQuadEval qa a lam + sQuadEval qb a lam := by
  simp only [sQuadEval, sQuadAdd]
  rw [SPoly.eval_add _ _ ha0 hb0, SPoly.eval_add _ _ ha1 hb1, SPoly.eval_add _ _ ha2 hb2]
  ring

theorem sQuadSub_eval (qa qb : SQuad)
    (ha0 : 0 < qa.1.den) (ha1 : 0 < qa.2.1.den) (ha2 : 0 < qa.2.2.den)
    (hb0 : 0 < qb.1.den) (hb1 : 0 < qb.2.1.den) (hb2 : 0 < qb.2.2.den) (a lam : ℝ) :
    sQuadEval (sQuadSub qa qb) a lam = sQuadEval qa a lam - sQuadEval qb a lam := by
  simp only [sQuadEval, sQuadSub]
  rw [SPoly.eval_sub _ _ ha0 hb0, SPoly.eval_sub _ _ ha1 hb1, SPoly.eval_sub _ _ ha2 hb2]
  ring

/-- Bundled positive-denominator predicate for `SLin`. -/
def SLinDenPos (l : SLin) : Prop := 0 < l.1.den ∧ 0 < l.2.den

/-- Bundled positive-denominator predicate for `SQuad`. -/
def SQuadDenPos (q : SQuad) : Prop := 0 < q.1.den ∧ 0 < q.2.1.den ∧ 0 < q.2.2.den

theorem sLinMul_denPos {la lb : SLin} (ha : SLinDenPos la) (hb : SLinDenPos lb) :
    SQuadDenPos (sLinMul la lb) :=
  ⟨SPoly.den_pos_mul _ _ ha.1 hb.1,
    SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ ha.1 hb.2) (SPoly.den_pos_mul _ _ ha.2 hb.1),
    SPoly.den_pos_mul _ _ ha.2 hb.2⟩

theorem sQuadAdd_denPos {qa qb : SQuad} (ha : SQuadDenPos qa) (hb : SQuadDenPos qb) :
    SQuadDenPos (sQuadAdd qa qb) :=
  ⟨SPoly.den_pos_add _ _ ha.1 hb.1, SPoly.den_pos_add _ _ ha.2.1 hb.2.1, SPoly.den_pos_add _ _ ha.2.2 hb.2.2⟩

theorem sQuadSub_denPos {qa qb : SQuad} (ha : SQuadDenPos qa) (hb : SQuadDenPos qb) :
    SQuadDenPos (sQuadSub qa qb) :=
  ⟨SPoly.den_pos_sub _ _ ha.1 hb.1, SPoly.den_pos_sub _ _ ha.2.1 hb.2.1, SPoly.den_pos_sub _ _ ha.2.2 hb.2.2⟩

theorem sLinMul_eval_of_denPos {la lb : SLin} (ha : SLinDenPos la) (hb : SLinDenPos lb) (a lam : ℝ) :
    sQuadEval (sLinMul la lb) a lam = sLinEval la a lam * sLinEval lb a lam :=
  sLinMul_eval la lb ha.1 ha.2 hb.1 hb.2 a lam

theorem sQuadAdd_eval_of_denPos {qa qb : SQuad} (ha : SQuadDenPos qa) (hb : SQuadDenPos qb) (a lam : ℝ) :
    sQuadEval (sQuadAdd qa qb) a lam = sQuadEval qa a lam + sQuadEval qb a lam :=
  sQuadAdd_eval qa qb ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2 a lam

theorem sQuadSub_eval_of_denPos {qa qb : SQuad} (ha : SQuadDenPos qa) (hb : SQuadDenPos qb) (a lam : ℝ) :
    sQuadEval (sQuadSub qa qb) a lam = sQuadEval qa a lam - sQuadEval qb a lam :=
  sQuadSub_eval qa qb ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2 a lam

private theorem quartic_golden_case2_endpoint {a0 a1 m6n m2n : ℤ} {dP : SPoly} {rv_l : SLin}
    {a lam : ℝ} (hord : a0 < a1) (ha1 : a < 1)
    (halo : (a0 : ℝ) / 1000 ≤ a) (hahi : a ≤ (a1 : ℝ) / 1000)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hdP_den : 0 < dP.den) (hrv1 : 0 < rv_l.1.den) (hrv2 : 0 < rv_l.2.den)
    (hchk : checkCase2Endpoint a0 a1 dP m6n m2n rv_l = true) :
    let d_cut := dP.eval a
    let d := lam * d_cut
    let m6 := (m6n : ℝ) / 1000
    let m2 := (m2n : ℝ) / 1000
    let ytCapR := (3 / 10 : ℝ) * (1 - a)
    let u3_cap := 2 * m2 * d_cut
    let iv_cap := 9 * d_cut * ytCapR + 3 * m6 * d_cut
    let C0 := q4_C0.eval a
    let C1 := q4_C1.eval a
    let C2 := q4_C2.eval a
    let D0 := q4_D0.eval a
    let D1 := q4_D1.eval a
    let D2 := q4_D2.eval a
    let H0 := q4_H0.eval a
    let H1 := q4_H1.eval a
    let H2 := q4_H2.eval a
    let imPi_cap := 3 * ytCapR + (iv_cap + u3_cap) * lam
    let imE2_cap := 3 * D1 * ytCapR + (D2 * iv_cap + 3 * a ^ 2 * u3_cap) * lam
    let imCe_cap := 3 * (-H1) * ytCapR + (H2 * iv_cap + 3 * a * u3_cap) * lam
    let imJ_cap := 3 * C1 * ytCapR + (C2 * iv_cap + a ^ 3 * u3_cap) * lam
    let rve := sLinEval rv_l a lam
    let p0e := 1 - 3 * d + rve
    let j0e := C0 + 3 * C1 * d + C2 * rve
    let jme := j0e - a ^ 3 * (u3_cap * lam)
    let e2e := D0 + 3 * D1 * d + D2 * rve
    let cee := H0 + 3 * H1 * d + H2 * rve
    0 < p0e ∧ 0 < jme ∧ 0 < e2e ∧ 0 < -cee ∧
      (p0e + u3_cap * lam) ^ 2 - jme ^ 2 + imPi_cap ^ 2 + (p0e * e2e + cee * j0e) +
        (u3_cap * lam) * (e2e + 3 * a ^ 2 * p0e + 3 * a * j0e + a ^ 3 * (-cee) + 6 * (u3_cap * lam)) +
        (imPi_cap * imE2_cap + imCe_cap * imJ_cap) < 0 := by
  dsimp only
  set d_cut := dP.eval a
  set d := lam * d_cut
  set m6 := (m6n : ℝ) / 1000
  set m2 := (m2n : ℝ) / 1000
  set ytCapR := (3 / 10 : ℝ) * (1 - a)
  set u3_cap := 2 * m2 * d_cut
  set iv_cap := 9 * d_cut * ytCapR + 3 * m6 * d_cut
  set C0 := q4_C0.eval a
  set C1 := q4_C1.eval a
  set C2 := q4_C2.eval a
  set D0 := q4_D0.eval a
  set D1 := q4_D1.eval a
  set D2 := q4_D2.eval a
  set H0 := q4_H0.eval a
  set H1 := q4_H1.eval a
  set H2 := q4_H2.eval a
  set imPi_cap := 3 * ytCapR + (iv_cap + u3_cap) * lam
  set imE2_cap := 3 * D1 * ytCapR + (D2 * iv_cap + 3 * a ^ 2 * u3_cap) * lam
  set imCe_cap := 3 * (-H1) * ytCapR + (H2 * iv_cap + 3 * a * u3_cap) * lam
  set imJ_cap := 3 * C1 * ytCapR + (C2 * iv_cap + a ^ 3 * u3_cap) * lam
  unfold checkCase2Endpoint checkCase2Signs at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨hsgn, hbern⟩
  have hlin_pos : ∀ (lf : SLin), 0 < lf.1.den → 0 < lf.2.den →
      lf.1.posOn a0 a1 1000 = true ∧ (lf.1.add lf.2).posOn a0 a1 1000 = true →
      0 < sLinEval lf a lam := by
    intro lf hl1 hl2 hlp
    have h0 := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hlp.1 halo hahi
    have h1 := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hlp.2 halo hahi
    rw [SPoly.eval_add _ _ hl1 hl2] at h1
    have hid : sLinEval lf a lam = (1 - lam) * lf.1.eval a + lam * (lf.1.eval a + lf.2.eval a) := by
      simp only [sLinEval]; ring
    rw [hid]
    have h1l : 0 ≤ 1 - lam := by linarith only [hlam1]
    by_cases hl : lam = 0
    · rw [hl]; linarith only [h0]
    · have hl_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl)
      have hpos1 : 0 ≤ (1 - lam) * lf.1.eval a := mul_nonneg h1l h0.le
      have hpos2 : 0 < lam * (lf.1.eval a + lf.2.eval a) := mul_pos hl_pos h1
      linarith only [hpos1, hpos2]
  set u3P := dP.scaleQ (2 * m2n) 1000
  have hu3P_den : 0 < u3P.den := SPoly.den_pos_scaleQ _ 1000 (by decide) _ hdP_den
  have hu3P_eval : u3P.eval a = u3_cap := by
    simp only [u3P, u3_cap, m2, SPoly.eval_scaleQ]; push_cast; ring
  set ytCapP := q4_oneMA.scaleQ 3 10
  have hytCapP_den : 0 < ytCapP.den := by decide
  have hytCapP_eval : ytCapP.eval a = ytCapR := by
    simp only [ytCapP, ytCapR, SPoly.eval_scaleQ, q4_oneMA_eval]; push_cast; ring
  set imV2P := ((dP.mul ytCapP).scale 9).add (dP.scaleQ (3 * m6n) 1000)
  have himV2P_den : 0 < imV2P.den := SPoly.den_pos_add _ _
    (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ hdP_den hytCapP_den))
    (SPoly.den_pos_scaleQ _ 1000 (by decide) _ hdP_den)
  have himV2P_eval : imV2P.eval a = iv_cap := by
    simp only [imV2P, iv_cap, m6]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ hdP_den hytCapP_den))
      (SPoly.den_pos_scaleQ _ 1000 (by decide) _ hdP_den),
      SPoly.eval_scale, SPoly.eval_mul, hytCapP_eval, SPoly.eval_scaleQ]
    push_cast; ring
  set p0L : SLin := (q4_one.add rv_l.1, rv_l.2.sub (dP.scale 3))
  set j0L : SLin := (q4_C0.add (q4_C2.mul rv_l.1), ((q4_C1.mul dP).scale 3).add (q4_C2.mul rv_l.2))
  set jmL : SLin := (j0L.1, j0L.2.sub (q4_a3.mul u3P))
  set e2L : SLin := (q4_D0.add (q4_D2.mul rv_l.1), ((q4_D1.mul dP).scale 3).add (q4_D2.mul rv_l.2))
  set ceL : SLin := (q4_H0.add (q4_H2.mul rv_l.1), ((q4_H1.mul dP).scale 3).add (q4_H2.mul rv_l.2))
  set negCeL : SLin := (ceL.1.scale (-1), ceL.2.scale (-1))
  have hp0_d1 : 0 < p0L.1.den := SPoly.den_pos_add _ _ (by decide) hrv1
  have hp0_d2 : 0 < p0L.2.den := SPoly.den_pos_sub _ _ hrv2 (SPoly.den_pos_scale _ _ hdP_den)
  have hj0_d1 : 0 < j0L.1.den := SPoly.den_pos_add _ _ q4_C0_den_pos (SPoly.den_pos_mul _ _ q4_C2_den_pos hrv1)
  have hj0_d2 : 0 < j0L.2.den := SPoly.den_pos_add _ _
    (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C1_den_pos hdP_den))
    (SPoly.den_pos_mul _ _ q4_C2_den_pos hrv2)
  have hjm_d2 : 0 < jmL.2.den := SPoly.den_pos_sub _ _ hj0_d2 (SPoly.den_pos_mul _ _ (by decide) hu3P_den)
  have he2_d1 : 0 < e2L.1.den := SPoly.den_pos_add _ _ q4_D0_den_pos (SPoly.den_pos_mul _ _ q4_D2_den_pos hrv1)
  have he2_d2 : 0 < e2L.2.den := SPoly.den_pos_add _ _
    (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D1_den_pos hdP_den))
    (SPoly.den_pos_mul _ _ q4_D2_den_pos hrv2)
  have hce_d1 : 0 < ceL.1.den := SPoly.den_pos_add _ _ q4_H0_den_pos (SPoly.den_pos_mul _ _ q4_H2_den_pos hrv1)
  have hce_d2 : 0 < ceL.2.den := SPoly.den_pos_add _ _
    (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H1_den_pos hdP_den))
    (SPoly.den_pos_mul _ _ q4_H2_den_pos hrv2)
  have hp0_ev : sLinEval p0L a lam = 1 - 3 * d + sLinEval rv_l a lam := by
    simp only [sLinEval, p0L, q4_one, d]
    rw [SPoly.eval_add _ _ (by decide) hrv1, SPoly.eval_sub _ _ hrv2 (SPoly.den_pos_scale _ _ hdP_den),
      SPoly.eval_ofInt, SPoly.eval_scale]; push_cast; ring
  have hj0_ev : sLinEval j0L a lam = C0 + 3 * C1 * d + C2 * sLinEval rv_l a lam := by
    simp only [sLinEval, j0L, d]
    rw [SPoly.eval_add _ _ q4_C0_den_pos (SPoly.den_pos_mul _ _ q4_C2_den_pos hrv1),
      SPoly.eval_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C1_den_pos hdP_den))
        (SPoly.den_pos_mul _ _ q4_C2_den_pos hrv2),
      SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul]
    push_cast; ring
  have hjm_ev : sLinEval jmL a lam = C0 + 3 * C1 * d + C2 * sLinEval rv_l a lam - a ^ 3 * (u3_cap * lam) := by
    have h1 : sLinEval jmL a lam = sLinEval j0L a lam - a ^ 3 * (u3_cap * lam) := by
      simp only [sLinEval, jmL]
      rw [SPoly.eval_sub _ _ hj0_d2 (SPoly.den_pos_mul _ _ (by decide) hu3P_den), SPoly.eval_mul,
        show q4_a3.eval a = a ^ 3 by simp [q4_a3, q4_aP, SPoly.eval_pow, SPoly.eval_varX], hu3P_eval]
      ring
    rw [h1, hj0_ev]
  have he2_ev : sLinEval e2L a lam = D0 + 3 * D1 * d + D2 * sLinEval rv_l a lam := by
    simp only [sLinEval, e2L, d]
    rw [SPoly.eval_add _ _ q4_D0_den_pos (SPoly.den_pos_mul _ _ q4_D2_den_pos hrv1),
      SPoly.eval_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D1_den_pos hdP_den))
        (SPoly.den_pos_mul _ _ q4_D2_den_pos hrv2),
      SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul]
    push_cast; ring
  have hce_ev : sLinEval ceL a lam = H0 + 3 * H1 * d + H2 * sLinEval rv_l a lam := by
    simp only [sLinEval, ceL, d]
    rw [SPoly.eval_add _ _ q4_H0_den_pos (SPoly.den_pos_mul _ _ q4_H2_den_pos hrv1),
      SPoly.eval_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H1_den_pos hdP_den))
        (SPoly.den_pos_mul _ _ q4_H2_den_pos hrv2),
      SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul]
    push_cast; ring
  have hnegCe_ev : sLinEval negCeL a lam = -sLinEval ceL a lam := by
    simp only [sLinEval, negCeL, SPoly.eval_scale]; push_cast; ring
  have hp0_pos : 0 < 1 - 3 * d + sLinEval rv_l a lam := by
    rw [← hp0_ev]; exact hlin_pos p0L hp0_d1 hp0_d2 (hsgn p0L (by simp))
  have hjm_pos : 0 < C0 + 3 * C1 * d + C2 * sLinEval rv_l a lam - a ^ 3 * (u3_cap * lam) := by
    rw [← hjm_ev]; exact hlin_pos jmL hj0_d1 hjm_d2 (hsgn jmL (by simp))
  have he2_pos : 0 < D0 + 3 * D1 * d + D2 * sLinEval rv_l a lam := by
    rw [← he2_ev]; exact hlin_pos e2L he2_d1 he2_d2 (hsgn e2L (by simp))
  have hnegCe_pos : 0 < -(H0 + 3 * H1 * d + H2 * sLinEval rv_l a lam) := by
    rw [← hce_ev, ← hnegCe_ev]
    exact hlin_pos negCeL (SPoly.den_pos_scale _ _ hce_d1) (SPoly.den_pos_scale _ _ hce_d2)
      (hsgn negCeL (by simp))
  set totQ := q4_case2TotQuad dP m6n m2n rv_l
  have hbern_pos : ∀ bp ∈ [totQ.1.scale (-1), (totQ.1.add (totQ.2.1.scaleQ 1 2)).scale (-1),
      (totQ.1.add (totQ.2.1.add totQ.2.2)).scale (-1)], 0 < bp.eval a := by
    intro bp hbp
    have hb := hbern bp hbp
    by_cases ha1eq : a1 == 1000
    · simp only [ha1eq, ↓reduceIte] at hb
      exact SPoly.eval_pos_of_div1mXPosOn _ 1 a0 a1 1000 (by decide) hord hb halo hahi ha1
    · simp only [ha1eq, Bool.false_eq_true, ↓reduceIte] at hb
      exact SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hb halo hahi
  set p0u3L : SLin := (p0L.1, p0L.2.add u3P)
  set imPiL : SLin := (ytCapP.scale 3, imV2P.add u3P)
  set u3L : SLin := (SPoly.ofInt 0, u3P)
  set afP0 := (e2L.1.add ((q4_a2.mul p0L.1).scale 3)).add (((q4_aP.mul j0L.1).scale 3).add (q4_a3.mul negCeL.1))
  set afP1 := ((e2L.2.add ((q4_a2.mul p0L.2).scale 3)).add (((q4_aP.mul j0L.2).scale 3).add (q4_a3.mul negCeL.2))).add (u3P.scale 6)
  set afPL : SLin := (afP0, afP1)
  set imE2L : SLin := ((q4_D1.mul ytCapP).scale 3, (q4_D2.mul imV2P).add ((q4_a2.mul u3P).scale 3))
  set imCeL : SLin := (((q4_H1.scale (-1)).mul ytCapP).scale 3, (q4_H2.mul imV2P).add ((q4_aP.mul u3P).scale 3))
  set imJL : SLin := ((q4_C1.mul ytCapP).scale 3, (q4_C2.mul imV2P).add (q4_a3.mul u3P))
  have hp0_dp : SLinDenPos p0L := ⟨hp0_d1, hp0_d2⟩
  have hj0_dp : SLinDenPos j0L := ⟨hj0_d1, hj0_d2⟩
  have hjm_dp : SLinDenPos jmL := ⟨hj0_d1, hjm_d2⟩
  have he2_dp : SLinDenPos e2L := ⟨he2_d1, he2_d2⟩
  have hce_dp : SLinDenPos ceL := ⟨hce_d1, hce_d2⟩
  have hp0u3_dp : SLinDenPos p0u3L := ⟨hp0_d1, SPoly.den_pos_add _ _ hp0_d2 hu3P_den⟩
  have himPi_dp : SLinDenPos imPiL := ⟨SPoly.den_pos_scale _ _ hytCapP_den, SPoly.den_pos_add _ _ himV2P_den hu3P_den⟩
  have hu3L_dp : SLinDenPos u3L := ⟨(by decide : 0 < (SPoly.ofInt 0).den), hu3P_den⟩
  have hafP_dp : SLinDenPos afPL :=
    ⟨SPoly.den_pos_add _ _
        (SPoly.den_pos_add _ _ he2_d1 (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hp0_d1)))
        (SPoly.den_pos_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hj0_d1))
          (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ hce_d1))),
      SPoly.den_pos_add _ _
        (SPoly.den_pos_add _ _
          (SPoly.den_pos_add _ _ he2_d2 (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hp0_d2)))
          (SPoly.den_pos_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hj0_d2))
            (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ hce_d2))))
        (SPoly.den_pos_scale _ _ hu3P_den)⟩
  have himE2_dp : SLinDenPos imE2L :=
    ⟨SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D1_den_pos hytCapP_den),
      SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos himV2P_den)
        (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den))⟩
  have himCe_dp : SLinDenPos imCeL :=
    ⟨SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H1_den_pos) hytCapP_den),
      SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos himV2P_den)
        (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den))⟩
  have himJ_dp : SLinDenPos imJL :=
    ⟨SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C1_den_pos hytCapP_den),
      SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos himV2P_den)
        (SPoly.den_pos_mul _ _ (by decide) hu3P_den)⟩
  set qA1 := sQuadSub (sLinMul p0u3L p0u3L) (sLinMul jmL jmL)
  set qA := sQuadAdd qA1 (sLinMul imPiL imPiL)
  set qB1 := sQuadAdd (sLinMul p0L e2L) (sLinMul ceL j0L)
  set qB2 := sQuadAdd (sLinMul imPiL imE2L) (sLinMul imCeL imJL)
  set qB3 := sQuadAdd (sLinMul u3L afPL) qB2
  set qB := sQuadAdd qB1 qB3
  have hqA1_dp : SQuadDenPos qA1 := sQuadSub_denPos (sLinMul_denPos hp0u3_dp hp0u3_dp) (sLinMul_denPos hjm_dp hjm_dp)
  have hqA_dp : SQuadDenPos qA := sQuadAdd_denPos hqA1_dp (sLinMul_denPos himPi_dp himPi_dp)
  have hqB1_dp : SQuadDenPos qB1 := sQuadAdd_denPos (sLinMul_denPos hp0_dp he2_dp) (sLinMul_denPos hce_dp hj0_dp)
  have hqB2_dp : SQuadDenPos qB2 := sQuadAdd_denPos (sLinMul_denPos himPi_dp himE2_dp) (sLinMul_denPos himCe_dp himJ_dp)
  have hqB3_dp : SQuadDenPos qB3 := sQuadAdd_denPos (sLinMul_denPos hu3L_dp hafP_dp) hqB2_dp
  have hqB_dp : SQuadDenPos qB := sQuadAdd_denPos hqB1_dp hqB3_dp
  have htot_eq_q : totQ = sQuadAdd qA qB := rfl
  have htot_dp : SQuadDenPos totQ := by rw [htot_eq_q]; exact sQuadAdd_denPos hqA_dp hqB_dp
  have hb0_pos : 0 < -totQ.1.eval a := by
    have h := hbern_pos (totQ.1.scale (-1)) (by simp)
    rw [SPoly.eval_scale] at h; push_cast at h; linarith only [h]
  have hb1_pos : 0 < -(totQ.1.eval a + totQ.2.1.eval a / 2) := by
    have h := hbern_pos ((totQ.1.add (totQ.2.1.scaleQ 1 2)).scale (-1)) (by simp)
    rw [SPoly.eval_scale, SPoly.eval_add _ _ htot_dp.1 (SPoly.den_pos_scaleQ 1 2 (by decide) _ htot_dp.2.1),
      SPoly.eval_scaleQ] at h
    push_cast at h; linarith only [h]
  have hb2_pos : 0 < -(totQ.1.eval a + totQ.2.1.eval a + totQ.2.2.eval a) := by
    have h := hbern_pos ((totQ.1.add (totQ.2.1.add totQ.2.2)).scale (-1)) (by simp)
    rw [SPoly.eval_scale, SPoly.eval_add _ _ htot_dp.1 (SPoly.den_pos_add _ _ htot_dp.2.1 htot_dp.2.2),
      SPoly.eval_add _ _ htot_dp.2.1 htot_dp.2.2] at h
    push_cast at h; linarith only [h]
  have htot_neg : sQuadEval totQ a lam < 0 :=
    quad_neg_on_unit_interval hlam0 hlam1 hb0_pos hb1_pos hb2_pos
  have htot_eq : sQuadEval totQ a lam =
      ((1 - 3 * d + sLinEval rv_l a lam) + u3_cap * lam) ^ 2 -
      (C0 + 3 * C1 * d + C2 * sLinEval rv_l a lam - a ^ 3 * (u3_cap * lam)) ^ 2 +
      imPi_cap ^ 2 +
      ((1 - 3 * d + sLinEval rv_l a lam) * (D0 + 3 * D1 * d + D2 * sLinEval rv_l a lam) +
        (H0 + 3 * H1 * d + H2 * sLinEval rv_l a lam) * (C0 + 3 * C1 * d + C2 * sLinEval rv_l a lam)) +
      (u3_cap * lam) * ((D0 + 3 * D1 * d + D2 * sLinEval rv_l a lam) +
        3 * a ^ 2 * (1 - 3 * d + sLinEval rv_l a lam) +
        3 * a * (C0 + 3 * C1 * d + C2 * sLinEval rv_l a lam) +
        a ^ 3 * (-(H0 + 3 * H1 * d + H2 * sLinEval rv_l a lam)) + 6 * (u3_cap * lam)) +
      (imPi_cap * imE2_cap + imCe_cap * imJ_cap) := by
    rw [htot_eq_q, sQuadAdd_eval_of_denPos hqA_dp hqB_dp,
      sQuadAdd_eval_of_denPos hqA1_dp (sLinMul_denPos himPi_dp himPi_dp),
      sQuadSub_eval_of_denPos (sLinMul_denPos hp0u3_dp hp0u3_dp) (sLinMul_denPos hjm_dp hjm_dp),
      sQuadAdd_eval_of_denPos hqB1_dp hqB3_dp,
      sQuadAdd_eval_of_denPos (sLinMul_denPos hp0_dp he2_dp) (sLinMul_denPos hce_dp hj0_dp),
      sQuadAdd_eval_of_denPos (sLinMul_denPos hu3L_dp hafP_dp) hqB2_dp,
      sQuadAdd_eval_of_denPos (sLinMul_denPos himPi_dp himE2_dp) (sLinMul_denPos himCe_dp himJ_dp),
      sLinMul_eval_of_denPos hp0u3_dp hp0u3_dp, sLinMul_eval_of_denPos hjm_dp hjm_dp,
      sLinMul_eval_of_denPos himPi_dp himPi_dp, sLinMul_eval_of_denPos hp0_dp he2_dp,
      sLinMul_eval_of_denPos hce_dp hj0_dp, sLinMul_eval_of_denPos hu3L_dp hafP_dp,
      sLinMul_eval_of_denPos himPi_dp himE2_dp, sLinMul_eval_of_denPos himCe_dp himJ_dp]
    have hp0u3_ev : sLinEval p0u3L a lam = (1 - 3 * d + sLinEval rv_l a lam) + u3_cap * lam := by
      rw [← hp0_ev]; simp only [sLinEval, p0u3L]; rw [SPoly.eval_add _ _ hp0_d2 hu3P_den, hu3P_eval]; ring
    have himPi_ev : sLinEval imPiL a lam = imPi_cap := by
      simp only [sLinEval, imPiL, imPi_cap]
      rw [SPoly.eval_scale, SPoly.eval_add _ _ himV2P_den hu3P_den, hytCapP_eval, himV2P_eval, hu3P_eval]
      push_cast; ring
    have hu3L_ev : sLinEval u3L a lam = u3_cap * lam := by
      simp only [sLinEval, u3L, SPoly.eval_ofInt, hu3P_eval]; push_cast; ring
    have hafP_ev : sLinEval afPL a lam =
        (D0 + 3 * D1 * d + D2 * sLinEval rv_l a lam) + 3 * a ^ 2 * (1 - 3 * d + sLinEval rv_l a lam) +
          3 * a * (C0 + 3 * C1 * d + C2 * sLinEval rv_l a lam) +
          a ^ 3 * (-(H0 + 3 * H1 * d + H2 * sLinEval rv_l a lam)) + 6 * (u3_cap * lam) := by
      rw [← he2_ev, ← hp0_ev, ← hj0_ev, ← hce_ev, ← hnegCe_ev]
      simp only [sLinEval, afPL, afP0, afP1]
      rw [SPoly.eval_add _ _ (SPoly.den_pos_add _ _ he2_d1 (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hp0_d1)))
          (SPoly.den_pos_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hj0_d1)) (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ hce_d1))),
        SPoly.eval_add _ _ he2_d1 (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hp0_d1)),
        SPoly.eval_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hj0_d1)) (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ hce_d1)),
        SPoly.eval_add _ _ (SPoly.den_pos_add _ _ (SPoly.den_pos_add _ _ he2_d2 (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hp0_d2))) (SPoly.den_pos_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hj0_d2)) (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ hce_d2)))) (SPoly.den_pos_scale _ _ hu3P_den),
        SPoly.eval_add _ _ (SPoly.den_pos_add _ _ he2_d2 (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hp0_d2))) (SPoly.den_pos_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hj0_d2)) (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ hce_d2))),
        SPoly.eval_add _ _ he2_d2 (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hp0_d2)),
        SPoly.eval_add _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hj0_d2)) (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ hce_d2)),
        SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_scale,
        SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul,
        show q4_a2.eval a = a ^ 2 by simp [q4_a2, q4_aP, SPoly.eval_pow, SPoly.eval_varX],
        show q4_a3.eval a = a ^ 3 by simp [q4_a3, q4_aP, SPoly.eval_pow, SPoly.eval_varX],
        show q4_aP.eval a = a by exact SPoly.eval_varX a, hu3P_eval]
      push_cast; ring
    have himE2_ev : sLinEval imE2L a lam = imE2_cap := by
      simp only [sLinEval, imE2L, imE2_cap]
      rw [SPoly.eval_scale, SPoly.eval_mul, SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos himV2P_den)
        (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den)),
        SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul,
        show q4_a2.eval a = a ^ 2 by simp [q4_a2, q4_aP, SPoly.eval_pow, SPoly.eval_varX],
        hytCapP_eval, himV2P_eval, hu3P_eval]
      push_cast; ring
    have himCe_ev : sLinEval imCeL a lam = imCe_cap := by
      simp only [sLinEval, imCeL, imCe_cap]
      rw [SPoly.eval_scale, SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos himV2P_den)
        (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den)),
        SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul,
        show q4_aP.eval a = a by exact SPoly.eval_varX a, hytCapP_eval, himV2P_eval, hu3P_eval]
      push_cast; ring
    have himJ_ev : sLinEval imJL a lam = imJ_cap := by
      simp only [sLinEval, imJL, imJ_cap]
      rw [SPoly.eval_scale, SPoly.eval_mul, SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos himV2P_den)
        (SPoly.den_pos_mul _ _ (by decide) hu3P_den),
        SPoly.eval_mul, SPoly.eval_mul,
        show q4_a3.eval a = a ^ 3 by simp [q4_a3, q4_aP, SPoly.eval_pow, SPoly.eval_varX],
        hytCapP_eval, himV2P_eval, hu3P_eval]
      push_cast; ring
    rw [hp0u3_ev, hjm_ev, himPi_ev, hp0_ev, he2_ev, hce_ev, hj0_ev, hu3L_ev, hafP_ev, himE2_ev, himCe_ev, himJ_ev]
    ring
  exact ⟨hp0_pos, hjm_pos, he2_pos, hnegCe_pos, htot_eq ▸ htot_neg⟩

private theorem quartic_golden_case2 {a0 a1 m6n m2n : ℤ} {dP : SPoly}
    {a d yt lam ab : ℝ} {U₁ V₂ U₃ Pi_ Jt E2P CE1_bar : ℂ}
    (hord : a0 < a1) (ha0 : 0 < a) (ha1 : a < 1)
    (halo : (a0 : ℝ) / 1000 ≤ a) (hahi : a ≤ (a1 : ℝ) / 1000)
    (hdP_den : 0 < dP.den) (hd_nn : 0 ≤ d) (hd_cut_pos : 0 < dP.eval a)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hd_eq_lam : d = lam * dP.eval a)
    (hm2_posR : 0 < (m2n : ℝ) / 1000)
    (hC1_pos : 0 < q4_C1.eval a) (hC2_pos : 0 < q4_C2.eval a)
    (hD1_pos : 0 < q4_D1.eval a) (hD2_pos : 0 < q4_D2.eval a)
    (hH1_neg : q4_H1.eval a < 0) (hH2_pos : 0 < q4_H2.eval a)
    (hgold : ‖conj Pi_ * E2P + CE1_bar * Jt‖ ≤ ‖Pi_‖ ^ 2 - ‖Jt‖ ^ 2)
    (hU1_re : U₁.re = 3 * d) (hU1_im : U₁.im = -3 * yt)
    (hPi__eq : Pi_ = 1 - U₁ + V₂ - U₃)
    (hJt_U : Jt = (q4_C0.eval a : ℂ) + (q4_C1.eval a : ℂ) * U₁ + (q4_C2.eval a : ℂ) * V₂ + (a : ℂ) ^ 3 * U₃)
    (hE2P_U : E2P = (q4_D0.eval a : ℂ) + (q4_D1.eval a : ℂ) * U₁ + (q4_D2.eval a : ℂ) * V₂ - 3 * (a : ℂ) ^ 2 * U₃)
    (hCE1_U : CE1_bar = (q4_H0.eval a : ℂ) + (q4_H1.eval a : ℂ) * conj U₁ + (q4_H2.eval a : ℂ) * conj V₂ - 3 * (a : ℂ) * conj U₃)
    (hrv_lo : -3 * yt ^ 2 ≤ V₂.re) (hrv_hi : V₂.re ≤ 3 * d + 3 * d ^ 2)
    (hiv_eq : V₂.im = -9 * d * yt - ab) (hab_le : |ab| ≤ 3 * ((m6n : ℝ) / 1000) * d)
    (hU3_re_le : |U₃.re| ≤ 2 * ((m2n : ℝ) / 1000) * d)
    (hU3_im_le : |U₃.im| ≤ 2 * ((m2n : ℝ) / 1000) * d)
    (hcase : |yt| ≤ (3 / 10 : ℝ) * (1 - a))
    (hrvQuad : ((q4_one.sub q4_C2.sq).add (q4_D2.add (q4_H2.mul q4_C2))).posOn a0 a1 1000 = true)
    (hc2Lo : checkCase2Endpoint a0 a1 dP m6n m2n ((q4_oneMA.scaleQ 3 10).sq.scale (-3), SPoly.ofInt 0) = true)
    (hc2Hi : checkCase2Endpoint a0 a1 dP m6n m2n (SPoly.ofInt 0, ((SPoly.ofInt 3).add (dP.scale 3)).mul dP) = true) :
    False := by
  set d_cut := dP.eval a
  set m6 := (m6n : ℝ) / 1000
  set m2 := (m2n : ℝ) / 1000
  set C0 := q4_C0.eval a; set C1 := q4_C1.eval a; set C2 := q4_C2.eval a
  set D0 := q4_D0.eval a; set D1 := q4_D1.eval a; set D2 := q4_D2.eval a
  set H0 := q4_H0.eval a; set H1 := q4_H1.eval a; set H2 := q4_H2.eval a
  set u := |yt|
  set ytCapR := (3 / 10 : ℝ) * (1 - a)
  set rv := V₂.re
  set iv := V₂.im
  set sCapR := ytCapR ^ 2
  set u3_cap := 2 * m2 * d_cut
  set iv_cap := 9 * d_cut * ytCapR + 3 * m6 * d_cut
  set imPi_cap := 3 * ytCapR + (iv_cap + u3_cap) * lam
  set imE2_cap := 3 * D1 * ytCapR + (D2 * iv_cap + 3 * a ^ 2 * u3_cap) * lam
  set imCe_cap := 3 * (-H1) * ytCapR + (H2 * iv_cap + 3 * a * u3_cap) * lam
  set imJ_cap := 3 * C1 * ytCapR + (C2 * iv_cap + a ^ 3 * u3_cap) * lam
  have hre_gold : 0 ≤ (‖Pi_‖ ^ 2 - ‖Jt‖ ^ 2) + (conj Pi_ * E2P + CE1_bar * Jt).re := by
    have hneg := neg_le_of_abs_le (Complex.abs_re_le_norm (conj Pi_ * E2P + CE1_bar * Jt))
    linarith only [hgold, hneg]
  have hrv_lo' : -3 * sCapR ≤ rv := by
    have hyt2 : yt ^ 2 ≤ sCapR := by
      rw [← sq_abs yt]; exact pow_le_pow_left₀ (abs_nonneg yt) hcase 2
    linarith only [hrv_lo, hyt2]
  have hrv_hi' : rv ≤ (3 + 3 * d_cut) * d_cut * lam := by
    have hlam_sq : lam ^ 2 ≤ lam := by nlinarith only [hlam0, hlam1]
    have h1 : 3 * d + 3 * d ^ 2 = 3 * d_cut * lam + 3 * d_cut ^ 2 * lam ^ 2 := by
      rw [hd_eq_lam]; ring
    have h2 : 3 * d_cut ^ 2 * lam ^ 2 ≤ 3 * d_cut ^ 2 * lam :=
      mul_le_mul_of_nonneg_left hlam_sq (by positivity)
    have h3 : 3 * d_cut * lam + 3 * d_cut ^ 2 * lam = (3 + 3 * d_cut) * d_cut * lam := by ring
    linarith only [hrv_hi, h1, h2, h3]
  have hiv_le : |iv| ≤ iv_cap * lam := by
    have h1 : |iv| ≤ 9 * d * u + |ab| := by
      rw [show iv = -9 * d * yt - ab from hiv_eq]
      calc |-9 * d * yt - ab| ≤ |-9 * d * yt| + |ab| := abs_sub _ _
        _ = 9 * d * u + |ab| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9),
            abs_of_nonneg hd_nn]
    have h2 : 9 * d * u ≤ 9 * d * ytCapR := mul_le_mul_of_nonneg_left hcase (by positivity)
    have h3 : iv_cap * lam = 9 * d * ytCapR + 3 * m6 * d := by
      simp only [iv_cap]; rw [hd_eq_lam]; ring
    linarith only [h1, h2, h3, hab_le]
  have hU3_lam : 2 * m2 * d = u3_cap * lam := by simp only [u3_cap]; rw [hd_eq_lam]; ring
  have hPi__re : Pi_.re = (1 - 3 * d + rv) - U₃.re := by
    rw [hPi__eq]; simp only [Complex.sub_re, Complex.add_re, Complex.one_re, hU1_re, rv]
  have hPi__im : Pi_.im = 3 * yt + iv - U₃.im := by
    rw [hPi__eq]; simp only [Complex.sub_im, Complex.add_im, Complex.one_im, hU1_im, iv]; ring
  have hJt_re : Jt.re = (C0 + 3 * C1 * d + C2 * rv) + a ^ 3 * U₃.re := by
    have ha3 : (a : ℂ) ^ 3 = ((a ^ 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [hJt_U, ha3]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hU1_re, rv, zero_mul, sub_zero, C0, C1, C2]; ring
  have hJt_im : Jt.im = -3 * C1 * yt + C2 * iv + a ^ 3 * U₃.im := by
    have ha3 : (a : ℂ) ^ 3 = ((a ^ 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [hJt_U, ha3]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hU1_im, iv, zero_mul, add_zero, C1, C2]; ring
  have hE2_re : E2P.re = (D0 + 3 * D1 * d + D2 * rv) - 3 * a ^ 2 * U₃.re := by
    have h3a2 : (3 : ℂ) * (a : ℂ) ^ 2 = ((3 * a ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hE2P_U, h3a2]; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hU1_re, rv, zero_mul, sub_zero, D0, D1, D2]; ring
  have hE2_im : E2P.im = -3 * D1 * yt + D2 * iv - 3 * a ^ 2 * U₃.im := by
    have h3a2 : (3 : ℂ) * (a : ℂ) ^ 2 = ((3 * a ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hE2P_U, h3a2]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hU1_im, iv, zero_mul, add_zero, D1, D2]; ring
  have hCE_re : CE1_bar.re = (H0 + 3 * H1 * d + H2 * rv) - 3 * a * U₃.re := by
    have h3a : (3 : ℂ) * (a : ℂ) = ((3 * a : ℝ) : ℂ) := by push_cast; rfl
    rw [hCE1_U, h3a]; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hU1_re, rv, zero_mul, sub_zero, H0, H1, H2]; ring
  have hCE_im : CE1_bar.im = 3 * H1 * yt - H2 * iv + 3 * a * U₃.im := by
    have h3a : (3 : ℂ) * (a : ℂ) = ((3 * a : ℝ) : ℂ) := by push_cast; rfl
    rw [hCE1_U, h3a]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hU1_im, iv, zero_mul, add_zero, H1, H2]; ring
  have hPi__im_le : |Pi_.im| ≤ imPi_cap := by
    rw [hPi__im]
    calc |3 * yt + iv - U₃.im| ≤ |3 * yt + iv| + |U₃.im| := abs_sub _ _
      _ ≤ |3 * yt| + |iv| + |U₃.im| := by linarith only [abs_add_le (3 * yt) iv]
      _ = 3 * u + |iv| + |U₃.im| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ imPi_cap := by simp only [imPi_cap]; linarith only [hcase, hiv_le, hU3_im_le, hU3_lam]
  have hE2_im_le : |E2P.im| ≤ imE2_cap := by
    rw [hE2_im]
    calc |-3 * D1 * yt + D2 * iv - 3 * a ^ 2 * U₃.im|
        ≤ |-3 * D1 * yt + D2 * iv| + |3 * a ^ 2 * U₃.im| := abs_sub _ _
      _ ≤ |-3 * D1 * yt| + |D2 * iv| + |3 * a ^ 2 * U₃.im| := by linarith only [abs_add_le (-3 * D1 * yt) (D2 * iv)]
      _ = 3 * D1 * u + D2 * |iv| + 3 * a ^ 2 * |U₃.im| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg hD1_pos.le, abs_mul, abs_of_nonneg hD2_pos.le,
            abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a ^ 2)]
      _ ≤ imE2_cap := by
          simp only [imE2_cap]
          have h1 : 3 * D1 * u ≤ 3 * D1 * ytCapR := mul_le_mul_of_nonneg_left hcase (by positivity)
          have h2 : D2 * |iv| ≤ D2 * (iv_cap * lam) := mul_le_mul_of_nonneg_left hiv_le hD2_pos.le
          have h3 : 3 * a ^ 2 * |U₃.im| ≤ 3 * a ^ 2 * (u3_cap * lam) :=
            mul_le_mul_of_nonneg_left (hU3_im_le.trans_eq hU3_lam) (by positivity)
          linarith only [h1, h2, h3]
  have hCE_im_le : |CE1_bar.im| ≤ imCe_cap := by
    rw [hCE_im]
    calc |3 * H1 * yt - H2 * iv + 3 * a * U₃.im|
        ≤ |3 * H1 * yt - H2 * iv| + |3 * a * U₃.im| := abs_add_le _ _
      _ ≤ |3 * H1 * yt| + |H2 * iv| + |3 * a * U₃.im| := by linarith only [abs_sub (3 * H1 * yt) (H2 * iv)]
      _ = 3 * (-H1) * u + H2 * |iv| + 3 * a * |U₃.im| := by
          have h3H1 : |3 * H1| = 3 * (-H1) := by rw [abs_of_neg (by linarith only [hH1_neg])]; ring
          rw [abs_mul, h3H1, abs_mul, abs_of_nonneg hH2_pos.le,
            abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a)]
      _ ≤ imCe_cap := by
          simp only [imCe_cap]
          have h1 : 3 * (-H1) * u ≤ 3 * (-H1) * ytCapR := mul_le_mul_of_nonneg_left hcase (by linarith only [hH1_neg])
          have h2 : H2 * |iv| ≤ H2 * (iv_cap * lam) := mul_le_mul_of_nonneg_left hiv_le hH2_pos.le
          have h3 : 3 * a * |U₃.im| ≤ 3 * a * (u3_cap * lam) :=
            mul_le_mul_of_nonneg_left (hU3_im_le.trans_eq hU3_lam) (by positivity)
          linarith only [h1, h2, h3]
  have hJt_im_le : |Jt.im| ≤ imJ_cap := by
    rw [hJt_im]
    calc |-3 * C1 * yt + C2 * iv + a ^ 3 * U₃.im|
        ≤ |-3 * C1 * yt + C2 * iv| + |a ^ 3 * U₃.im| := abs_add_le _ _
      _ ≤ |-3 * C1 * yt| + |C2 * iv| + |a ^ 3 * U₃.im| := by linarith only [abs_add_le (-3 * C1 * yt) (C2 * iv)]
      _ = 3 * C1 * u + C2 * |iv| + a ^ 3 * |U₃.im| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg hC1_pos.le, abs_mul, abs_of_nonneg hC2_pos.le,
            abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 3)]
      _ ≤ imJ_cap := by
          simp only [imJ_cap]
          have h1 : 3 * C1 * u ≤ 3 * C1 * ytCapR := mul_le_mul_of_nonneg_left hcase (by positivity)
          have h2 : C2 * |iv| ≤ C2 * (iv_cap * lam) := mul_le_mul_of_nonneg_left hiv_le hC2_pos.le
          have h3 : a ^ 3 * |U₃.im| ≤ a ^ 3 * (u3_cap * lam) :=
            mul_le_mul_of_nonneg_left (hU3_im_le.trans_eq hU3_lam) (by positivity)
          linarith only [h1, h2, h3]
  -- Apply endpoint helper to `rvLoL` and `rvHiL`:
  set rvLoL : SLin := ((q4_oneMA.scaleQ 3 10).sq.scale (-3), SPoly.ofInt 0)
  set rvHiL : SLin := (SPoly.ofInt 0, ((SPoly.ofInt 3).add (dP.scale 3)).mul dP)
  have hrvHi_d1 : 0 < rvHiL.1.den := by show 0 < (SPoly.ofInt 0).den; decide
  have hrvHi_d2 : 0 < rvHiL.2.den :=
    SPoly.den_pos_mul _ _ (SPoly.den_pos_add _ _ (by decide) (SPoly.den_pos_scale _ _ hdP_den)) hdP_den
  have hLo := quartic_golden_case2_endpoint hord ha1 halo hahi hlam0 hlam1 hdP_den (by decide) (by decide) hc2Lo
  have hHi := quartic_golden_case2_endpoint hord ha1 halo hahi hlam0 hlam1 hdP_den hrvHi_d1 hrvHi_d2 hc2Hi
  dsimp only at hLo hHi
  have hrvLo_ev : sLinEval rvLoL a lam = -3 * sCapR := by
    simp only [sLinEval, rvLoL, sCapR, ytCapR]
    rw [SPoly.eval_scale, SPoly.eval_sq, SPoly.eval_scaleQ, q4_oneMA_eval, SPoly.eval_ofInt]
    push_cast; ring
  have hrvHi_ev : sLinEval rvHiL a lam = (3 + 3 * d_cut) * d_cut * lam := by
    simp only [sLinEval, rvHiL]
    rw [SPoly.eval_ofInt, SPoly.eval_mul, SPoly.eval_add _ _ (by decide) (SPoly.den_pos_scale _ _ hdP_den),
      SPoly.eval_ofInt, SPoly.eval_scale]
    push_cast; ring
  rw [← hd_eq_lam, hrvLo_ev] at hLo
  rw [← hd_eq_lam, hrvHi_ev] at hHi
  change 0 < (1 - 3 * d + -3 * sCapR) ∧
    0 < (C0 + 3 * C1 * d + C2 * (-3 * sCapR) - a ^ 3 * (u3_cap * lam)) ∧
    0 < (D0 + 3 * D1 * d + D2 * (-3 * sCapR)) ∧
    0 < -(H0 + 3 * H1 * d + H2 * (-3 * sCapR)) ∧
    ((1 - 3 * d + -3 * sCapR) + u3_cap * lam) ^ 2 -
      (C0 + 3 * C1 * d + C2 * (-3 * sCapR) - a ^ 3 * (u3_cap * lam)) ^ 2 +
      imPi_cap ^ 2 + ((1 - 3 * d + -3 * sCapR) * (D0 + 3 * D1 * d + D2 * (-3 * sCapR)) +
        (H0 + 3 * H1 * d + H2 * (-3 * sCapR)) * (C0 + 3 * C1 * d + C2 * (-3 * sCapR))) +
      (u3_cap * lam) * ((D0 + 3 * D1 * d + D2 * (-3 * sCapR)) +
        3 * a ^ 2 * (1 - 3 * d + -3 * sCapR) +
        3 * a * (C0 + 3 * C1 * d + C2 * (-3 * sCapR)) +
        a ^ 3 * (-(H0 + 3 * H1 * d + H2 * (-3 * sCapR))) + 6 * (u3_cap * lam)) +
      (imPi_cap * imE2_cap + imCe_cap * imJ_cap) < 0 at hLo
  change 0 < (1 - 3 * d + (3 + 3 * d_cut) * d_cut * lam) ∧
    0 < (C0 + 3 * C1 * d + C2 * ((3 + 3 * d_cut) * d_cut * lam) - a ^ 3 * (u3_cap * lam)) ∧
    0 < (D0 + 3 * D1 * d + D2 * ((3 + 3 * d_cut) * d_cut * lam)) ∧
    0 < -(H0 + 3 * H1 * d + H2 * ((3 + 3 * d_cut) * d_cut * lam)) ∧
    ((1 - 3 * d + (3 + 3 * d_cut) * d_cut * lam) + u3_cap * lam) ^ 2 -
      (C0 + 3 * C1 * d + C2 * ((3 + 3 * d_cut) * d_cut * lam) - a ^ 3 * (u3_cap * lam)) ^ 2 +
      imPi_cap ^ 2 + ((1 - 3 * d + (3 + 3 * d_cut) * d_cut * lam) * (D0 + 3 * D1 * d + D2 * ((3 + 3 * d_cut) * d_cut * lam)) +
        (H0 + 3 * H1 * d + H2 * ((3 + 3 * d_cut) * d_cut * lam)) * (C0 + 3 * C1 * d + C2 * ((3 + 3 * d_cut) * d_cut * lam))) +
      (u3_cap * lam) * ((D0 + 3 * D1 * d + D2 * ((3 + 3 * d_cut) * d_cut * lam)) +
        3 * a ^ 2 * (1 - 3 * d + (3 + 3 * d_cut) * d_cut * lam) +
        3 * a * (C0 + 3 * C1 * d + C2 * ((3 + 3 * d_cut) * d_cut * lam)) +
        a ^ 3 * (-(H0 + 3 * H1 * d + H2 * ((3 + 3 * d_cut) * d_cut * lam))) + 6 * (u3_cap * lam)) +
      (imPi_cap * imE2_cap + imCe_cap * imJ_cap) < 0 at hHi
  set p0 := 1 - 3 * d + rv
  set j0 := C0 + 3 * C1 * d + C2 * rv
  set jm := j0 - a ^ 3 * (u3_cap * lam)
  set e2 := D0 + 3 * D1 * d + D2 * rv
  set ce := H0 + 3 * H1 * d + H2 * rv
  have hp0_pos : 0 < p0 := by simp only [p0]; linarith only [hLo.1, hrv_lo']
  have hjm_pos : 0 < jm := by
    have hmul : C2 * (-3 * sCapR) ≤ C2 * rv := mul_le_mul_of_nonneg_left hrv_lo' hC2_pos.le
    simp only [jm, j0]; linarith only [hLo.2.1, hmul]
  have hj0_pos : 0 < j0 := by
    have hnn : 0 ≤ a ^ 3 * (u3_cap * lam) := by positivity
    simp only [jm] at hjm_pos; linarith only [hjm_pos, hnn]
  have he2_pos : 0 < e2 := by
    have hmul : D2 * (-3 * sCapR) ≤ D2 * rv := mul_le_mul_of_nonneg_left hrv_lo' hD2_pos.le
    simp only [e2]; linarith only [hLo.2.2.1, hmul]
  have hnegCe_pos : 0 < -ce := by
    have hmul : H2 * rv ≤ H2 * ((3 + 3 * d_cut) * d_cut * lam) := mul_le_mul_of_nonneg_left hrv_hi' hH2_pos.le
    simp only [ce]; linarith only [hHi.2.2.2.1, hmul]
  have hupper : (‖Pi_‖ ^ 2 - ‖Jt‖ ^ 2) + (conj Pi_ * E2P + CE1_bar * Jt).re ≤
      (p0 + u3_cap * lam) ^ 2 - jm ^ 2 + imPi_cap ^ 2 + (p0 * e2 + ce * j0) +
        (u3_cap * lam) * (e2 + 3 * a ^ 2 * p0 + 3 * a * j0 + a ^ 3 * (-ce) + 6 * (u3_cap * lam)) +
        (imPi_cap * imE2_cap + imCe_cap * imJ_cap) := by
    have hu3_abs : |U₃.re| ≤ u3_cap * lam := hU3_re_le.trans_eq hU3_lam
    have hu3_b := abs_le.mp hu3_abs
    have hPi__sq : ‖Pi_‖ ^ 2 ≤ (p0 + u3_cap * lam) ^ 2 + imPi_cap ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hPi__re]
      have h1 : |p0 - U₃.re| ≤ p0 + u3_cap * lam := by
        rw [abs_le]; exact ⟨by linarith only [hp0_pos, hu3_b.2], by linarith only [hu3_b.1]⟩
      have h3 : (p0 - U₃.re) ^ 2 ≤ (p0 + u3_cap * lam) ^ 2 := by
        rw [← sq_abs (p0 - U₃.re)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 : Pi_.im ^ 2 ≤ imPi_cap ^ 2 := by
        rw [← sq_abs Pi_.im]; exact pow_le_pow_left₀ (abs_nonneg _) hPi__im_le 2
      linarith only [h3, h4]
    have hJt_sq : jm ^ 2 ≤ ‖Jt‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hJt_re]
      have hmul : a ^ 3 * (-(u3_cap * lam)) ≤ a ^ 3 * U₃.re :=
        mul_le_mul_of_nonneg_left hu3_b.1 (by positivity)
      have h1 : jm ≤ j0 + a ^ 3 * U₃.re := by simp only [jm]; linarith only [hmul]
      have h2 : jm ^ 2 ≤ (j0 + a ^ 3 * U₃.re) ^ 2 := pow_le_pow_left₀ hjm_pos.le h1 2
      linarith only [h2, sq_nonneg Jt.im]
    have hRe_exp : (conj Pi_ * E2P + CE1_bar * Jt).re =
        (p0 * e2 + ce * j0) +
        (-(e2 + 3 * a ^ 2 * p0 + 3 * a * j0 + a ^ 3 * (-ce)) * U₃.re) +
        (3 * a ^ 2 - 3 * a ^ 4) * U₃.re ^ 2 + Pi_.im * E2P.im + (-CE1_bar.im * Jt.im) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        hPi__re, hE2_re, hCE_re, hJt_re]; ring
    have hRe_bound : (conj Pi_ * E2P + CE1_bar * Jt).re ≤
        (p0 * e2 + ce * j0) +
        (u3_cap * lam) * (e2 + 3 * a ^ 2 * p0 + 3 * a * j0 + a ^ 3 * (-ce) + 6 * (u3_cap * lam)) +
        (imPi_cap * imE2_cap + imCe_cap * imJ_cap) := by
      rw [hRe_exp]
      have hlin_u3 : -(e2 + 3 * a ^ 2 * p0 + 3 * a * j0 + a ^ 3 * (-ce)) * U₃.re ≤
          (u3_cap * lam) * (e2 + 3 * a ^ 2 * p0 + 3 * a * j0 + a ^ 3 * (-ce)) := by
        have hcoeff : 0 ≤ e2 + 3 * a ^ 2 * p0 + 3 * a * j0 + a ^ 3 * (-ce) := by positivity
        have hmul := mul_le_mul_of_nonneg_right (show -U₃.re ≤ u3_cap * lam by linarith only [hu3_b.1]) hcoeff
        linarith only [hmul]
      have hquad_u3 : (3 * a ^ 2 - 3 * a ^ 4) * U₃.re ^ 2 ≤ 6 * (u3_cap * lam) ^ 2 := by
        have h1 : U₃.re ^ 2 ≤ (u3_cap * lam) ^ 2 := by
          rw [← sq_abs U₃.re]; exact pow_le_pow_left₀ (abs_nonneg _) hu3_abs 2
        have ha2_le1 : a ^ 2 ≤ 1 := by nlinarith only [ha0, ha1]
        have h2 : 3 * a ^ 2 - 3 * a ^ 4 ≤ 6 := by nlinarith only [sq_nonneg a, sq_nonneg (a ^ 2), ha2_le1]
        exact mul_le_mul h2 h1 (sq_nonneg _) (by norm_num)
      have him1 : Pi_.im * E2P.im ≤ imPi_cap * imE2_cap := by
        have h3 : |Pi_.im * E2P.im| ≤ imPi_cap * imE2_cap := by
          rw [abs_mul]; exact mul_le_mul hPi__im_le hE2_im_le (abs_nonneg _) (by linarith only [hPi__im_le, abs_nonneg Pi_.im])
        exact (le_abs_self _).trans h3
      have him2 : -CE1_bar.im * Jt.im ≤ imCe_cap * imJ_cap := by
        have h3 : |-(CE1_bar.im * Jt.im)| ≤ imCe_cap * imJ_cap := by
          rw [abs_neg, abs_mul]
          exact mul_le_mul hCE_im_le hJt_im_le (abs_nonneg _) (by linarith only [hCE_im_le, abs_nonneg CE1_bar.im])
        linarith only [(le_abs_self (-(CE1_bar.im * Jt.im))).trans h3]
      have hcomb : (u3_cap * lam) * (e2 + 3 * a ^ 2 * p0 + 3 * a * j0 + a ^ 3 * (-ce) + 6 * (u3_cap * lam)) =
          (u3_cap * lam) * (e2 + 3 * a ^ 2 * p0 + 3 * a * j0 + a ^ 3 * (-ce)) + 6 * (u3_cap * lam) ^ 2 := by ring
      linarith only [hlin_u3, hquad_u3, him1, him2, hcomb]
    linarith only [hPi__sq, hJt_sq, hRe_bound]
  have hrv_conv : 0 ≤ 1 - C2 ^ 2 + D2 + H2 * C2 := by
    have h := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hrvQuad halo hahi
    have hC2sq_den : 0 < q4_C2.sq.den := SPoly.den_pos_mul _ _ q4_C2_den_pos q4_C2_den_pos
    rw [SPoly.eval_add _ _ (SPoly.den_pos_sub _ _ (by decide) hC2sq_den)
      (SPoly.den_pos_add _ _ q4_D2_den_pos (SPoly.den_pos_mul _ _ q4_H2_den_pos q4_C2_den_pos)),
      SPoly.eval_sub _ _ (by decide) hC2sq_den,
      SPoly.eval_add _ _ q4_D2_den_pos (SPoly.den_pos_mul _ _ q4_H2_den_pos q4_C2_den_pos),
      SPoly.eval_sq, SPoly.eval_mul, show q4_one.eval a = 1 by simp [q4_one, SPoly.eval_ofInt]] at h
    linarith only [h]
  let Uf : ℝ → ℝ := fun r =>
    ((1 - 3 * d + r) + u3_cap * lam) ^ 2 - (C0 + 3 * C1 * d + C2 * r - a ^ 3 * (u3_cap * lam)) ^ 2 +
      imPi_cap ^ 2 + ((1 - 3 * d + r) * (D0 + 3 * D1 * d + D2 * r) +
        (H0 + 3 * H1 * d + H2 * r) * (C0 + 3 * C1 * d + C2 * r)) +
      (u3_cap * lam) * ((D0 + 3 * D1 * d + D2 * r) + 3 * a ^ 2 * (1 - 3 * d + r) +
        3 * a * (C0 + 3 * C1 * d + C2 * r) + a ^ 3 * (-(H0 + 3 * H1 * d + H2 * r)) + 6 * (u3_cap * lam)) +
      (imPi_cap * imE2_cap + imCe_cap * imJ_cap)
  have hUf_quad : ∃ B_q C_q : ℝ, ∀ r : ℝ, Uf r = (1 - C2 ^ 2 + D2 + H2 * C2) * r ^ 2 + B_q * r + C_q := by
    refine ⟨2 * (1 - 3 * d + u3_cap * lam) - 2 * C2 * (C0 + 3 * C1 * d - a ^ 3 * (u3_cap * lam)) +
        ((D0 + 3 * D1 * d) + D2 * (1 - 3 * d) + H2 * (C0 + 3 * C1 * d) + C2 * (H0 + 3 * H1 * d)) +
        (u3_cap * lam) * (D2 + 3 * a ^ 2 + 3 * a * C2 - a ^ 3 * H2),
      (1 - 3 * d + u3_cap * lam) ^ 2 - (C0 + 3 * C1 * d - a ^ 3 * (u3_cap * lam)) ^ 2 +
        imPi_cap ^ 2 + (1 - 3 * d) * (D0 + 3 * D1 * d) + (H0 + 3 * H1 * d) * (C0 + 3 * C1 * d) +
        (u3_cap * lam) * ((D0 + 3 * D1 * d) + 3 * a ^ 2 * (1 - 3 * d) + 3 * a * (C0 + 3 * C1 * d) -
          a ^ 3 * (H0 + 3 * H1 * d) + 6 * (u3_cap * lam)) +
        (imPi_cap * imE2_cap + imCe_cap * imJ_cap), fun r => ?_⟩
    simp only [Uf]; ring
  rcases hUf_quad with ⟨B_q, C_q, hUf_eq⟩
  have hmax := quad_le_max_endpoints hrv_conv hrv_lo' hrv_hi' (B := B_q) (C := C_q)
  rw [← hUf_eq rv, ← hUf_eq (-3 * sCapR), ← hUf_eq ((3 + 3 * d_cut) * d_cut * lam)] at hmax
  have hmax_neg : max (Uf (-3 * sCapR)) (Uf ((3 + 3 * d_cut) * d_cut * lam)) < 0 :=
    max_lt hLo.2.2.2.2 hHi.2.2.2.2
  have hUf_nn : 0 ≤ Uf rv := hre_gold.trans hupper
  linarith only [hmax, hmax_neg, hUf_nn]

private theorem quartic_golden_case1_eval {dP : SPoly} {m6n m2n : ℤ} {a : ℝ}
    (hdP_den : 0 < dP.den) :
    let d_cut := dP.eval a
    let m6 := (m6n : ℝ) / 1000
    let m2 := (m2n : ℝ) / 1000
    let C0 := q4_C0.eval a; let C1 := q4_C1.eval a; let C2 := q4_C2.eval a
    let D0 := q4_D0.eval a; let D1 := q4_D1.eval a; let D2 := q4_D2.eval a
    let H0 := q4_H0.eval a; let H1 := q4_H1.eval a; let H2 := q4_H2.eval a
    let u3_cap := 2 * m2 * d_cut
    let iv0 := 3 * m6 * d_cut
    let d3 := 3 * d_cut + 3 * d_cut ^ 2
    let erHi := D0 + 3 * D1 * d_cut
    let euHi := 3 * D1 + 9 * D2 * d_cut
    let negHrHi := -(H0 + 3 * H1 * d_cut)
    let huAbsR := -3 * H1 + 9 * H2 * d_cut
    let jrHi := C0 + 3 * C1 * d_cut
    let juHi := 3 * C1 + 9 * C2 * d_cut
    let dpr0 := d3 + u3_cap
    let dpi0 := iv0 + u3_cap
    let der0 := D2 * d3 + 3 * a ^ 2 * u3_cap
    let dei0 := D2 * iv0 + 3 * a ^ 2 * u3_cap
    let dhr0 := H2 * d3 + 3 * a * u3_cap
    let dhi0 := H2 * iv0 + 3 * a * u3_cap
    let djr0 := C2 * d3 + a ^ 3 * u3_cap
    let dji0 := C2 * iv0 + a ^ 3 * u3_cap
    let slopeU := (1 - 3 * d_cut) * euHi + (3 - 9 * d_cut) * erHi +
      (H0 + 3 * H1 * d_cut) * juHi + (-3 * H1 - 9 * H2 * d_cut) * jrHi
    let Q0 := (1 * dei0 + dpi0 * erHi + dpr0 * dei0 + dpi0 * der0) +
      (negHrHi * dji0 + dhi0 * jrHi + dhr0 * dji0 + dhi0 * djr0)
    let Q1 := (dpr0 * euHi + 3 * der0) + (dhr0 * juHi + huAbsR * djr0)
    let u3Coeff := (3 * euHi + 3 * (3 * D2)) + (3 * H2 * juHi + huAbsR * (3 * C2))
    let Q2 := (3 * dei0 + dpi0 * (3 * D2)) + ((3 * H2 * dji0 + dhi0 * (3 * C2)) + m2 * u3Coeff)
    let tr := q4_case1Triple dP m6n m2n
    tr.1.eval a = (1 - C0 ^ 2) + Q0 ∧
    tr.2.1.eval a = slopeU - Q1 ∧
    tr.2.2.eval a = 6 * C0 * C2 + Q2 ∧
    0 < tr.1.den ∧ 0 < tr.2.1.den ∧ 0 < tr.2.2.den := by
  dsimp only
  set d_cut := dP.eval a
  set m6 := (m6n : ℝ) / 1000
  set m2 := (m2n : ℝ) / 1000
  set C0 := q4_C0.eval a; set C1 := q4_C1.eval a; set C2 := q4_C2.eval a
  set D0 := q4_D0.eval a; set D1 := q4_D1.eval a; set D2 := q4_D2.eval a
  set H0 := q4_H0.eval a; set H1 := q4_H1.eval a; set H2 := q4_H2.eval a
  -- Mirror every let-binding of `q4_case1Triple`:
  set u3P := dP.scaleQ (2 * m2n) 1000
  set iv0P := dP.scaleQ (3 * m6n) 1000
  set d3P := (dP.scale 3).add (dP.sq.scale 3)
  set prL : SLin := (q4_one, dP.scale (-3))
  set puL : SLin := (SPoly.ofInt 3, dP.scale (-9))
  set dpr0P := d3P.add u3P
  set dpi0P := iv0P.add u3P
  set erL : SLin := (q4_D0, (q4_D1.mul dP).scale 3)
  set euL : SLin := (q4_D1.scale 3, (q4_D2.mul dP).scale 9)
  set erHiP := erL.1.add erL.2
  set euHiP := euL.1.add euL.2
  set der0P := (q4_D2.mul d3P).add ((q4_a2.mul u3P).scale 3)
  set dei0P := (q4_D2.mul iv0P).add ((q4_a2.mul u3P).scale 3)
  set hrL : SLin := (q4_H0, (q4_H1.mul dP).scale 3)
  set huL : SLin := (q4_H1.scale (-3), (q4_H2.mul dP).scale (-9))
  set negHrHiP := (hrL.1.add hrL.2).scale (-1)
  set huAbsP := (q4_H1.scale (-3)).add ((q4_H2.mul dP).scale 9)
  set dhr0P := (q4_H2.mul d3P).add ((q4_aP.mul u3P).scale 3)
  set dhi0P := (q4_H2.mul iv0P).add ((q4_aP.mul u3P).scale 3)
  set jrL : SLin := (q4_C0, (q4_C1.mul dP).scale 3)
  set juL : SLin := (q4_C1.scale 3, (q4_C2.mul dP).scale 9)
  set jrHiP := jrL.1.add jrL.2
  set juHiP := juL.1.add juL.2
  set djr0P := (q4_C2.mul d3P).add (q4_a3.mul u3P)
  set dji0P := (q4_C2.mul iv0P).add (q4_a3.mul u3P)
  set slopeQ := sQuadAdd (sQuadAdd (sLinMul prL euL) (sLinMul puL erL))
    (sQuadAdd (sLinMul hrL juL) (sLinMul huL jrL))
  set slopeUP := slopeQ.1.add (slopeQ.2.1.add slopeQ.2.2)
  set Q0P := ((q4_one.mul dei0P).add ((dpi0P.mul erHiP).add ((dpr0P.mul dei0P).add (dpi0P.mul der0P)))).add
    ((negHrHiP.mul dji0P).add ((dhi0P.mul jrHiP).add ((dhr0P.mul dji0P).add (dhi0P.mul djr0P))))
  set Q1P := ((dpr0P.mul euHiP).add ((SPoly.ofInt 3).mul der0P)).add ((dhr0P.mul juHiP).add (huAbsP.mul djr0P))
  set u3cP := (((SPoly.ofInt 3).mul euHiP).add ((SPoly.ofInt 3).mul (q4_D2.scale 3))).add
    (((q4_H2.scale 3).mul juHiP).add (huAbsP.mul (q4_C2.scale 3)))
  set Q2P := (((SPoly.ofInt 3).mul dei0P).add (dpi0P.mul (q4_D2.scale 3))).add
    ((((q4_H2.scale 3).mul dji0P).add (dhi0P.mul (q4_C2.scale 3))).add (u3cP.scaleQ m2n 1000))
  set R0c1P := q4_one.sub q4_C0.sq
  set R2c1P := (q4_C0.mul q4_C2).scale 6
  have htr_def : q4_case1Triple dP m6n m2n = (R0c1P.add Q0P, slopeUP.sub Q1P, R2c1P.add Q2P) := rfl
  -- Positive denominators:
  have hu3P_den : 0 < u3P.den := SPoly.den_pos_scaleQ _ 1000 (by decide) _ hdP_den
  have hiv0_den : 0 < iv0P.den := SPoly.den_pos_scaleQ _ 1000 (by decide) _ hdP_den
  have hd3_den : 0 < d3P.den :=
    SPoly.den_pos_add _ _ (SPoly.den_pos_scale _ _ hdP_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ hdP_den hdP_den))
  have hdpr0_den : 0 < dpr0P.den := SPoly.den_pos_add _ _ hd3_den hu3P_den
  have hdpi0_den : 0 < dpi0P.den := SPoly.den_pos_add _ _ hiv0_den hu3P_den
  have hpr_dp : SLinDenPos prL := ⟨(by show 0 < q4_one.den; decide), SPoly.den_pos_scale _ _ hdP_den⟩
  have hpu_dp : SLinDenPos puL := ⟨(by show 0 < (SPoly.ofInt 3).den; decide), SPoly.den_pos_scale _ _ hdP_den⟩
  have her_dp : SLinDenPos erL := ⟨q4_D0_den_pos, SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D1_den_pos hdP_den)⟩
  have heu_dp : SLinDenPos euL := ⟨SPoly.den_pos_scale _ _ q4_D1_den_pos, SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos hdP_den)⟩
  have hhr_dp : SLinDenPos hrL := ⟨q4_H0_den_pos, SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H1_den_pos hdP_den)⟩
  have hhu_dp : SLinDenPos huL := ⟨SPoly.den_pos_scale _ _ q4_H1_den_pos, SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hdP_den)⟩
  have hjr_dp : SLinDenPos jrL := ⟨q4_C0_den_pos, SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C1_den_pos hdP_den)⟩
  have hju_dp : SLinDenPos juL := ⟨SPoly.den_pos_scale _ _ q4_C1_den_pos, SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos hdP_den)⟩
  have herHi_den : 0 < erHiP.den := SPoly.den_pos_add _ _ her_dp.1 her_dp.2
  have heuHi_den : 0 < euHiP.den := SPoly.den_pos_add _ _ heu_dp.1 heu_dp.2
  have hder0_den : 0 < der0P.den := SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos hd3_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den))
  have hdei0_den : 0 < dei0P.den := SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos hiv0_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den))
  have hnegHrHi_den : 0 < negHrHiP.den := SPoly.den_pos_scale _ _ (SPoly.den_pos_add _ _ hhr_dp.1 hhr_dp.2)
  have hhuAbs_den : 0 < huAbsP.den := SPoly.den_pos_add _ _ (SPoly.den_pos_scale _ _ q4_H1_den_pos) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hdP_den))
  have hdhr0_den : 0 < dhr0P.den := SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hd3_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den))
  have hdhi0_den : 0 < dhi0P.den := SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hiv0_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den))
  have hjrHi_den : 0 < jrHiP.den := SPoly.den_pos_add _ _ hjr_dp.1 hjr_dp.2
  have hjuHi_den : 0 < juHiP.den := SPoly.den_pos_add _ _ hju_dp.1 hju_dp.2
  have hdjr0_den : 0 < djr0P.den := SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos hd3_den) (SPoly.den_pos_mul _ _ (by decide) hu3P_den)
  have hdji0_den : 0 < dji0P.den := SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos hiv0_den) (SPoly.den_pos_mul _ _ (by decide) hu3P_den)
  have hsqL_dp : SQuadDenPos (sQuadAdd (sLinMul prL euL) (sLinMul puL erL)) :=
    sQuadAdd_denPos (sLinMul_denPos hpr_dp heu_dp) (sLinMul_denPos hpu_dp her_dp)
  have hsqR_dp : SQuadDenPos (sQuadAdd (sLinMul hrL juL) (sLinMul huL jrL)) :=
    sQuadAdd_denPos (sLinMul_denPos hhr_dp hju_dp) (sLinMul_denPos hhu_dp hjr_dp)
  have hsq_dp : SQuadDenPos slopeQ := sQuadAdd_denPos hsqL_dp hsqR_dp
  have hslU_den : 0 < slopeUP.den := SPoly.den_pos_add _ _ hsq_dp.1 (SPoly.den_pos_add _ _ hsq_dp.2.1 hsq_dp.2.2)
  have hQ0_den : 0 < Q0P.den :=
    SPoly.den_pos_add _ _
      (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (by decide) hdei0_den)
        (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpi0_den herHi_den)
          (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpr0_den hdei0_den) (SPoly.den_pos_mul _ _ hdpi0_den hder0_den))))
      (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hnegHrHi_den hdji0_den)
        (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhi0_den hjrHi_den)
          (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhr0_den hdji0_den) (SPoly.den_pos_mul _ _ hdhi0_den hdjr0_den))))
  have hQ1_den : 0 < Q1P.den :=
    SPoly.den_pos_add _ _
      (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpr0_den heuHi_den) (SPoly.den_pos_mul _ _ (by decide) hder0_den))
      (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhr0_den hjuHi_den) (SPoly.den_pos_mul _ _ hhuAbs_den hdjr0_den))
  have hu3c_den : 0 < u3cP.den :=
    SPoly.den_pos_add _ _
      (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (by decide) heuHi_den) (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ q4_D2_den_pos)))
      (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H2_den_pos) hjuHi_den) (SPoly.den_pos_mul _ _ hhuAbs_den (SPoly.den_pos_scale _ _ q4_C2_den_pos)))
  have hQ2_den : 0 < Q2P.den :=
    SPoly.den_pos_add _ _
      (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (by decide) hdei0_den) (SPoly.den_pos_mul _ _ hdpi0_den (SPoly.den_pos_scale _ _ q4_D2_den_pos)))
      (SPoly.den_pos_add _ _ (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H2_den_pos) hdji0_den)
        (SPoly.den_pos_mul _ _ hdhi0_den (SPoly.den_pos_scale _ _ q4_C2_den_pos))) (SPoly.den_pos_scaleQ _ 1000 (by decide) _ hu3c_den))
  have hR0_den : 0 < R0c1P.den := SPoly.den_pos_sub _ _ (by decide) (SPoly.den_pos_mul _ _ q4_C0_den_pos q4_C0_den_pos)
  have hR2_den : 0 < R2c1P.den := SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C0_den_pos q4_C2_den_pos)
  -- Evaluations:
  have hEv_a1 : q4_aP.eval a = a := SPoly.eval_varX a
  have hEv_a2 : q4_a2.eval a = a ^ 2 := by simp [q4_a2, q4_aP, SPoly.eval_pow, SPoly.eval_varX]
  have hEv_a3 : q4_a3.eval a = a ^ 3 := by simp [q4_a3, q4_aP, SPoly.eval_pow, SPoly.eval_varX]
  have hEv_one : q4_one.eval a = 1 := by simp [q4_one, SPoly.eval_ofInt]
  have hEv_u3 : u3P.eval a = 2 * m2 * d_cut := by simp only [u3P, m2, SPoly.eval_scaleQ]; push_cast; ring
  have hEv_iv0 : iv0P.eval a = 3 * m6 * d_cut := by simp only [iv0P, m6, SPoly.eval_scaleQ]; push_cast; ring
  have hEv_d3 : d3P.eval a = 3 * d_cut + 3 * d_cut ^ 2 := by
    simp only [d3P]
    have hdPsq_den : 0 < dP.sq.den := SPoly.den_pos_mul _ _ hdP_den hdP_den
    rw [SPoly.eval_add _ _ (SPoly.den_pos_scale _ _ hdP_den) (SPoly.den_pos_scale _ _ hdPsq_den),
      SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_sq]; push_cast; ring
  have hEv_dpr0 : dpr0P.eval a = (3 * d_cut + 3 * d_cut ^ 2) + 2 * m2 * d_cut := by
    simp only [dpr0P]; rw [SPoly.eval_add _ _ hd3_den hu3P_den, hEv_d3, hEv_u3]
  have hEv_dpi0 : dpi0P.eval a = 3 * m6 * d_cut + 2 * m2 * d_cut := by
    simp only [dpi0P]; rw [SPoly.eval_add _ _ hiv0_den hu3P_den, hEv_iv0, hEv_u3]
  have hEv_erHi : erHiP.eval a = D0 + 3 * D1 * d_cut := by
    simp only [erHiP, erL]; rw [SPoly.eval_add _ _ her_dp.1 her_dp.2, SPoly.eval_scale, SPoly.eval_mul]; push_cast; ring
  have hEv_euHi : euHiP.eval a = 3 * D1 + 9 * D2 * d_cut := by
    simp only [euHiP, euL]; rw [SPoly.eval_add _ _ heu_dp.1 heu_dp.2, SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_mul]; push_cast; ring
  have hEv_der0 : der0P.eval a = D2 * (3 * d_cut + 3 * d_cut ^ 2) + 3 * a ^ 2 * (2 * m2 * d_cut) := by
    simp only [der0P]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos hd3_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den)),
      SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul, hEv_d3, hEv_a2, hEv_u3]; push_cast; ring
  have hEv_dei0 : dei0P.eval a = D2 * (3 * m6 * d_cut) + 3 * a ^ 2 * (2 * m2 * d_cut) := by
    simp only [dei0P]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos hiv0_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den)),
      SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul, hEv_iv0, hEv_a2, hEv_u3]; push_cast; ring
  have hEv_negHrHi : negHrHiP.eval a = -(H0 + 3 * H1 * d_cut) := by
    simp only [negHrHiP, hrL]; rw [SPoly.eval_scale, SPoly.eval_add _ _ hhr_dp.1 hhr_dp.2, SPoly.eval_scale, SPoly.eval_mul]; push_cast; ring
  have hEv_huAbs : huAbsP.eval a = -3 * H1 + 9 * H2 * d_cut := by
    simp only [huAbsP]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_scale _ _ q4_H1_den_pos) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hdP_den)),
      SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_mul]; push_cast; ring
  have hEv_dhr0 : dhr0P.eval a = H2 * (3 * d_cut + 3 * d_cut ^ 2) + 3 * a * (2 * m2 * d_cut) := by
    simp only [dhr0P]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hd3_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den)),
      SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul, hEv_d3, hEv_a1, hEv_u3]; push_cast; ring
  have hEv_dhi0 : dhi0P.eval a = H2 * (3 * m6 * d_cut) + 3 * a * (2 * m2 * d_cut) := by
    simp only [dhi0P]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hiv0_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ (by decide) hu3P_den)),
      SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_mul, hEv_iv0, hEv_a1, hEv_u3]; push_cast; ring
  have hEv_jrHi : jrHiP.eval a = C0 + 3 * C1 * d_cut := by
    simp only [jrHiP, jrL]; rw [SPoly.eval_add _ _ hjr_dp.1 hjr_dp.2, SPoly.eval_scale, SPoly.eval_mul]; push_cast; ring
  have hEv_juHi : juHiP.eval a = 3 * C1 + 9 * C2 * d_cut := by
    simp only [juHiP, juL]; rw [SPoly.eval_add _ _ hju_dp.1 hju_dp.2, SPoly.eval_scale, SPoly.eval_scale, SPoly.eval_mul]; push_cast; ring
  have hEv_djr0 : djr0P.eval a = C2 * (3 * d_cut + 3 * d_cut ^ 2) + a ^ 3 * (2 * m2 * d_cut) := by
    simp only [djr0P]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos hd3_den) (SPoly.den_pos_mul _ _ (by decide) hu3P_den),
      SPoly.eval_mul, SPoly.eval_mul, hEv_d3, hEv_a3, hEv_u3]
  have hEv_dji0 : dji0P.eval a = C2 * (3 * m6 * d_cut) + a ^ 3 * (2 * m2 * d_cut) := by
    simp only [dji0P]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos hiv0_den) (SPoly.den_pos_mul _ _ (by decide) hu3P_den),
      SPoly.eval_mul, SPoly.eval_mul, hEv_iv0, hEv_a3, hEv_u3]
  have hEv_slopeU : slopeUP.eval a =
      (1 - 3 * d_cut) * (3 * D1 + 9 * D2 * d_cut) + (3 - 9 * d_cut) * (D0 + 3 * D1 * d_cut) +
      (H0 + 3 * H1 * d_cut) * (3 * C1 + 9 * C2 * d_cut) + (-3 * H1 - 9 * H2 * d_cut) * (C0 + 3 * C1 * d_cut) := by
    have hsq_eq : sQuadEval slopeQ a 1 =
        (1 - 3 * d_cut) * (3 * D1 + 9 * D2 * d_cut) + (3 - 9 * d_cut) * (D0 + 3 * D1 * d_cut) +
        (H0 + 3 * H1 * d_cut) * (3 * C1 + 9 * C2 * d_cut) + (-3 * H1 - 9 * H2 * d_cut) * (C0 + 3 * C1 * d_cut) := by
      simp only [slopeQ]
      rw [sQuadAdd_eval_of_denPos hsqL_dp hsqR_dp,
        sQuadAdd_eval_of_denPos (sLinMul_denPos hpr_dp heu_dp) (sLinMul_denPos hpu_dp her_dp),
        sQuadAdd_eval_of_denPos (sLinMul_denPos hhr_dp hju_dp) (sLinMul_denPos hhu_dp hjr_dp),
        sLinMul_eval_of_denPos hpr_dp heu_dp, sLinMul_eval_of_denPos hpu_dp her_dp,
        sLinMul_eval_of_denPos hhr_dp hju_dp, sLinMul_eval_of_denPos hhu_dp hjr_dp]
      simp only [sLinEval, prL, puL, erL, euL, hrL, huL, jrL, juL,
        SPoly.eval_scale, SPoly.eval_mul, SPoly.eval_ofInt, hEv_one]; push_cast; ring
    simp only [slopeUP]
    rw [SPoly.eval_add _ _ hsq_dp.1 (SPoly.den_pos_add _ _ hsq_dp.2.1 hsq_dp.2.2),
      SPoly.eval_add _ _ hsq_dp.2.1 hsq_dp.2.2]
    simpa [sQuadEval, add_assoc] using hsq_eq
  rw [htr_def]
  refine ⟨?_, ?_, ?_, SPoly.den_pos_add _ _ hR0_den hQ0_den, SPoly.den_pos_sub _ _ hslU_den hQ1_den,
    SPoly.den_pos_add _ _ hR2_den hQ2_den⟩
  · rw [SPoly.eval_add _ _ hR0_den hQ0_den]
    simp only [R0c1P, Q0P]
    have hC0sq_den : 0 < q4_C0.sq.den := SPoly.den_pos_mul _ _ q4_C0_den_pos q4_C0_den_pos
    rw [SPoly.eval_sub _ _ (by decide) hC0sq_den,
      SPoly.eval_sq, hEv_one,
      SPoly.eval_add _ _ (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (by decide) hdei0_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpi0_den herHi_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpr0_den hdei0_den) (SPoly.den_pos_mul _ _ hdpi0_den hder0_den)))) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hnegHrHi_den hdji0_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhi0_den hjrHi_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhr0_den hdji0_den) (SPoly.den_pos_mul _ _ hdhi0_den hdjr0_den)))),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ (by decide) hdei0_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpi0_den herHi_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpr0_den hdei0_den) (SPoly.den_pos_mul _ _ hdpi0_den hder0_den))),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ hdpi0_den herHi_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpr0_den hdei0_den) (SPoly.den_pos_mul _ _ hdpi0_den hder0_den)),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ hdpr0_den hdei0_den) (SPoly.den_pos_mul _ _ hdpi0_den hder0_den),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ hnegHrHi_den hdji0_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhi0_den hjrHi_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhr0_den hdji0_den) (SPoly.den_pos_mul _ _ hdhi0_den hdjr0_den))),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ hdhi0_den hjrHi_den) (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhr0_den hdji0_den) (SPoly.den_pos_mul _ _ hdhi0_den hdjr0_den)),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ hdhr0_den hdji0_den) (SPoly.den_pos_mul _ _ hdhi0_den hdjr0_den)]
    simp only [SPoly.eval_mul, hEv_one, hEv_dei0, hEv_dpi0, hEv_erHi, hEv_dpr0, hEv_der0,
      hEv_negHrHi, hEv_dji0, hEv_dhi0, hEv_jrHi, hEv_dhr0, hEv_djr0]
    ring
  · rw [SPoly.eval_sub _ _ hslU_den hQ1_den, hEv_slopeU]
    simp only [Q1P]
    rw [SPoly.eval_add _ _ (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdpr0_den heuHi_den) (SPoly.den_pos_mul _ _ (by decide) hder0_den))
        (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ hdhr0_den hjuHi_den) (SPoly.den_pos_mul _ _ hhuAbs_den hdjr0_den)),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ hdpr0_den heuHi_den) (SPoly.den_pos_mul _ _ (by decide) hder0_den),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ hdhr0_den hjuHi_den) (SPoly.den_pos_mul _ _ hhuAbs_den hdjr0_den)]
    simp only [SPoly.eval_mul, SPoly.eval_ofInt, hEv_dpr0, hEv_euHi, hEv_der0, hEv_dhr0,
      hEv_juHi, hEv_huAbs, hEv_djr0]
    push_cast; ring
  · rw [SPoly.eval_add _ _ hR2_den hQ2_den]
    simp only [R2c1P, Q2P, u3cP]
    rw [SPoly.eval_scale, SPoly.eval_mul,
      SPoly.eval_add _ _ (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (by decide) hdei0_den) (SPoly.den_pos_mul _ _ hdpi0_den (SPoly.den_pos_scale _ _ q4_D2_den_pos)))
        (SPoly.den_pos_add _ _ (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H2_den_pos) hdji0_den) (SPoly.den_pos_mul _ _ hdhi0_den (SPoly.den_pos_scale _ _ q4_C2_den_pos))) (SPoly.den_pos_scaleQ _ 1000 (by decide) _ hu3c_den)),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ (by decide) hdei0_den) (SPoly.den_pos_mul _ _ hdpi0_den (SPoly.den_pos_scale _ _ q4_D2_den_pos)),
      SPoly.eval_add _ _ (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H2_den_pos) hdji0_den) (SPoly.den_pos_mul _ _ hdhi0_den (SPoly.den_pos_scale _ _ q4_C2_den_pos))) (SPoly.den_pos_scaleQ _ 1000 (by decide) _ hu3c_den),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H2_den_pos) hdji0_den) (SPoly.den_pos_mul _ _ hdhi0_den (SPoly.den_pos_scale _ _ q4_C2_den_pos)),
      SPoly.eval_scaleQ,
      SPoly.eval_add _ _ (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (by decide) heuHi_den) (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ q4_D2_den_pos)))
        (SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H2_den_pos) hjuHi_den) (SPoly.den_pos_mul _ _ hhuAbs_den (SPoly.den_pos_scale _ _ q4_C2_den_pos))),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ (by decide) heuHi_den) (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ q4_D2_den_pos)),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H2_den_pos) hjuHi_den) (SPoly.den_pos_mul _ _ hhuAbs_den (SPoly.den_pos_scale _ _ q4_C2_den_pos))]
    simp only [SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_ofInt, hEv_dei0, hEv_dpi0,
      hEv_dji0, hEv_dhi0, hEv_euHi, hEv_juHi, hEv_huAbs, m2]
    push_cast; ring

private theorem quartic_golden_case1_slope {a0 a1 : ℤ} {dP : SPoly} {a d lam : ℝ}
    (hord : a0 < a1) (halo : (a0 : ℝ) / 1000 ≤ a) (hahi : a ≤ (a1 : ℝ) / 1000)
    (hdP_den : 0 < dP.den) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hd_eq_lam : d = lam * dP.eval a)
    (hsq1 : ((sQuadAdd (sQuadAdd (sLinMul (q4_one, dP.scale (-3)) (q4_D1.scale 3, (q4_D2.mul dP).scale 9))
        (sLinMul (SPoly.ofInt 3, dP.scale (-9)) (q4_D0, (q4_D1.mul dP).scale 3)))
        (sQuadAdd (sLinMul (q4_H0, (q4_H1.mul dP).scale 3) (q4_C1.scale 3, (q4_C2.mul dP).scale 9))
          (sLinMul (q4_H1.scale (-3), (q4_H2.mul dP).scale (-9)) (q4_C0, (q4_C1.mul dP).scale 3)))).2.1.scale (-1)).nonnegOn a0 a1 1000 = true)
    (hsq2 : ((sQuadAdd (sQuadAdd (sLinMul (q4_one, dP.scale (-3)) (q4_D1.scale 3, (q4_D2.mul dP).scale 9))
        (sLinMul (SPoly.ofInt 3, dP.scale (-9)) (q4_D0, (q4_D1.mul dP).scale 3)))
        (sQuadAdd (sLinMul (q4_H0, (q4_H1.mul dP).scale 3) (q4_C1.scale 3, (q4_C2.mul dP).scale 9))
          (sLinMul (q4_H1.scale (-3), (q4_H2.mul dP).scale (-9)) (q4_C0, (q4_C1.mul dP).scale 3)))).2.2.scale (-1)).nonnegOn a0 a1 1000 = true) :
    let d_cut := dP.eval a
    let C0 := q4_C0.eval a; let C1 := q4_C1.eval a; let C2 := q4_C2.eval a
    let D0 := q4_D0.eval a; let D1 := q4_D1.eval a; let D2 := q4_D2.eval a
    let H0 := q4_H0.eval a; let H1 := q4_H1.eval a; let H2 := q4_H2.eval a
    (1 - 3 * d_cut) * (3 * D1 + 9 * D2 * d_cut) + (3 - 9 * d_cut) * (D0 + 3 * D1 * d_cut) +
      (H0 + 3 * H1 * d_cut) * (3 * C1 + 9 * C2 * d_cut) + (-3 * H1 - 9 * H2 * d_cut) * (C0 + 3 * C1 * d_cut) ≤
    (1 - 3 * d) * (3 * D1 + 9 * D2 * d) + (3 - 9 * d) * (D0 + 3 * D1 * d) +
      (H0 + 3 * H1 * d) * (3 * C1 + 9 * C2 * d) + (-3 * H1 - 9 * H2 * d) * (C0 + 3 * C1 * d) := by
  dsimp only
  set d_cut := dP.eval a
  set C0 := q4_C0.eval a; set C1 := q4_C1.eval a; set C2 := q4_C2.eval a
  set D0 := q4_D0.eval a; set D1 := q4_D1.eval a; set D2 := q4_D2.eval a
  set H0 := q4_H0.eval a; set H1 := q4_H1.eval a; set H2 := q4_H2.eval a
  set s0 := 1 * (3 * D1) + 3 * D0 + H0 * (3 * C1) + (-3 * H1) * C0
  set s1 := (1 * (9 * D2 * d_cut) + (-3 * d_cut) * (3 * D1)) +
    (3 * (3 * D1 * d_cut) + (-9 * d_cut) * D0) +
    (H0 * (9 * C2 * d_cut) + (3 * H1 * d_cut) * (3 * C1)) +
    ((-3 * H1) * (3 * C1 * d_cut) + (-9 * H2 * d_cut) * C0)
  set s2 := (-3 * d_cut) * (9 * D2 * d_cut) + (-9 * d_cut) * (3 * D1 * d_cut) +
    (3 * H1 * d_cut) * (9 * C2 * d_cut) + (-9 * H2 * d_cut) * (3 * C1 * d_cut)
  have hpr_eq : (1 - 3 * d) * (3 * D1 + 9 * D2 * d) + (3 - 9 * d) * (D0 + 3 * D1 * d) +
      (H0 + 3 * H1 * d) * (3 * C1 + 9 * C2 * d) + (-3 * H1 - 9 * H2 * d) * (C0 + 3 * C1 * d) =
      s0 + s1 * lam + s2 * lam ^ 2 := by
    simp only [s0, s1, s2, hd_eq_lam]; ring
  have hsu_eq : (1 - 3 * d_cut) * (3 * D1 + 9 * D2 * d_cut) + (3 - 9 * d_cut) * (D0 + 3 * D1 * d_cut) +
      (H0 + 3 * H1 * d_cut) * (3 * C1 + 9 * C2 * d_cut) + (-3 * H1 - 9 * H2 * d_cut) * (C0 + 3 * C1 * d_cut) =
      s0 + s1 + s2 := by
    simp only [s0, s1, s2]; ring
  have hs1_le : s1 ≤ 0 := by
    have h := SPoly.eval_nonneg_of_nonnegOn _ a0 a1 1000 (by decide) hord hsq1 halo hahi
    have hpe1 : 0 < ((q4_one.mul ((q4_D2.mul dP).scale 9)).add ((dP.scale (-3)).mul (q4_D1.scale 3))).den :=
      SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos hdP_den)))
        (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ hdP_den) (SPoly.den_pos_scale _ _ q4_D1_den_pos))
    have hpe2 : 0 < (((SPoly.ofInt 3).mul ((q4_D1.mul dP).scale 3)).add ((dP.scale (-9)).mul q4_D0)).den :=
      SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D1_den_pos hdP_den)))
        (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ hdP_den) q4_D0_den_pos)
    have hhj1 : 0 < ((q4_H0.mul ((q4_C2.mul dP).scale 9)).add (((q4_H1.mul dP).scale 3).mul (q4_C1.scale 3))).den :=
      SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ q4_H0_den_pos (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos hdP_den)))
        (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H1_den_pos hdP_den)) (SPoly.den_pos_scale _ _ q4_C1_den_pos))
    have hhj2 : 0 < (((q4_H1.scale (-3)).mul ((q4_C1.mul dP).scale 3)).add (((q4_H2.mul dP).scale (-9)).mul q4_C0)).den :=
      SPoly.den_pos_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H1_den_pos) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C1_den_pos hdP_den)))
        (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hdP_den)) q4_C0_den_pos)
    simp only [sQuadAdd, sLinMul] at h
    rw [SPoly.eval_scale, SPoly.eval_add _ _ (SPoly.den_pos_add _ _ hpe1 hpe2) (SPoly.den_pos_add _ _ hhj1 hhj2),
      SPoly.eval_add _ _ hpe1 hpe2, SPoly.eval_add _ _ hhj1 hhj2,
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos hdP_den))) (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ hdP_den) (SPoly.den_pos_scale _ _ q4_D1_den_pos)),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ (by decide) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D1_den_pos hdP_den))) (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ hdP_den) q4_D0_den_pos),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ q4_H0_den_pos (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos hdP_den))) (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H1_den_pos hdP_den)) (SPoly.den_pos_scale _ _ q4_C1_den_pos)),
      SPoly.eval_add _ _ (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ q4_H1_den_pos) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C1_den_pos hdP_den))) (SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hdP_den)) q4_C0_den_pos)] at h
    simp only [SPoly.eval_mul, SPoly.eval_scale, SPoly.eval_ofInt,
      show q4_one.eval a = 1 by simp [q4_one, SPoly.eval_ofInt]] at h
    push_cast at h
    have hid : (-1 : ℝ) * (((1 * (9 * (D2 * d_cut)) + -3 * d_cut * (3 * D1)) +
        (3 * (3 * (D1 * d_cut)) + -9 * d_cut * D0)) +
        ((H0 * (9 * (C2 * d_cut)) + 3 * (H1 * d_cut) * (3 * C1)) +
        (-3 * H1 * (3 * (C1 * d_cut)) + -9 * (H2 * d_cut) * C0))) = -s1 := by
      simp only [s1]; ring
    linarith only [h, hid]
  have hs2_le : s2 ≤ 0 := by
    have h := SPoly.eval_nonneg_of_nonnegOn _ a0 a1 1000 (by decide) hord hsq2 halo hahi
    have ha1' : 0 < ((dP.scale (-3)).mul ((q4_D2.mul dP).scale 9)).den :=
      SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ hdP_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D2_den_pos hdP_den))
    have ha2' : 0 < ((dP.scale (-9)).mul ((q4_D1.mul dP).scale 3)).den :=
      SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ hdP_den) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_D1_den_pos hdP_den))
    have hb1' : 0 < (((q4_H1.mul dP).scale 3).mul ((q4_C2.mul dP).scale 9)).den :=
      SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H1_den_pos hdP_den)) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C2_den_pos hdP_den))
    have hb2' : 0 < (((q4_H2.mul dP).scale (-9)).mul ((q4_C1.mul dP).scale 3)).den :=
      SPoly.den_pos_mul _ _ (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H2_den_pos hdP_den)) (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_C1_den_pos hdP_den))
    simp only [sQuadAdd, sLinMul] at h
    rw [SPoly.eval_scale, SPoly.eval_add _ _ (SPoly.den_pos_add _ _ ha1' ha2') (SPoly.den_pos_add _ _ hb1' hb2'),
      SPoly.eval_add _ _ ha1' ha2', SPoly.eval_add _ _ hb1' hb2'] at h
    simp only [SPoly.eval_mul, SPoly.eval_scale] at h
    push_cast at h
    have hid : (-1 : ℝ) * ((-3 * d_cut * (9 * (D2 * d_cut)) + -9 * d_cut * (3 * (D1 * d_cut))) +
        (3 * (H1 * d_cut) * (9 * (C2 * d_cut)) + -9 * (H2 * d_cut) * (3 * (C1 * d_cut)))) = -s2 := by
      simp only [s2]; ring
    linarith only [h, hid]
  rw [hpr_eq, hsu_eq]
  have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith only [hlam0, hlam1]
  have h1 : 0 ≤ (-s1) * (1 - lam) := mul_nonneg (by linarith only [hs1_le]) (by linarith only [hlam1])
  have h2 : 0 ≤ (-s2) * (1 - lam ^ 2) := mul_nonneg (by linarith only [hs2_le]) (by linarith only [hlam_sq])
  linarith only [h1, h2]

private theorem quartic_golden_case1_finish {a0 a1 m2n : ℤ} {tr : SPoly × SPoly × SPoly}
    {a u P0R P1R P2R : ℝ}
    (hord : a0 < a1) (ha1 : a < 1) (halo : (a0 : ℝ) / 1000 ≤ a) (hahi : a ≤ (a1 : ℝ) / 1000)
    (hP0_ev : tr.1.eval a = P0R) (hP1_ev : tr.2.1.eval a = P1R) (hP2_ev : tr.2.2.eval a = P2R)
    (hP0_den : 0 < tr.1.den) (hP1_den : 0 < tr.2.1.den) (hP2_den : 0 < tr.2.2.den)
    (hcase : (3 / 10 : ℝ) * (1 - a) < u) (hyt_le_m2 : u ≤ (m2n : ℝ) / 1000)
    (hquad_nn : 0 ≤ P2R * u ^ 2 + (-P1R) * u + P0R)
    (hP2 : tr.2.2.posOn a0 a1 1000 = true)
    (hnegM0 : (let negM0 := (tr.2.1.mul (q4_oneMA.scaleQ 3 10)).sub (tr.1.add (tr.2.2.mul (q4_oneMA.scaleQ 3 10).sq))
      if a1 == 1000 then negM0.div1mXPosOn 1 a0 a1 1000 else negM0.posOn a0 a1 1000) = true)
    (hnegM1 : ((tr.2.1.mul (SPoly.ofRat m2n 1000)).sub (tr.1.add (tr.2.2.mul (SPoly.ofRat m2n 1000).sq))).posOn a0 a1 1000 = true) :
    False := by
  set ytCapR := (3 / 10 : ℝ) * (1 - a)
  set m2 := (m2n : ℝ) / 1000
  have hP2_pos : 0 < P2R := by
    rw [← hP2_ev]; exact SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hP2 halo hahi
  have hEnd0_neg : P2R * ytCapR ^ 2 + (-P1R) * ytCapR + P0R < 0 := by
    have hpos : 0 < ((tr.2.1.mul (q4_oneMA.scaleQ 3 10)).sub (tr.1.add (tr.2.2.mul (q4_oneMA.scaleQ 3 10).sq))).eval a := by
      dsimp only at hnegM0
      by_cases ha1eq : a1 == 1000
      · simp only [ha1eq, ↓reduceIte] at hnegM0
        exact SPoly.eval_pos_of_div1mXPosOn _ 1 a0 a1 1000 (by decide) hord hnegM0 halo hahi ha1
      · simp only [ha1eq, Bool.false_eq_true, ↓reduceIte] at hnegM0
        exact SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hnegM0 halo hahi
    rw [SPoly.eval_sub _ _ (SPoly.den_pos_mul _ _ hP1_den (by decide))
      (SPoly.den_pos_add _ _ hP0_den (SPoly.den_pos_mul _ _ hP2_den (by decide))),
      SPoly.eval_add _ _ hP0_den (SPoly.den_pos_mul _ _ hP2_den (by decide)),
      SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_sq, SPoly.eval_scaleQ, q4_oneMA_eval,
      hP0_ev, hP1_ev, hP2_ev] at hpos
    push_cast at hpos
    have hid : P1R * ((3 : ℝ) / 10 * (1 - a)) - (P0R + P2R * ((3 : ℝ) / 10 * (1 - a)) ^ 2) =
        -(P2R * ytCapR ^ 2 + (-P1R) * ytCapR + P0R) := by simp only [ytCapR]; ring
    linarith only [hpos, hid]
  have hEnd1_neg : P2R * m2 ^ 2 + (-P1R) * m2 + P0R < 0 := by
    have hpos : 0 < ((tr.2.1.mul (SPoly.ofRat m2n 1000)).sub (tr.1.add (tr.2.2.mul (SPoly.ofRat m2n 1000).sq))).eval a :=
      SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hnegM1 halo hahi
    have hm2P_den : 0 < (SPoly.ofRat m2n 1000).den := by show 0 < (1000 : ℤ); decide
    have hm2Sq_den : 0 < (SPoly.ofRat m2n 1000).sq.den := SPoly.den_pos_mul _ _ hm2P_den hm2P_den
    rw [SPoly.eval_sub _ _ (SPoly.den_pos_mul _ _ hP1_den hm2P_den)
      (SPoly.den_pos_add _ _ hP0_den (SPoly.den_pos_mul _ _ hP2_den hm2Sq_den)),
      SPoly.eval_add _ _ hP0_den (SPoly.den_pos_mul _ _ hP2_den hm2Sq_den),
      SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_sq, SPoly.eval_ofRat,
      hP0_ev, hP1_ev, hP2_ev] at hpos
    push_cast at hpos
    have hid : P1R * ((m2n : ℝ) / 1000) - (P0R + P2R * ((m2n : ℝ) / 1000) ^ 2) =
        -(P2R * m2 ^ 2 + (-P1R) * m2 + P0R) := by simp only [m2]; ring
    linarith only [hpos, hid]
  have hmax := quad_le_max_endpoints hP2_pos.le hcase.le hyt_le_m2 (B := -P1R) (C := P0R)
  have hmax_neg : max (P2R * ytCapR ^ 2 + (-P1R) * ytCapR + P0R)
      (P2R * m2 ^ 2 + (-P1R) * m2 + P0R) < 0 := max_lt hEnd0_neg hEnd1_neg
  linarith only [hmax, hmax_neg, hquad_nn]

private theorem quartic_golden_case1 {a0 a1 m6n m2n : ℤ} {dP : SPoly}
    {a d yt lam ab : ℝ} {U₁ V₂ U₃ Pi_ Jt E2P CE1_bar : ℂ}
    (hord : a0 < a1) (ha0 : 0 < a) (ha1 : a < 1)
    (halo : (a0 : ℝ) / 1000 ≤ a) (hahi : a ≤ (a1 : ℝ) / 1000)
    (hdP_den : 0 < dP.den) (hd_nn : 0 ≤ d) (hd_le_cut : d ≤ dP.eval a) (hd_cut_pos : 0 < dP.eval a)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hd_eq_lam : d = lam * dP.eval a)
    (hm6_posR : 0 < (m6n : ℝ) / 1000) (hm2_posR : 0 < (m2n : ℝ) / 1000)
    (hC0_pos : 0 < q4_C0.eval a) (hC1_pos : 0 < q4_C1.eval a) (hC2_pos : 0 < q4_C2.eval a)
    (hD0_pos : 0 < q4_D0.eval a) (hD1_pos : 0 < q4_D1.eval a) (hD2_pos : 0 < q4_D2.eval a)
    (hH0_neg : q4_H0.eval a < 0) (hH1_neg : q4_H1.eval a < 0) (hH2_pos : 0 < q4_H2.eval a)
    (hgold : ‖conj Pi_ * E2P + CE1_bar * Jt‖ ≤ ‖Pi_‖ ^ 2 - ‖Jt‖ ^ 2)
    (hPi__le1 : ‖Pi_‖ ≤ 1)
    (hU1_re : U₁.re = 3 * d) (hU1_im : U₁.im = -3 * yt)
    (hPi__eq : Pi_ = 1 - U₁ + V₂ - U₃)
    (hJt_U : Jt = (q4_C0.eval a : ℂ) + (q4_C1.eval a : ℂ) * U₁ + (q4_C2.eval a : ℂ) * V₂ + (a : ℂ) ^ 3 * U₃)
    (hE2P_U : E2P = (q4_D0.eval a : ℂ) + (q4_D1.eval a : ℂ) * U₁ + (q4_D2.eval a : ℂ) * V₂ - 3 * (a : ℂ) ^ 2 * U₃)
    (hCE1_U : CE1_bar = (q4_H0.eval a : ℂ) + (q4_H1.eval a : ℂ) * conj U₁ + (q4_H2.eval a : ℂ) * conj V₂ - 3 * (a : ℂ) * conj U₃)
    (hrv_lo : -3 * yt ^ 2 ≤ V₂.re) (hrv_hi : V₂.re ≤ 3 * d + 3 * d ^ 2)
    (hiv_eq : V₂.im = -9 * d * yt - ab) (hab_le : |ab| ≤ 3 * ((m6n : ℝ) / 1000) * d)
    (hU3_re_le : |U₃.re| ≤ 2 * ((m2n : ℝ) / 1000) * d)
    (hU3_im_le : |U₃.im| ≤ 2 * ((m2n : ℝ) / 1000) * d)
    (hyt_le_m2 : |yt| ≤ (m2n : ℝ) / 1000)
    (hcase : (3 / 10 : ℝ) * (1 - a) < |yt|)
    (hc1SlopeD : ((q4_C1.scale 3).sub (q4_a3.scaleQ (2 * m2n) 1000)).posOn a0 a1 1000 = true)
    (hjBasePos : (q4_C0.sub (q4_C2.scaleQ (3 * m2n * m2n) 1000000)).posOn a0 a1 1000 = true)
    (hprLo : (q4_one.sub (dP.scale 3)).posOn a0 a1 1000 = true)
    (hpuLo : ((SPoly.ofInt 3).sub (dP.scale 9)).posOn a0 a1 1000 = true)
    (hhrLo : ((q4_H0.add ((q4_H1.mul dP).scale 3)).scale (-1)).posOn a0 a1 1000 = true)
    (hsq1 : ((sQuadAdd (sQuadAdd (sLinMul (q4_one, dP.scale (-3)) (q4_D1.scale 3, (q4_D2.mul dP).scale 9))
        (sLinMul (SPoly.ofInt 3, dP.scale (-9)) (q4_D0, (q4_D1.mul dP).scale 3)))
        (sQuadAdd (sLinMul (q4_H0, (q4_H1.mul dP).scale 3) (q4_C1.scale 3, (q4_C2.mul dP).scale 9))
          (sLinMul (q4_H1.scale (-3), (q4_H2.mul dP).scale (-9)) (q4_C0, (q4_C1.mul dP).scale 3)))).2.1.scale (-1)).nonnegOn a0 a1 1000 = true)
    (hsq2 : ((sQuadAdd (sQuadAdd (sLinMul (q4_one, dP.scale (-3)) (q4_D1.scale 3, (q4_D2.mul dP).scale 9))
        (sLinMul (SPoly.ofInt 3, dP.scale (-9)) (q4_D0, (q4_D1.mul dP).scale 3)))
        (sQuadAdd (sLinMul (q4_H0, (q4_H1.mul dP).scale 3) (q4_C1.scale 3, (q4_C2.mul dP).scale 9))
          (sLinMul (q4_H1.scale (-3), (q4_H2.mul dP).scale (-9)) (q4_C0, (q4_C1.mul dP).scale 3)))).2.2.scale (-1)).nonnegOn a0 a1 1000 = true)
    (hP2 : (q4_case1Triple dP m6n m2n).2.2.posOn a0 a1 1000 = true)
    (hnegM0 : (let tr := q4_case1Triple dP m6n m2n
      let negM0 := (tr.2.1.mul (q4_oneMA.scaleQ 3 10)).sub (tr.1.add (tr.2.2.mul (q4_oneMA.scaleQ 3 10).sq))
      if a1 == 1000 then negM0.div1mXPosOn 1 a0 a1 1000 else negM0.posOn a0 a1 1000) = true)
    (hnegM1 : (let tr := q4_case1Triple dP m6n m2n
      ((tr.2.1.mul (SPoly.ofRat m2n 1000)).sub (tr.1.add (tr.2.2.mul (SPoly.ofRat m2n 1000).sq))).posOn a0 a1 1000) = true) :
    False := by
  set d_cut := dP.eval a
  set m6 := (m6n : ℝ) / 1000
  set m2 := (m2n : ℝ) / 1000
  set C0 := q4_C0.eval a; set C1 := q4_C1.eval a; set C2 := q4_C2.eval a
  set D0 := q4_D0.eval a; set D1 := q4_D1.eval a; set D2 := q4_D2.eval a
  set H0 := q4_H0.eval a; set H1 := q4_H1.eval a; set H2 := q4_H2.eval a
  set u := |yt|
  set ytCapR := (3 / 10 : ℝ) * (1 - a)
  have hu_nn : 0 ≤ u := abs_nonneg yt
  have him_gold : |(conj Pi_ * E2P + CE1_bar * Jt).im| ≤ 1 - (Jt.re) ^ 2 := by
    have h1 : |(conj Pi_ * E2P + CE1_bar * Jt).im| ≤ ‖conj Pi_ * E2P + CE1_bar * Jt‖ :=
      Complex.abs_im_le_norm _
    have h2 : ‖Pi_‖ ^ 2 ≤ 1 := by nlinarith only [hPi__le1, norm_nonneg Pi_]
    have h3 : (Jt.re) ^ 2 ≤ ‖Jt‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith only [sq_nonneg Jt.im]
    linarith only [h1, hgold, h2, h3]
  have hc1_slope_pos : 0 < 3 * C1 - 2 * m2 * a ^ 3 := by
    have h := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hc1SlopeD halo hahi
    rw [SPoly.eval_sub _ _ (SPoly.den_pos_scale 3 q4_C1 q4_C1_den_pos)
        (SPoly.den_pos_scaleQ _ 1000 (by decide) _ (by decide)),
      SPoly.eval_scale, SPoly.eval_scaleQ,
      show q4_a3.eval a = a ^ 3 by simp [q4_a3, q4_aP, SPoly.eval_pow, SPoly.eval_varX]] at h
    have hid : ((2 * m2n : ℤ) : ℝ) / (1000 : ℤ) * a ^ 3 = 2 * m2 * a ^ 3 := by
      simp only [m2]; push_cast; ring
    push_cast at h hid; linarith only [h, hid]
  have hjbase_pos : 0 < C0 - 3 * C2 * m2 ^ 2 := by
    have h := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hjBasePos halo hahi
    rw [SPoly.eval_sub _ _ q4_C0_den_pos (SPoly.den_pos_scaleQ _ 1000000 (by decide) _ q4_C2_den_pos),
      SPoly.eval_scaleQ] at h
    have hid : ((3 * m2n * m2n : ℤ) : ℝ) / (1000000 : ℝ) * C2 = 3 * C2 * m2 ^ 2 := by
      simp only [m2]; push_cast; ring
    push_cast at h hid; linarith only [h, hid]
  have hJt_re_ge : C0 - 3 * C2 * u ^ 2 ≤ Jt.re := by
    have hJre : Jt.re = C0 + 3 * C1 * d + C2 * V₂.re + a ^ 3 * U₃.re := by
      have ha3 : (a : ℂ) ^ 3 = ((a ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hJt_U, ha3]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hU1_re, zero_mul, sub_zero, C0, C1, C2]; ring
    have hu3 : -(2 * m2 * d) ≤ U₃.re := (abs_le.mp hU3_re_le).1
    have hrv : -3 * u ^ 2 ≤ V₂.re := by
      have hsq : yt ^ 2 = u ^ 2 := by simp [u, sq_abs]
      linarith only [hrv_lo, hsq]
    have h1 : 0 ≤ (3 * C1 - 2 * m2 * a ^ 3) * d := mul_nonneg hc1_slope_pos.le hd_nn
    have h2 : C2 * (-3 * u ^ 2) ≤ C2 * V₂.re := mul_le_mul_of_nonneg_left hrv hC2_pos.le
    have h3 : a ^ 3 * (-(2 * m2 * d)) ≤ a ^ 3 * U₃.re := mul_le_mul_of_nonneg_left hu3 (by positivity)
    linarith only [hJre, h1, h2, h3]
  have hrhs_c1 : 1 - (Jt.re) ^ 2 ≤ (1 - C0 ^ 2) + 6 * C0 * C2 * u ^ 2 := by
    have hu2_le : u ^ 2 ≤ m2 ^ 2 := pow_le_pow_left₀ hu_nn hyt_le_m2 2
    have hmul : 3 * C2 * u ^ 2 ≤ 3 * C2 * m2 ^ 2 := mul_le_mul_of_nonneg_left hu2_le (by positivity)
    have hpos_lb : 0 < C0 - 3 * C2 * u ^ 2 := by linarith only [hjbase_pos, hmul]
    have hsq : (C0 - 3 * C2 * u ^ 2) ^ 2 ≤ (Jt.re) ^ 2 := pow_le_pow_left₀ hpos_lb.le hJt_re_ge 2
    have hexp : (C0 - 3 * C2 * u ^ 2) ^ 2 = C0 ^ 2 - 6 * C0 * C2 * u ^ 2 + (3 * C2 * u ^ 2) ^ 2 := by ring
    linarith only [hsq, hexp, sq_nonneg (3 * C2 * u ^ 2)]
  set s : ℝ := if 0 ≤ yt then 1 else -1
  have hs_abs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
  have hyt_su : yt = s * u := by
    simp only [s, u]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  set pr := 1 - 3 * d
  set pu := 3 - 9 * d
  set δpr := V₂.re - U₃.re
  set δpi := -ab - U₃.im
  set er := D0 + 3 * D1 * d
  set eu := 3 * D1 + 9 * D2 * d
  set δer := D2 * V₂.re - 3 * a ^ 2 * U₃.re
  set δei := -D2 * ab - 3 * a ^ 2 * U₃.im
  set hr := H0 + 3 * H1 * d
  set hu := -3 * H1 - 9 * H2 * d
  set δhr := H2 * V₂.re - 3 * a * U₃.re
  set δhi := H2 * ab + 3 * a * U₃.im
  set jr := C0 + 3 * C1 * d
  set ju := 3 * C1 + 9 * C2 * d
  set δjr := C2 * V₂.re + a ^ 3 * U₃.re
  set δji := -C2 * ab + a ^ 3 * U₃.im
  have hIm_id : (conj Pi_ * E2P + CE1_bar * Jt).im =
      -s * (pr * eu + pu * er + hr * ju + hu * jr) * u +
      ((pr * δei - s * eu * u * δpr + δpr * δei - s * pu * u * δer - δpi * er - δpi * δer) +
       (hr * δji - s * ju * u * δhr + δhr * δji - s * hu * u * δjr + δhi * jr + δhi * δjr)) := by
    have hPi_r : Pi_.re = pr + δpr := by
      rw [hPi__eq]; simp only [Complex.sub_re, Complex.add_re, Complex.one_re, hU1_re, pr, δpr]; ring
    have hPi_i : Pi_.im = s * pu * u + δpi := by
      rw [hPi__eq]; simp only [Complex.sub_im, Complex.add_im, Complex.one_im, hU1_im, hiv_eq,
        hyt_su, pu, δpi]; ring
    have hE2r : E2P.re = er + δer := by
      have h3a2 : (3 : ℂ) * (a : ℂ) ^ 2 = ((3 * a ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hE2P_U, h3a2]; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hU1_re, zero_mul, sub_zero, er, δer, D0, D1, D2]; ring
    have hE2i : E2P.im = -s * eu * u + δei := by
      have h3a2 : (3 : ℂ) * (a : ℂ) ^ 2 = ((3 * a ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hE2P_U, h3a2]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hU1_im, hiv_eq, hyt_su, zero_mul, add_zero, eu, δei, D1, D2]; ring
    have hCEr : CE1_bar.re = hr + δhr := by
      have h3a : (3 : ℂ) * (a : ℂ) = ((3 * a : ℝ) : ℂ) := by push_cast; rfl
      rw [hCE1_U, h3a]; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hU1_re, zero_mul, sub_zero, hr, δhr, H0, H1, H2]; ring
    have hCEi : CE1_bar.im = -s * hu * u + δhi := by
      have h3a : (3 : ℂ) * (a : ℂ) = ((3 * a : ℝ) : ℂ) := by push_cast; rfl
      rw [hCE1_U, h3a]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hU1_im, hiv_eq, hyt_su, zero_mul, add_zero, hu, δhi, H1, H2]; ring
    have hJtr : Jt.re = jr + δjr := by
      have ha3 : (a : ℂ) ^ 3 = ((a ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hJt_U, ha3]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hU1_re, zero_mul, sub_zero, jr, δjr, C0, C1, C2]; ring
    have hJti : Jt.im = -s * ju * u + δji := by
      have ha3 : (a : ℂ) ^ 3 = ((a ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hJt_U, ha3]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hU1_im, hiv_eq, hyt_su, zero_mul, add_zero, ju, δji, C1, C2]; ring
    simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hPi_r, hPi_i, hE2r, hE2i, hCEr, hCEi, hJtr, hJti]
    ring
  set u3_cap := 2 * m2 * d_cut
  set iv0 := 3 * m6 * d_cut
  set d3 := 3 * d_cut + 3 * d_cut ^ 2
  have hpr_pos : 0 < 1 - 3 * d_cut := by
    have h := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hprLo halo hahi
    rw [SPoly.eval_sub _ _ (by decide) (SPoly.den_pos_scale 3 dP hdP_den),
      show q4_one.eval a = 1 by simp [q4_one, SPoly.eval_ofInt], SPoly.eval_scale] at h
    push_cast at h; exact h
  have hpu_pos : 0 < 3 - 9 * d_cut := by
    have h := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hpuLo halo hahi
    rw [SPoly.eval_sub _ _ (by decide) (SPoly.den_pos_scale 9 dP hdP_den),
      SPoly.eval_ofInt, SPoly.eval_scale] at h
    push_cast at h; exact h
  have hhr_neg : H0 + 3 * H1 * d_cut < 0 := by
    have h := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord hhrLo halo hahi
    rw [SPoly.eval_scale, SPoly.eval_add _ _ q4_H0_den_pos
      (SPoly.den_pos_scale _ _ (SPoly.den_pos_mul _ _ q4_H1_den_pos hdP_den)),
      SPoly.eval_scale, SPoly.eval_mul] at h
    push_cast at h; linarith only [h]
  have hrv_abs : |V₂.re| ≤ d3 + 3 * u ^ 2 := by
    have hd2_le : d ^ 2 ≤ d_cut ^ 2 := pow_le_pow_left₀ hd_nn hd_le_cut 2
    have h1 : 3 * d + 3 * d ^ 2 ≤ d3 := by simp only [d3]; linarith only [hd_le_cut, hd2_le]
    have h2 : yt ^ 2 = u ^ 2 := by simp [u, sq_abs]
    have hd3_nn : 0 ≤ d3 := by simp only [d3]; positivity
    rw [abs_le]; exact ⟨by linarith only [hrv_lo, h2, hd3_nn], by linarith only [hrv_hi, h1, sq_nonneg u]⟩
  have hpr_abs : |pr| ≤ 1 := by
    rw [abs_of_pos (by simp only [pr]; linarith only [hpr_pos, hd_le_cut])]; simp only [pr]; linarith only [hd_nn]
  have hpu_abs : |pu| ≤ 3 := by
    rw [abs_of_pos (by simp only [pu]; linarith only [hpu_pos, hd_le_cut])]; simp only [pu]; linarith only [hd_nn]
  have her_abs : |er| ≤ D0 + 3 * D1 * d_cut := by
    have hmul := mul_le_mul_of_nonneg_left hd_le_cut (by positivity : 0 ≤ 3 * D1)
    have hnn : 0 ≤ 3 * D1 * d := by positivity
    rw [abs_of_pos (by simp only [er]; linarith only [hD0_pos, hnn])]; simp only [er]; linarith only [hmul]
  have heu_abs : |eu| ≤ 3 * D1 + 9 * D2 * d_cut := by
    have hmul := mul_le_mul_of_nonneg_left hd_le_cut (by positivity : 0 ≤ 9 * D2)
    have hnn : 0 ≤ 9 * D2 * d := by positivity
    rw [abs_of_pos (by simp only [eu]; linarith only [hD1_pos, hnn])]; simp only [eu]; linarith only [hmul]
  have hhr_abs : |hr| ≤ -(H0 + 3 * H1 * d_cut) := by
    have hmul : 3 * (-H1) * d ≤ 3 * (-H1) * d_cut := mul_le_mul_of_nonneg_left hd_le_cut (by linarith only [hH1_neg])
    have hnn : 0 ≤ 3 * (-H1) * d := mul_nonneg (by linarith only [hH1_neg]) hd_nn
    rw [abs_of_neg (by simp only [hr]; linarith only [hH0_neg, hnn])]; simp only [hr]; linarith only [hmul]
  have hhu_abs : |hu| ≤ -3 * H1 + 9 * H2 * d_cut := by
    have hmul : 9 * H2 * d ≤ 9 * H2 * d_cut := mul_le_mul_of_nonneg_left hd_le_cut (by positivity)
    have hnn : 0 ≤ 9 * H2 * d := by positivity
    simp only [hu]; rw [abs_le]
    exact ⟨by linarith only [hH1_neg, hmul], by linarith only [hnn, hmul]⟩
  have hjr_abs : |jr| ≤ C0 + 3 * C1 * d_cut := by
    have hmul := mul_le_mul_of_nonneg_left hd_le_cut (by positivity : 0 ≤ 3 * C1)
    have hnn : 0 ≤ 3 * C1 * d := by positivity
    rw [abs_of_pos (by simp only [jr]; linarith only [hC0_pos, hnn])]; simp only [jr]; linarith only [hmul]
  have hju_abs : |ju| ≤ 3 * C1 + 9 * C2 * d_cut := by
    have hmul := mul_le_mul_of_nonneg_left hd_le_cut (by positivity : 0 ≤ 9 * C2)
    have hnn : 0 ≤ 9 * C2 * d := by positivity
    rw [abs_of_pos (by simp only [ju]; linarith only [hC1_pos, hnn])]; simp only [ju]; linarith only [hmul]
  have hU3_re_c : |U₃.re| ≤ u3_cap :=
    hU3_re_le.trans (mul_le_mul_of_nonneg_left hd_le_cut (by positivity))
  have hU3_im_c : |U₃.im| ≤ u3_cap :=
    hU3_im_le.trans (mul_le_mul_of_nonneg_left hd_le_cut (by positivity))
  have hab_c : |ab| ≤ iv0 :=
    hab_le.trans (mul_le_mul_of_nonneg_left hd_le_cut (by positivity))
  have hδpr_le : |δpr| ≤ (d3 + u3_cap) + 3 * u ^ 2 := by
    calc |V₂.re - U₃.re| ≤ |V₂.re| + |U₃.re| := abs_sub _ _
      _ ≤ (d3 + u3_cap) + 3 * u ^ 2 := by linarith only [hrv_abs, hU3_re_c]
  have hδpi_le : |δpi| ≤ iv0 + u3_cap := by
    calc |-ab - U₃.im| ≤ |-ab| + |U₃.im| := abs_sub _ _
      _ = |ab| + |U₃.im| := by rw [abs_neg]
      _ ≤ iv0 + u3_cap := by linarith only [hab_c, hU3_im_c]
  have hδer_le : |δer| ≤ (D2 * d3 + 3 * a ^ 2 * u3_cap) + 3 * D2 * u ^ 2 := by
    calc |D2 * V₂.re - 3 * a ^ 2 * U₃.re| ≤ |D2 * V₂.re| + |3 * a ^ 2 * U₃.re| := abs_sub _ _
      _ = D2 * |V₂.re| + 3 * a ^ 2 * |U₃.re| := by
          rw [abs_mul, abs_of_nonneg hD2_pos.le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a ^ 2)]
      _ ≤ (D2 * d3 + 3 * a ^ 2 * u3_cap) + 3 * D2 * u ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hrv_abs hD2_pos.le
          have h2 := mul_le_mul_of_nonneg_left hU3_re_c (by positivity : 0 ≤ 3 * a ^ 2)
          linarith only [h1, h2]
  have hδei_le : |δei| ≤ D2 * iv0 + 3 * a ^ 2 * u3_cap := by
    calc |-D2 * ab - 3 * a ^ 2 * U₃.im| ≤ |-D2 * ab| + |3 * a ^ 2 * U₃.im| := abs_sub _ _
      _ = D2 * |ab| + 3 * a ^ 2 * |U₃.im| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hD2_pos.le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a ^ 2)]
      _ ≤ D2 * iv0 + 3 * a ^ 2 * u3_cap := by
          have h1 := mul_le_mul_of_nonneg_left hab_c hD2_pos.le
          have h2 := mul_le_mul_of_nonneg_left hU3_im_c (by positivity : 0 ≤ 3 * a ^ 2)
          linarith only [h1, h2]
  have hδhr_le : |δhr| ≤ (H2 * d3 + 3 * a * u3_cap) + 3 * H2 * u ^ 2 := by
    calc |H2 * V₂.re - 3 * a * U₃.re| ≤ |H2 * V₂.re| + |3 * a * U₃.re| := abs_sub _ _
      _ = H2 * |V₂.re| + 3 * a * |U₃.re| := by
          rw [abs_mul, abs_of_nonneg hH2_pos.le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a)]
      _ ≤ (H2 * d3 + 3 * a * u3_cap) + 3 * H2 * u ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hrv_abs hH2_pos.le
          have h2 := mul_le_mul_of_nonneg_left hU3_re_c (by positivity : 0 ≤ 3 * a)
          linarith only [h1, h2]
  have hδhi_le : |δhi| ≤ H2 * iv0 + 3 * a * u3_cap := by
    calc |H2 * ab + 3 * a * U₃.im| ≤ |H2 * ab| + |3 * a * U₃.im| := abs_add_le _ _
      _ = H2 * |ab| + 3 * a * |U₃.im| := by
          rw [abs_mul, abs_of_nonneg hH2_pos.le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a)]
      _ ≤ H2 * iv0 + 3 * a * u3_cap := by
          have h1 := mul_le_mul_of_nonneg_left hab_c hH2_pos.le
          have h2 := mul_le_mul_of_nonneg_left hU3_im_c (by positivity : 0 ≤ 3 * a)
          linarith only [h1, h2]
  have hδjr_le : |δjr| ≤ (C2 * d3 + a ^ 3 * u3_cap) + 3 * C2 * u ^ 2 := by
    calc |C2 * V₂.re + a ^ 3 * U₃.re| ≤ |C2 * V₂.re| + |a ^ 3 * U₃.re| := abs_add_le _ _
      _ = C2 * |V₂.re| + a ^ 3 * |U₃.re| := by
          rw [abs_mul, abs_of_nonneg hC2_pos.le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 3)]
      _ ≤ (C2 * d3 + a ^ 3 * u3_cap) + 3 * C2 * u ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hrv_abs hC2_pos.le
          have h2 := mul_le_mul_of_nonneg_left hU3_re_c (by positivity : 0 ≤ a ^ 3)
          linarith only [h1, h2]
  have hδji_le : |δji| ≤ C2 * iv0 + a ^ 3 * u3_cap := by
    calc |-C2 * ab + a ^ 3 * U₃.im| ≤ |-C2 * ab| + |a ^ 3 * U₃.im| := abs_add_le _ _
      _ = C2 * |ab| + a ^ 3 * |U₃.im| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hC2_pos.le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 3)]
      _ ≤ C2 * iv0 + a ^ 3 * u3_cap := by
          have h1 := mul_le_mul_of_nonneg_left hab_c hC2_pos.le
          have h2 := mul_le_mul_of_nonneg_left hU3_im_c (by positivity : 0 ≤ a ^ 3)
          linarith only [h1, h2]
  set erHi := D0 + 3 * D1 * d_cut
  set euHi := 3 * D1 + 9 * D2 * d_cut
  set negHrHi := -(H0 + 3 * H1 * d_cut)
  set huAbsR := -3 * H1 + 9 * H2 * d_cut
  set jrHi := C0 + 3 * C1 * d_cut
  set juHi := 3 * C1 + 9 * C2 * d_cut
  set dpr0 := d3 + u3_cap
  set dpi0 := iv0 + u3_cap
  set der0 := D2 * d3 + 3 * a ^ 2 * u3_cap
  set dei0 := D2 * iv0 + 3 * a ^ 2 * u3_cap
  set dhr0 := H2 * d3 + 3 * a * u3_cap
  set dhi0 := H2 * iv0 + 3 * a * u3_cap
  set djr0 := C2 * d3 + a ^ 3 * u3_cap
  set dji0 := C2 * iv0 + a ^ 3 * u3_cap
  set slopeU := (1 - 3 * d_cut) * euHi + (3 - 9 * d_cut) * erHi +
    (H0 + 3 * H1 * d_cut) * juHi + (-3 * H1 - 9 * H2 * d_cut) * jrHi
  have hslope_ge : slopeU ≤ pr * eu + pu * er + hr * ju + hu * jr :=
    quartic_golden_case1_slope hord halo hahi hdP_den hlam0 hlam1 hd_eq_lam hsq1 hsq2
  set Q0 := (1 * dei0 + dpi0 * erHi + dpr0 * dei0 + dpi0 * der0) +
    (negHrHi * dji0 + dhi0 * jrHi + dhr0 * dji0 + dhi0 * djr0)
  set Q1 := (dpr0 * euHi + 3 * der0) + (dhr0 * juHi + huAbsR * djr0)
  set u3Coeff := (3 * euHi + 3 * (3 * D2)) + (3 * H2 * juHi + huAbsR * (3 * C2))
  set Q2 := (3 * dei0 + dpi0 * (3 * D2)) + ((3 * H2 * dji0 + dhi0 * (3 * C2)) + m2 * u3Coeff)
  have herr_bound :
      |(pr * δei - s * eu * u * δpr + δpr * δei - s * pu * u * δer - δpi * er - δpi * δer) +
       (hr * δji - s * ju * u * δhr + δhr * δji - s * hu * u * δjr + δhi * jr + δhi * δjr)| ≤
      Q0 + Q1 * u + Q2 * u ^ 2 := by
    have hu3_le : u ^ 3 ≤ m2 * u ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hyt_le_m2 (sq_nonneg u)
      linarith only [h, show u ^ 3 = u * u ^ 2 by ring]
    have hhu_nn : 0 ≤ huAbsR := by simp only [huAbsR]; linarith only [hH1_neg, mul_nonneg hH2_pos.le hd_cut_pos.le]
    have hu3c_nn : 0 ≤ u3Coeff := by
      simp only [u3Coeff, euHi, juHi]; positivity
    have hnegHr_nn : 0 ≤ negHrHi := by simp only [negHrHi]; linarith only [hhr_neg]
    have t1 : |pr * δei| ≤ 1 * dei0 := by
      rw [abs_mul]; exact mul_le_mul hpr_abs hδei_le (abs_nonneg _) (by positivity)
    have t2 : |-(s * eu * u * δpr)| ≤ euHi * u * (dpr0 + 3 * u ^ 2) := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, hs_abs, one_mul, abs_of_nonneg hu_nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_right heu_abs hu_nn) hδpr_le (abs_nonneg _) (by positivity)
    have t3 : |δpr * δei| ≤ (dpr0 + 3 * u ^ 2) * dei0 := by
      rw [abs_mul]; exact mul_le_mul hδpr_le hδei_le (abs_nonneg _) (by positivity)
    have t4 : |-(s * pu * u * δer)| ≤ 3 * u * (der0 + 3 * D2 * u ^ 2) := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, hs_abs, one_mul, abs_of_nonneg hu_nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hpu_abs hu_nn) hδer_le (abs_nonneg _) (by positivity)
    have t5 : |-(δpi * er)| ≤ dpi0 * erHi := by
      rw [abs_neg, abs_mul]; exact mul_le_mul hδpi_le her_abs (abs_nonneg _) (by positivity)
    have t6 : |-(δpi * δer)| ≤ dpi0 * (der0 + 3 * D2 * u ^ 2) := by
      rw [abs_neg, abs_mul]; exact mul_le_mul hδpi_le hδer_le (abs_nonneg _) (by positivity)
    have t7 : |hr * δji| ≤ negHrHi * dji0 := by
      rw [abs_mul]; exact mul_le_mul hhr_abs hδji_le (abs_nonneg _) hnegHr_nn
    have t8 : |-(s * ju * u * δhr)| ≤ juHi * u * (dhr0 + 3 * H2 * u ^ 2) := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, hs_abs, one_mul, abs_of_nonneg hu_nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hju_abs hu_nn) hδhr_le (abs_nonneg _) (by positivity)
    have t9 : |δhr * δji| ≤ (dhr0 + 3 * H2 * u ^ 2) * dji0 := by
      rw [abs_mul]; exact mul_le_mul hδhr_le hδji_le (abs_nonneg _) (by positivity)
    have t10 : |-(s * hu * u * δjr)| ≤ huAbsR * u * (djr0 + 3 * C2 * u ^ 2) := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, hs_abs, one_mul, abs_of_nonneg hu_nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hhu_abs hu_nn) hδjr_le (abs_nonneg _) (by positivity)
    have t11 : |δhi * jr| ≤ dhi0 * jrHi := by
      rw [abs_mul]; exact mul_le_mul hδhi_le hjr_abs (abs_nonneg _) (by positivity)
    have t12 : |δhi * δjr| ≤ dhi0 * (djr0 + 3 * C2 * u ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hδhi_le hδjr_le (abs_nonneg _) (by positivity)
    have htri : |(pr * δei - s * eu * u * δpr + δpr * δei - s * pu * u * δer - δpi * er - δpi * δer) +
        (hr * δji - s * ju * u * δhr + δhr * δji - s * hu * u * δjr + δhi * jr + δhi * δjr)| ≤
        |pr * δei| + |-(s * eu * u * δpr)| + |δpr * δei| + |-(s * pu * u * δer)| + |-(δpi * er)| +
        |-(δpi * δer)| + |hr * δji| + |-(s * ju * u * δhr)| + |δhr * δji| + |-(s * hu * u * δjr)| +
        |δhi * jr| + |δhi * δjr| := by
      have hre : (pr * δei - s * eu * u * δpr + δpr * δei - s * pu * u * δer - δpi * er - δpi * δer) +
          (hr * δji - s * ju * u * δhr + δhr * δji - s * hu * u * δjr + δhi * jr + δhi * δjr) =
          (((((((((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) + -(δpi * er)) +
            -(δpi * δer)) + hr * δji) + -(s * ju * u * δhr)) + δhr * δji) + -(s * hu * u * δjr)) +
            δhi * jr) + δhi * δjr := by ring
      rw [hre]
      linarith only [
        abs_add_le (((((((((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) + -(δpi * er)) + -(δpi * δer)) + hr * δji) + -(s * ju * u * δhr)) + δhr * δji) + -(s * hu * u * δjr)) + δhi * jr) (δhi * δjr),
        abs_add_le ((((((((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) + -(δpi * er)) + -(δpi * δer)) + hr * δji) + -(s * ju * u * δhr)) + δhr * δji) + -(s * hu * u * δjr)) (δhi * jr),
        abs_add_le (((((((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) + -(δpi * er)) + -(δpi * δer)) + hr * δji) + -(s * ju * u * δhr)) + δhr * δji) (-(s * hu * u * δjr)),
        abs_add_le ((((((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) + -(δpi * er)) + -(δpi * δer)) + hr * δji) + -(s * ju * u * δhr)) (δhr * δji),
        abs_add_le (((((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) + -(δpi * er)) + -(δpi * δer)) + hr * δji) (-(s * ju * u * δhr)),
        abs_add_le ((((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) + -(δpi * er)) + -(δpi * δer)) (hr * δji),
        abs_add_le (((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) + -(δpi * er)) (-(δpi * δer)),
        abs_add_le ((((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) + -(s * pu * u * δer)) (-(δpi * er)),
        abs_add_le (((pr * δei) + -(s * eu * u * δpr)) + δpr * δei) (-(s * pu * u * δer)),
        abs_add_le ((pr * δei) + -(s * eu * u * δpr)) (δpr * δei),
        abs_add_le (pr * δei) (-(s * eu * u * δpr))]
    have hpoly_sum :
        1 * dei0 + euHi * u * (dpr0 + 3 * u ^ 2) + (dpr0 + 3 * u ^ 2) * dei0 +
        3 * u * (der0 + 3 * D2 * u ^ 2) + dpi0 * erHi + dpi0 * (der0 + 3 * D2 * u ^ 2) +
        negHrHi * dji0 + juHi * u * (dhr0 + 3 * H2 * u ^ 2) + (dhr0 + 3 * H2 * u ^ 2) * dji0 +
        huAbsR * u * (djr0 + 3 * C2 * u ^ 2) + dhi0 * jrHi + dhi0 * (djr0 + 3 * C2 * u ^ 2) =
        Q0 + Q1 * u + ((3 * dei0 + dpi0 * (3 * D2)) + (3 * H2 * dji0 + dhi0 * (3 * C2))) * u ^ 2 +
          u3Coeff * u ^ 3 := by
      simp only [Q0, Q1, u3Coeff]; ring
    have hcap3 : u3Coeff * u ^ 3 ≤ m2 * u3Coeff * u ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hu3_le hu3c_nn
      linarith only [h, show u3Coeff * (m2 * u ^ 2) = m2 * u3Coeff * u ^ 2 by ring]
    have hQ2_eq : ((3 * dei0 + dpi0 * (3 * D2)) + (3 * H2 * dji0 + dhi0 * (3 * C2))) * u ^ 2 +
        m2 * u3Coeff * u ^ 2 = Q2 * u ^ 2 := by simp only [Q2]; ring
    linarith only [htri, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, hpoly_sum, hcap3, hQ2_eq]
  set P0R := (1 - C0 ^ 2) + Q0
  set P1R := slopeU - Q1
  set P2R := 6 * C0 * C2 + Q2
  have hquad_nn : 0 ≤ P2R * u ^ 2 + (-P1R) * u + P0R := by
    set M_term := -s * (pr * eu + pu * er + hr * ju + hu * jr) * u
    set E_term := (pr * δei - s * eu * u * δpr + δpr * δei - s * pu * u * δer - δpi * er - δpi * δer) +
      (hr * δji - s * ju * u * δhr + δhr * δji - s * hu * u * δjr + δhi * jr + δhi * δjr)
    have hrev : |M_term| - |E_term| ≤ |M_term + E_term| := by
      have := abs_add_le (M_term + E_term) (-E_term)
      simp only [add_neg_cancel_right, abs_neg] at this; linarith only [this]
    have hM_ge : slopeU * u ≤ |M_term| := by
      simp only [M_term, abs_mul, abs_neg, hs_abs, one_mul, abs_of_nonneg hu_nn]
      have : slopeU ≤ |pr * eu + pu * er + hr * ju + hu * jr| := hslope_ge.trans (le_abs_self _)
      exact mul_le_mul_of_nonneg_right this hu_nn
    rw [hIm_id] at him_gold
    have hid : P2R * u ^ 2 + (-P1R) * u + P0R =
        ((1 - C0 ^ 2) + 6 * C0 * C2 * u ^ 2) + (Q0 + Q1 * u + Q2 * u ^ 2) - slopeU * u := by
      simp only [P0R, P1R, P2R]; ring
    linarith only [hrev, hM_ge, him_gold, hrhs_c1, herr_bound, hid]
  have htr := quartic_golden_case1_eval (m6n := m6n) (m2n := m2n) (a := a) hdP_den
  dsimp only at htr
  rcases htr with ⟨hP0_ev0, hP1_ev0, hP2_ev0, hP0_den, hP1_den, hP2_den⟩
  have hP0_ev : (q4_case1Triple dP m6n m2n).1.eval a = P0R := hP0_ev0.trans (by
    simp only [P0R, Q0, erHi, negHrHi, jrHi, dpr0, dpi0, der0, dei0,
      dhr0, dhi0, djr0, dji0, u3_cap, iv0, d3, m6, m2, d_cut, C0, C1, C2, D0, D1, D2, H0, H1, H2])
  have hP1_ev : (q4_case1Triple dP m6n m2n).2.1.eval a = P1R := hP1_ev0.trans (by
    simp only [P1R, slopeU, Q1, erHi, euHi, huAbsR, jrHi, juHi, dpr0, der0,
      dhr0, djr0, u3_cap, d3, m2, d_cut, C0, C1, C2, D0, D1, D2, H0, H1, H2])
  have hP2_ev : (q4_case1Triple dP m6n m2n).2.2.eval a = P2R := hP2_ev0.trans (by
    simp only [P2R, Q2, u3Coeff, euHi, huAbsR, juHi, dpi0, dei0,
      dhi0, dji0, u3_cap, iv0, m6, m2, d_cut, C0, C1, C2, D1, D2, H1, H2])
  exact quartic_golden_case1_finish hord ha1 halo hahi hP0_ev hP1_ev hP2_ev hP0_den hP1_den hP2_den
    hcase hyt_le_m2 hquad_nn hP2 hnegM0 hnegM1

/-- Soundness of a `polar_golden` piece (Theorem 1.3):
if `checkPolarGoldenPiece a0 a1 x0 x1 xden m6n m2n = true`, then no complex quartic has
`d(p, a) ≥ q4_R.eval a` on `[a0/1000, a1/1000] ∩ (0, 1)`. -/
theorem quartic_polar_golden_cert_sound {a0 a1 x0 x1 xden m6n m2n : ℤ}
    (hord : a0 < a1) (hcert : checkPolarGoldenPiece a0 a1 x0 x1 xden m6n m2n = true)
    {p : Polynomial ℂ} {a : ℝ} {z w : Fin 3 → ℂ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (halo : (a0 : ℝ) / 1000 ≤ a) (hahi : a ≤ (a1 : ℝ) / 1000)
    (hp : p = (X - C (a : ℂ)) * ∏ k : Fin 3, (X - C (z k)))
    (hp' : p.derivative = C (4 : ℂ) * ∏ j : Fin 3, (X - C (w j)))
    (hz : ∀ k, ‖z k‖ ≤ 1)
    (hd : ∀ j, q4_R.eval a ≤ ‖w j - (a : ℂ)‖) :
    False := by
  have hc := hcert
  unfold checkPolarGoldenPiece at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm6_pos, hm2_pos⟩, hpol⟩, hcap6⟩, hcap2⟩, hsigns⟩, hrvQuad⟩,
    hc2Lo⟩, hc2Hi⟩, hc1SlopeD⟩, hjBasePos⟩, hprLo⟩, hpuLo⟩, hhrLo⟩, _hhuAbs⟩, hsq1⟩, hsq2⟩, hP2⟩, hnegM0⟩, hnegM1⟩
  have hxd : 0 < xden := by
    unfold checkPolarSecantQ4 at hpol; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpol
    exact hpol.1.1.1
  have hxdR : (xden : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hxd.ne'
  have hR_pos : 0 < q4_R.eval a := by rw [q4_R_eval]; nlinarith only [ha0, ha1]
  have hpol_res := quartic_polar_secant_cert_sound hord hpol ha0 ha1 halo hahi hp hp' hz hd
  set R : ℝ := q4_R.eval a
  set q : Fin 3 → ℂ := fun j => (R : ℂ) / ((a : ℂ) - w j)
  set μ₁ : ℂ := (q 0 + q 1 + q 2) / 3
  set μ₂ : ℂ := (q 0 * q 1 + q 1 * q 2 + q 2 * q 0) / 3
  set Pi_ : ℂ := q 0 * q 1 * q 2
  set d : ℝ := 1 - μ₁.re
  set yt : ℝ := μ₁.im
  set dP : SPoly := q4_dPoly x0 x1 xden
  have hdP_den : 0 < dP.den := hxd
  set d_cut : ℝ := dP.eval a
  have hq_norm : ∀ j : Fin 3, ‖q j‖ ≤ 1 := by
    intro j; simp only [q, norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    rw [div_le_one (by rw [norm_sub_rev]; linarith only [hR_pos, hd j]), norm_sub_rev]; exact hd j
  have hd_le_cut : d ≤ d_cut := by
    have h1 : (q4_xtPoly x0 x1 xden).eval a < (1 / 3 : ℝ) * ∑ j : Fin 3, (q j).re := hpol_res.1
    have h2 : μ₁.re = (1 / 3 : ℝ) * ∑ j : Fin 3, (q j).re := by
      simp [μ₁, Fin.sum_univ_three, Complex.div_ofNat_re]; ring
    have h3 : d_cut = 1 - (q4_xtPoly x0 x1 xden).eval a := q4_dPoly_eval x0 x1 xden hxdR a
    linarith only [h1, h2, h3]
  have hd_cut_pos : 0 < d_cut := by
    have h1 : (q4_xtPoly x0 x1 xden).eval a < (1 / 3 : ℝ) * ∑ j : Fin 3, (q j).re := hpol_res.1
    have h2 : (1 / 3 : ℝ) * ∑ j : Fin 3, (q j).re ≤ 1 := by
      have : ∑ j : Fin 3, (q j).re ≤ 3 := by
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (Complex.re_le_norm _).trans (hq_norm j)
      linarith only [this]
    have h3 : d_cut = 1 - (q4_xtPoly x0 x1 xden).eval a := q4_dPoly_eval x0 x1 xden hxdR a
    linarith only [h1, h2, h3]
  set m6 : ℝ := (m6n : ℝ) / 1000
  set m2 : ℝ := (m2n : ℝ) / 1000
  have hm6_posR : 0 < m6 := div_pos (Int.cast_pos.mpr hm6_pos) (by norm_num)
  have hm2_posR : 0 < m2 := div_pos (Int.cast_pos.mpr hm2_pos) (by norm_num)
  have hcap6R : 6 * d_cut ≤ m6 ^ 2 := by
    have h := SPoly.eval_nonneg_of_nonnegOn _ a0 a1 1000 (by decide) hord hcap6 halo hahi
    rw [SPoly.eval_sub _ _ (by show 0 < (1000000 : ℤ); decide) (SPoly.den_pos_scale 6 dP hdP_den),
      SPoly.eval_ofRat, SPoly.eval_scale] at h
    have hsq : (m6n : ℝ) * (m6n : ℝ) / (1000000 : ℝ) = m6 ^ 2 := by simp only [m6]; ring
    push_cast at h
    change 0 ≤ (m6n : ℝ) * (m6n : ℝ) / (1000000 : ℝ) - 6 * d_cut at h
    linarith only [h, hsq]
  have hcap2R : 2 * d_cut ≤ m2 ^ 2 := by
    have h := SPoly.eval_nonneg_of_nonnegOn _ a0 a1 1000 (by decide) hord hcap2 halo hahi
    rw [SPoly.eval_sub _ _ (by show 0 < (1000000 : ℤ); decide) (SPoly.den_pos_scale 2 dP hdP_den),
      SPoly.eval_ofRat, SPoly.eval_scale] at h
    have hsq : (m2n : ℝ) * (m2n : ℝ) / (1000000 : ℝ) = m2 ^ 2 := by simp only [m2]; ring
    push_cast at h
    change 0 ≤ (m2n : ℝ) * (m2n : ℝ) / (1000000 : ℝ) - 2 * d_cut at h
    linarith only [h, hsq]
  have hgold := quartic_golden_identity hR_pos hp hp' hz hd
  dsimp only at hgold
  have hpert := quartic_u_perturbation_bounds hq_norm hm6_posR hm2_posR (by linarith only [hcap6R, hd_le_cut])
    (by linarith only [hcap2R, hd_le_cut])
  dsimp only at hpert
  rcases hpert with ⟨hd_nn, hyt_le_m2, hU1_re, hU1_im, h3μ1, h3μ2, hPi__eq, hrv_lo, hrv_hi,
    hiv_eq, hab_le, hU3_le, hPi__le1⟩
  set U₁ : ℂ := (1 - q 0) + (1 - q 1) + (1 - q 2)
  set V₂ : ℂ := (1 - q 0) * (1 - q 1) + (1 - q 1) * (1 - q 2) + (1 - q 2) * (1 - q 0)
  set U₃ : ℂ := (1 - q 0) * (1 - q 1) * (1 - q 2)
  set ab : ℝ := (1 - q 0).re * (1 - q 0).im + (1 - q 1).re * (1 - q 1).im + (1 - q 2).re * (1 - q 2).im
  set Jt : ℂ := 4 * (R : ℂ) ^ 3 - 6 * (a : ℂ) * (R : ℂ) ^ 2 * μ₁ +
    4 * (a : ℂ) ^ 2 * (R : ℂ) * μ₂ - (a : ℂ) ^ 3 * Pi_
  set E2P : ℂ := 6 * (R : ℂ) ^ 2 * μ₁ - 8 * (a : ℂ) * (R : ℂ) * μ₂ + 3 * (a : ℂ) ^ 2 * Pi_
  set CE1_bar : ℂ := 3 * (a : ℂ) * conj Pi_ - 4 * (R : ℂ) * conj μ₂
  change 0 ≤ d at hd_nn
  change |yt| ≤ m2 at hyt_le_m2
  change U₁.re = 3 * d at hU1_re
  change U₁.im = -3 * yt at hU1_im
  change 3 * μ₁ = 3 - U₁ at h3μ1
  change 3 * μ₂ = 3 - 2 * U₁ + V₂ at h3μ2
  change Pi_ = 1 - U₁ + V₂ - U₃ at hPi__eq
  change -3 * yt ^ 2 ≤ V₂.re at hrv_lo
  change V₂.re ≤ 3 * d + 3 * d ^ 2 at hrv_hi
  change V₂.im = -9 * d * yt - ab at hiv_eq
  change |ab| ≤ 3 * m6 * d at hab_le
  change ‖U₃‖ ≤ 2 * m2 * d at hU3_le
  change ‖Pi_‖ ≤ 1 at hPi__le1
  change ‖conj Pi_ * E2P + CE1_bar * Jt‖ ≤ ‖Pi_‖ ^ 2 - ‖Jt‖ ^ 2 at hgold
  have hC0_pos : 0 < q4_C0.eval a := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns q4_C0 (by simp)) halo hahi
  have hC1_pos : 0 < q4_C1.eval a := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns q4_C1 (by simp)) halo hahi
  have hC2_pos : 0 < q4_C2.eval a := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns q4_C2 (by simp)) halo hahi
  have hD0_pos : 0 < q4_D0.eval a := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns q4_D0 (by simp)) halo hahi
  have hD1_pos : 0 < q4_D1.eval a := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns q4_D1 (by simp)) halo hahi
  have hD2_pos : 0 < q4_D2.eval a := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns q4_D2 (by simp)) halo hahi
  have hH0_neg : q4_H0.eval a < 0 := by
    have h := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns (q4_H0.scale (-1)) (by simp)) halo hahi
    rw [SPoly.eval_scale] at h; push_cast at h; linarith only [h]
  have hH1_neg : q4_H1.eval a < 0 := by
    have h := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns (q4_H1.scale (-1)) (by simp)) halo hahi
    rw [SPoly.eval_scale] at h; push_cast at h; linarith only [h]
  have hH2_pos : 0 < q4_H2.eval a := SPoly.eval_pos_of_posOn _ a0 a1 1000 (by decide) hord (hsigns q4_H2 (by simp)) halo hahi
  have hJt_U : Jt = (q4_C0.eval a : ℂ) + (q4_C1.eval a : ℂ) * U₁ + (q4_C2.eval a : ℂ) * V₂ + (a : ℂ) ^ 3 * U₃ := by
    have hC0e : (q4_C0.eval a : ℂ) = 4 * (R : ℂ) ^ 3 - 6 * (a : ℂ) * (R : ℂ) ^ 2 + 4 * (a : ℂ) ^ 2 * (R : ℂ) - (a : ℂ) ^ 3 := by
      rw [q4_C0_eval]; push_cast; rfl
    have hC1e : (q4_C1.eval a : ℂ) = 2 * (a : ℂ) * (R : ℂ) ^ 2 - (8 / 3 : ℂ) * (a : ℂ) ^ 2 * (R : ℂ) + (a : ℂ) ^ 3 := by
      rw [q4_C1_eval]; push_cast; rfl
    have hC2e : (q4_C2.eval a : ℂ) = (4 / 3 : ℂ) * (a : ℂ) ^ 2 * (R : ℂ) - (a : ℂ) ^ 3 := by
      rw [q4_C2_eval]; push_cast; rfl
    rw [hC0e, hC1e, hC2e]; simp only [Jt]; rw [hPi__eq]
    linear_combination -2 * (a : ℂ) * (R : ℂ) ^ 2 * h3μ1 + (4 / 3 : ℂ) * (a : ℂ) ^ 2 * (R : ℂ) * h3μ2
  have hE2P_U : E2P = (q4_D0.eval a : ℂ) + (q4_D1.eval a : ℂ) * U₁ + (q4_D2.eval a : ℂ) * V₂ - 3 * (a : ℂ) ^ 2 * U₃ := by
    have hD0e : (q4_D0.eval a : ℂ) = 6 * (R : ℂ) ^ 2 - 8 * (a : ℂ) * (R : ℂ) + 3 * (a : ℂ) ^ 2 := by
      rw [q4_D0_eval]; push_cast; rfl
    have hD1e : (q4_D1.eval a : ℂ) = (16 / 3 : ℂ) * (a : ℂ) * (R : ℂ) - 2 * (R : ℂ) ^ 2 - 3 * (a : ℂ) ^ 2 := by
      rw [q4_D1_eval]; push_cast; rfl
    have hD2e : (q4_D2.eval a : ℂ) = 3 * (a : ℂ) ^ 2 - (8 / 3 : ℂ) * (a : ℂ) * (R : ℂ) := by
      rw [q4_D2_eval]; push_cast; rfl
    rw [hD0e, hD1e, hD2e]; simp only [E2P]; rw [hPi__eq]
    linear_combination 2 * (R : ℂ) ^ 2 * h3μ1 - (8 / 3 : ℂ) * (a : ℂ) * (R : ℂ) * h3μ2
  have hCE1_U : CE1_bar = (q4_H0.eval a : ℂ) + (q4_H1.eval a : ℂ) * conj U₁ + (q4_H2.eval a : ℂ) * conj V₂ - 3 * (a : ℂ) * conj U₃ := by
    have hH0e : (q4_H0.eval a : ℂ) = 3 * (a : ℂ) - 4 * (R : ℂ) := by rw [q4_H0_eval]; push_cast; rfl
    have hH1e : (q4_H1.eval a : ℂ) = (8 / 3 : ℂ) * (R : ℂ) - 3 * (a : ℂ) := by rw [q4_H1_eval]; push_cast; rfl
    have hH2e : (q4_H2.eval a : ℂ) = 3 * (a : ℂ) - (4 / 3 : ℂ) * (R : ℂ) := by rw [q4_H2_eval]; push_cast; rfl
    have hc3μ2 : 3 * conj μ₂ = 3 - 2 * conj U₁ + conj V₂ := by
      have h := congrArg (starRingEnd ℂ) h3μ2
      simpa [map_add, map_sub, map_mul, map_ofNat] using h
    have hcPi_ : conj Pi_ = 1 - conj U₁ + conj V₂ - conj U₃ := by
      have h := congrArg (starRingEnd ℂ) hPi__eq
      simpa [map_add, map_sub, map_one] using h
    rw [hH0e, hH1e, hH2e]; simp only [CE1_bar]; rw [hcPi_]
    linear_combination -(4 / 3 : ℂ) * (R : ℂ) * hc3μ2
  set lam : ℝ := d / d_cut
  have hlam0 : 0 ≤ lam := div_nonneg hd_nn hd_cut_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hd_cut_pos).mpr hd_le_cut
  have hd_eq_lam : d = lam * d_cut := by simp only [lam]; field_simp [hd_cut_pos.ne']
  have hU3_re_le : |U₃.re| ≤ 2 * m2 * d := (Complex.abs_re_le_norm U₃).trans hU3_le
  have hU3_im_le : |U₃.im| ≤ 2 * m2 * d := (Complex.abs_im_le_norm U₃).trans hU3_le
  by_cases hcase : |yt| ≤ (3 / 10 : ℝ) * (1 - a)
  · exact quartic_golden_case2 hord ha0 ha1 halo hahi hdP_den hd_nn hd_cut_pos hlam0 hlam1 hd_eq_lam
      hm2_posR hC1_pos hC2_pos hD1_pos hD2_pos hH1_neg hH2_pos hgold hU1_re hU1_im hPi__eq
      hJt_U hE2P_U hCE1_U hrv_lo hrv_hi hiv_eq hab_le hU3_re_le hU3_im_le hcase hrvQuad hc2Lo hc2Hi
  · push Not at hcase
    exact quartic_golden_case1 hord ha0 ha1 halo hahi hdP_den hd_nn hd_le_cut hd_cut_pos hlam0 hlam1 hd_eq_lam
      hm6_posR hm2_posR hC0_pos hC1_pos hC2_pos hD0_pos hD1_pos hD2_pos hH0_neg hH1_neg hH2_pos
      hgold hPi__le1 hU1_re hU1_im hPi__eq hJt_U hE2P_U hCE1_U hrv_lo hrv_hi hiv_eq hab_le
      hU3_re_le hU3_im_le hyt_le_m2 hcase hc1SlopeD hjBasePos hprLo hpuLo hhrLo hsq1 hsq2 hP2 hnegM0 hnegM1

/-! ## Theorem 1.3: Unconditional Complex Quartic Bound (`c_4 ≥ 31 / 100`) -/

/-- Theorem 1.3 (Unconditional Complex Quartic Theorem):
every monic complex quartic with all 4 roots in the closed unit disk and root `a ∈ [0, 1]`
has a critical point within distance `1 - (31 / 100) * a * (1 - a)` of `a`.
Strictly exceeds Borcea 2-variance (`1/4`), the Two-Channel ceiling (`59/228`),
and Miller's 2004 constant (`3/10`). -/
theorem quartic_sendov_gap_31_100 : IsValidSendovGapConst 4 (31 / 100) := by
  intro p a hp
  have ha0 : 0 ≤ a := hp.2.2.2.1
  have ha1 : a ≤ 1 := hp.2.2.2.2.1
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · simpa using satisfiesSendovGap_zero hp
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · simpa using satisfiesSendovGap_one hp
  by_contra hno
  simp only [SatisfiesSendovGap, not_exists, not_and, not_le] at hno
  obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, _, _⟩ := exists_roots_and_crit_tuples (by omega : 1 ≤ 3) hp
  have hp'_4 : p.derivative = C (4 : ℂ) * ∏ j : Fin 3, (X - C (w j)) := by simpa using hp'_fac
  have hd : ∀ j : Fin 3, q4_R.eval a ≤ ‖w j - (a : ℂ)‖ := by
    intro j
    have hw_root : p.derivative.IsRoot (w j) := by
      rw [Polynomial.IsRoot, hp'_4, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    rw [q4_R_eval]; exact (hno (w j) hw_root).le
  -- Partition `(0, 1)` across the `12` certified rational subintervals:
  by_cases h1 : a ≤ 735 / 1000
  · have hpol := quartic_polar_secant_cert_sound (by decide) q4_cert_piece1 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
    have hR_pos : 0 < q4_R.eval a := by rw [q4_R_eval]; nlinarith
    have hq_le1 : ∀ j : Fin 3, (((q4_R.eval a : ℝ) : ℂ) / ((a : ℂ) - w j)).re ≤ 1 := by
      intro j
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        div_le_one (by rw [norm_sub_rev]; linarith [hd j]), norm_sub_rev]
      exact hd j
    have hxt_le1 : (1 / 3 : ℝ) * ∑ j : Fin 3, (((q4_R.eval a : ℝ) : ℂ) / ((a : ℂ) - w j)).re ≤ 1 := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hq_le1 j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    have hcut1 : (q4_xtPoly 1 0 1).eval a = 1 := by simp [q4_xtPoly_eval]
    linarith [hpol.1]
  push Not at h1
  by_cases h2 : a ≤ 780 / 1000
  · exact quartic_polar_origin_cert_sound (by decide) q4_cert_piece2 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h2
  by_cases h3 : a ≤ 820 / 1000
  · exact quartic_polar_origin_cert_sound (by decide) q4_cert_piece3 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h3
  by_cases h4 : a ≤ 860 / 1000
  · exact quartic_polar_origin_cert_sound (by decide) q4_cert_piece4 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h4
  by_cases h5 : a ≤ 890 / 1000
  · exact quartic_polar_golden_cert_sound (by decide) q4_cert_piece5 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h5
  by_cases h6 : a ≤ 920 / 1000
  · exact quartic_polar_golden_cert_sound (by decide) q4_cert_piece6 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h6
  by_cases h7 : a ≤ 945 / 1000
  · exact quartic_polar_golden_cert_sound (by decide) q4_cert_piece7 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h7
  by_cases h8 : a ≤ 965 / 1000
  · exact quartic_polar_golden_cert_sound (by decide) q4_cert_piece8 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h8
  by_cases h9 : a ≤ 974 / 1000
  · exact quartic_polar_golden_cert_sound (by decide) q4_cert_piece9 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h9
  by_cases h10 : a ≤ 982 / 1000
  · exact quartic_polar_golden_cert_sound (by decide) q4_cert_piece10 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h10
  by_cases h11 : a ≤ 993 / 1000
  · exact quartic_polar_golden_cert_sound (by decide) q4_cert_piece11 ha0' ha1'
      (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd
  push Not at h11
  exact quartic_polar_golden_cert_sound (by decide) q4_cert_piece12 ha0' ha1'
    (by norm_num; linarith) (by norm_num; linarith) hp_fac hp'_4 hz_norm hd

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
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> norm_num

end SendovGap
