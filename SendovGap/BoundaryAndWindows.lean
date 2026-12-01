/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap.Basic

import Mathlib.Tactic

/-!
# SendovGap.BoundaryAndWindows

Pure-kernel Lean 4 formalization of:
1. **`Pod 9` Theorem 4 (`twoChannelBdryThreshold`):**
   - Exact Two-Channel boundary ceiling
     `c_n^{2ch,bdry} = (n - 2)(9 n^2 - 28 n + 27) / (6 n (n^3 - 4 n^2 + 6 n - 5)) < 3 / (2 n)`
     for all `n ≥ 3` (with `c_3^{2ch,bdry} = 1/3`, `c_4^{2ch,bdry} = 59/228`), and exact
     feasibility equivalence `xiOrig n c < xiPol n c ↔ twoChannelBdryThreshold n < c`.
2. **`AS10` Theorem 4A (Universal Redundancy of Scalar Gauss–Lucas & All-`n` Cohn `SC2` Limit `1/3`):**
   - Gauss–Lucas lower bound `xt ≥ xtGL a R = (R^2 + a^2 - 1) / (2 a R)`.
   - Exact algebraic identity `polarQuad a R (xtGL a R) t = 1 - (1 - a^2)(1 - t) - ((1 - a^2)/R)^2 t (1 - t) < 1`,
     proving that Polar strictly implies `xt > xtGL a R` for EVERY `n ≥ 2`, `a ∈ (0, 1)`, `R > 0`.
   - Universal all-`n` Cohn `SC2` single-cluster boundary escape: on `p(z) = (z + R - a)^n - R^n`,
     the `SC2` margin has exact `ε → 0⁺` slope `(3 c - 1) * n` for ALL `n ≥ 4`, `c < 1/2`,
     eliminating the single-cluster obstruction for every `n ≥ 4` and every `c < 1/3`.
3. **`AS10` Theorem 4B (All-`n` Doubled `[0, 1/n]` & Logarithmic `[0, ⌊log_3(n/2)⌋/(2n)]` Windows):**
   - Unconditional `SatisfiesSendovGap p a (1 - (1/2) a (1 - a))` for ALL `n ≥ 2` and `a ∈ [0, 1/n]`
     (exact `n = 2`, pure-kernel Bernstein for `n = 3, 4`, `(4/3)^5 < 24/5` for `n = 5`,
     and `(1 + 5/(3n))^n ≤ 6881/1296 < 35/6` for all `n ≥ 6`).
   - Logarithmic window `a ∈ [0, k / (2n)]` whenever `n ≥ 6`, `k ≥ 1`, `2 * 3^k ≤ n`
     (in particular `k = Nat.log 3 (n / 2)`) via Bernoulli's inequality (zero transcendentals).
4. **`AS10` Theorem 4C (Exact `1/n` Boundary Cap of Borcea 2-Variance for All `n ≥ 3`):**
   - Explicit unit-circle polynomials `P_{n,a}(z)` with `rootCentroid = 0` and
     `rootTwoVarianceSq = 1 - (1 - a^2) / n`, proving Borcea's 2-variance bound cannot exceed `1/n`
     for any `n ≥ 3`.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate
open Polynomial Complex MeasureTheory

namespace SendovGap

/-! ## `Pod 9` Theorem 4: Exact Two-Channel Boundary Threshold `c_n^{2ch,bdry}` -/

/-- Exact Two-Channel (Polar + Origin) boundary threshold `c_n^{2ch,bdry}` (`Pod 9` Theorem 4). -/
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

theorem twoChannelBdryThreshold_denom_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < (n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 5 := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) - 3
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hid : (n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 5 =
      t ^ 3 + 5 * t ^ 2 + 9 * t + 4 := by dsimp only [t]; ring
  rw [hid]; positivity

theorem twoChannelBdryThreshold_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < twoChannelBdryThreshold n := by
  unfold twoChannelBdryThreshold; norm_num only
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) - 3
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hnum2 : 0 < 9 * (n : ℝ) ^ 2 - 28 * (n : ℝ) + 27 := by
    have hid : 9 * (n : ℝ) ^ 2 - 28 * (n : ℝ) + 27 = 9 * t ^ 2 + 26 * t + 24 := by
      dsimp only [t]; ring
    rw [hid]; positivity
  have hden := twoChannelBdryThreshold_denom_pos hn
  exact div_pos (mul_pos (by linarith) hnum2) (mul_pos (by linarith) hden)

theorem twoChannelBdryThreshold_at_3 : twoChannelBdryThreshold 3 = 1 / 3 := by
  unfold twoChannelBdryThreshold; norm_num

theorem twoChannelBdryThreshold_at_4 : twoChannelBdryThreshold 4 = 59 / 228 := by
  unfold twoChannelBdryThreshold; norm_num

/-- `Pod 9` Theorem 4 / `AS10` Theorem 4A: `c_n^{2ch,bdry} < 3 / (2 n)` for ALL `n ≥ 3`. -/
theorem twoChannelBdryThreshold_lt_three_over_two_n {n : ℕ} (hn : 3 ≤ n) :
    twoChannelBdryThreshold n < 3 / (2 * (n : ℝ)) := by
  unfold twoChannelBdryThreshold; norm_num only
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden := twoChannelBdryThreshold_denom_pos hn
  have hden_full : 0 < 6 * (n : ℝ) * ((n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 5) :=
    mul_pos (by linarith) hden
  have h2n : 0 < 2 * (n : ℝ) := by linarith
  rw [div_lt_div_iff₀ hden_full h2n]
  set t : ℝ := (n : ℝ) - 3
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hdiff : 3 * (6 * (n : ℝ) * ((n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 5)) -
      ((n : ℝ) - 2) * (9 * (n : ℝ) ^ 2 - 28 * (n : ℝ) + 27) * (2 * (n : ℝ)) =
      2 * (n : ℝ) * (10 * t ^ 2 + 31 * t + 12) := by
    dsimp only [t]; ring
  have hpos : 0 < 2 * (n : ℝ) * (10 * t ^ 2 + 31 * t + 12) := by positivity
  linarith

/-- Exact Two-Channel boundary feasibility characterization for all `n ≥ 3`:
`xiOrig n c < xiPol n c ↔ twoChannelBdryThreshold n < c`. -/
theorem xiOrig_lt_xiPol_iff {n : ℕ} (hn : 3 ≤ n) (c : ℝ) :
    xiOrig n c < xiPol n c ↔ twoChannelBdryThreshold n < c := by
  unfold xiOrig xiPol twoChannelBdryThreshold; norm_num only
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h3n5 : (0 : ℝ) < 3 * (n : ℝ) - 5 := by linarith
  have hden := twoChannelBdryThreshold_denom_pos hn
  have hden_full : 0 < 6 * (n : ℝ) * ((n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 5) :=
    mul_pos (by linarith) hden
  have hscale : 0 < 6 * (n : ℝ) * (3 * (n : ℝ) - 5) := by positivity
  have hid : (6 * (n : ℝ) * (3 * (n : ℝ) - 5)) *
      ((c + ((n : ℝ) - 5) / 6) -
        ((2 * (n : ℝ) - 3 - (n : ℝ) ^ 2 * c) * ((n : ℝ) - 1) * ((n : ℝ) - 3)) /
          ((n : ℝ) * (3 * (n : ℝ) - 5))) =
      (6 * (n : ℝ) * ((n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 5)) * c -
        ((n : ℝ) - 2) * (9 * (n : ℝ) ^ 2 - 28 * (n : ℝ) + 27) := by
    have hprod_ne : (n : ℝ) * (3 * (n : ℝ) - 5) ≠ 0 := (mul_pos hn_pos h3n5).ne'
    have hcancel : (6 * (n : ℝ) * (3 * (n : ℝ) - 5)) *
        (((2 * (n : ℝ) - 3 - (n : ℝ) ^ 2 * c) * ((n : ℝ) - 1) * ((n : ℝ) - 3)) /
          ((n : ℝ) * (3 * (n : ℝ) - 5))) =
        6 * ((2 * (n : ℝ) - 3 - (n : ℝ) ^ 2 * c) * ((n : ℝ) - 1) * ((n : ℝ) - 3)) := by
      have : 6 * (n : ℝ) * (3 * (n : ℝ) - 5) = 6 * ((n : ℝ) * (3 * (n : ℝ) - 5)) := by ring
      rw [this, mul_assoc, mul_div_cancel₀ _ hprod_ne]
    rw [mul_sub, hcancel]
    ring
  constructor
  · intro hlt
    have hpos : 0 < (6 * (n : ℝ) * (3 * (n : ℝ) - 5)) *
        ((c + ((n : ℝ) - 5) / 6) -
          ((2 * (n : ℝ) - 3 - (n : ℝ) ^ 2 * c) * ((n : ℝ) - 1) * ((n : ℝ) - 3)) /
            ((n : ℝ) * (3 * (n : ℝ) - 5))) := mul_pos hscale (by linarith)
    rw [hid] at hpos
    exact (div_lt_iff₀ hden_full).mpr (by linarith)
  · intro hlt
    have hgt := (div_lt_iff₀ hden_full).mp hlt
    have hpos : 0 < (6 * (n : ℝ) * (3 * (n : ℝ) - 5)) *
        ((c + ((n : ℝ) - 5) / 6) -
          ((2 * (n : ℝ) - 3 - (n : ℝ) ^ 2 * c) * ((n : ℝ) - 1) * ((n : ℝ) - 3)) /
            ((n : ℝ) * (3 * (n : ℝ) - 5))) := by rw [hid]; linarith
    have hdiff : 0 < (c + ((n : ℝ) - 5) / 6) -
        ((2 * (n : ℝ) - 3 - (n : ℝ) ^ 2 * c) * ((n : ℝ) - 1) * ((n : ℝ) - 3)) /
          ((n : ℝ) * (3 * (n : ℝ) - 5)) := by nlinarith
    linarith

/-! ## `AS10` Theorem 4A(i)-(ii): Universal Redundancy of Scalar Gauss–Lucas Behind Polar -/

/-- Gauss–Lucas scalar half-plane lower bound `xt_GL(a, R) = (R^2 + a^2 - 1) / (2 a R)`. -/
noncomputable def xtGL (a R : ℝ) : ℝ :=
  (R ^ 2 + a ^ 2 - 1) / (((2 : ℕ) : ℝ) * a * R)

/-- `AS10` Theorem 4A(i): for every polynomial with unit-disk roots and `d(p, a) ≥ R > 0`,
Gauss–Lucas implies `xt ≥ xtGL a R`. -/
theorem gauss_lucas_x_tilde_lower_bound {p : Polynomial ℂ} {m : ℕ} {a R : ℝ} {w : Fin m → ℂ}
    (hm : 1 ≤ m) (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R)
    (hp : HasUnitDiskRoots p (m + 1) a)
    (hp' : p.derivative = C (((m + 1 : ℕ) : ℂ)) * ∏ j : Fin m, (X - C (w j)))
    (hd : ∀ j, R ≤ ‖w j - (a : ℂ)‖) :
    xtGL a R ≤ (1 / (m : ℝ)) * ∑ j : Fin m, ((R : ℂ) / ((a : ℂ) - w j)).re := by
  have hpt : ∀ j : Fin m, xtGL a R ≤ ((R : ℂ) / ((a : ℂ) - w j)).re := by
    intro j
    have hw_root : p.derivative.IsRoot (w j) := by
      rw [Polynomial.IsRoot, hp', Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    have hw_disk : ‖w j‖ ≤ 1 := gauss_lucas_unit_disk hp hw_root
    set u : ℂ := (a : ℂ) - w j
    have hu_norm : R ≤ ‖u‖ := by
      have h1 : ‖u‖ = ‖w j - (a : ℂ)‖ := norm_sub_rev (a : ℂ) (w j)
      rw [h1]; exact hd j
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hR hu_norm
    have hnsq_pos : 0 < Complex.normSq u := by
      rw [Complex.normSq_eq_norm_sq]; positivity
    have hw_sq : a ^ 2 - 2 * a * u.re + ‖u‖ ^ 2 ≤ 1 := by
      have h1 : w j = (a : ℂ) - u := by simp [u]
      have h2 : ‖w j‖ ^ 2 = a ^ 2 - 2 * a * u.re + ‖u‖ ^ 2 := by
        rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub]
        ring
      have h3 : ‖w j‖ ^ 2 ≤ 1 := by nlinarith [hw_disk, norm_nonneg (w j)]
      linarith
    have hre_div : ((R : ℂ) / u).re = R * u.re / ‖u‖ ^ 2 := by
      rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero,
        Complex.normSq_eq_norm_sq]
    rw [hre_div, xtGL]; norm_num only
    have h2aR : 0 < 2 * a * R := by positivity
    have hu2_pos : 0 < ‖u‖ ^ 2 := by positivity
    rw [div_le_div_iff₀ h2aR hu2_pos]
    have h1ma2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hR2_le : R ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith
    have hkey : (1 - a ^ 2) * R ^ 2 ≤ (1 - a ^ 2) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hR2_le h1ma2
    have hmul : R ^ 2 * (‖u‖ ^ 2 + a ^ 2 - 1) ≤ R ^ 2 * (2 * a * u.re) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (m : ℝ) * xtGL a R ≤ ∑ j : Fin m, ((R : ℂ) / ((a : ℂ) - w j)).re := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  rw [one_div, le_inv_mul_iff₀ hm_pos]
  linarith

/-- `AS10` Theorem 4A(ii) exact 4-line algebraic identity:
`polarQuad a R (xtGL a R) t = 1 - (1 - a^2)(1 - t) - ((1 - a^2)/R)^2 t (1 - t)`. -/
theorem polarQuad_at_xtGL {a R t : ℝ} (ha0 : 0 < a) (hR : 0 < R) :
    polarQuad a R (xtGL a R) t =
      1 - (1 - a ^ 2) * (1 - t) - ((1 - a ^ 2) / R) ^ 2 * t * (1 - t) := by
  unfold polarQuad xtGL
  field_simp [ha0.ne', hR.ne']
  ring

/-- `AS10` Theorem 4A(ii) pointwise strict inequality: `polarQuad a R (xtGL a R) t < 1`
for every `t ∈ [0, 1)`. -/
theorem polarQuad_at_xtGL_lt_one {a R t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    polarQuad a R (xtGL a R) t < 1 := by
  rw [polarQuad_at_xtGL ha0 hR]
  have h1 : 0 < (1 - a ^ 2) * (1 - t) := mul_pos (by nlinarith) (by linarith)
  have h2 : 0 ≤ ((1 - a ^ 2) / R) ^ 2 * t * (1 - t) := by
    have ht1' : 0 ≤ 1 - t := by linarith
    positivity
  linarith

/-- `AS10` Theorem 4A(ii) integral bound: `∫_0^1 (polarQuad a R (xtGL a R) t)^(m/2) dt < 1`
for EVERY `m ≥ 1`, `a ∈ (0, 1)`, `R > 0` with `-1 ≤ xtGL a R`. -/
theorem polar_integral_at_xtGL_lt_one {m : ℕ} {a R : ℝ} (hm : 1 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R) (hgl : -1 ≤ xtGL a R) :
    ∫ t in (0 : ℝ)..1, (polarQuad a R (xtGL a R) t) ^ ((m : ℝ) / 2) < 1 := by
  set f : ℝ → ℝ := fun t => (polarQuad a R (xtGL a R) t) ^ ((m : ℝ) / 2)
  have hcont : Continuous f := by
    have hc : Continuous (fun t : ℝ => polarQuad a R (xtGL a R) t) := by unfold polarQuad; fun_prop
    exact hc.rpow_const fun _ => Or.inr (by positivity)
  have hsplit : ∫ t in (0 : ℝ)..1, f t =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t) + (∫ t in (1 / 2 : ℝ)..1, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)).symm
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  set c_half : ℝ := (1 - (1 - a ^ 2) / 2) ^ ((m : ℝ) / 2)
  have hc_lt1 : c_half < 1 := by
    have hbase0 : 0 ≤ 1 - (1 - a ^ 2) / 2 := by nlinarith
    have hbase1 : 1 - (1 - a ^ 2) / 2 < 1 := by nlinarith
    exact Real.rpow_lt_one hbase0 hbase1 hm_pos
  have hpart1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t ≤ (1 / 2 : ℝ) * c_half := by
    have hle : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f t ≤ ∫ _t in (0 : ℝ)..(1 / 2 : ℝ), c_half := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable 0 (1 / 2)) intervalIntegrable_const fun t ht => ?_
      have hP0 := polarQuad_nonneg hR ha0.le ha1.le ht.1 hgl
      have hPle : polarQuad a R (xtGL a R) t ≤ 1 - (1 - a ^ 2) / 2 := by
        rw [polarQuad_at_xtGL ha0 hR]
        have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
        have h1 : (1 - a ^ 2) / 2 ≤ (1 - a ^ 2) * (1 - t) := by nlinarith [ht.2]
        have h2 : 0 ≤ ((1 - a ^ 2) / R) ^ 2 * t * (1 - t) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) ht.1) (by linarith [ht.2])
        linarith
      exact Real.rpow_le_rpow hP0 hPle hm_pos.le
    simpa [intervalIntegral.integral_const] using hle
  have hpart2 : ∫ t in (1 / 2 : ℝ)..1, f t ≤ 1 / 2 := by
    have hle : ∫ t in (1 / 2 : ℝ)..1, f t ≤ ∫ _t in (1 / 2 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable (1 / 2) 1) intervalIntegrable_const fun t ht => ?_
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hP0 := polarQuad_nonneg hR ha0.le ha1.le ht0 hgl
      have hPle : polarQuad a R (xtGL a R) t ≤ 1 := by
        rw [polarQuad_at_xtGL ha0 hR]
        have h1 : 0 ≤ (1 - a ^ 2) * (1 - t) := mul_nonneg (by nlinarith) (by linarith [ht.2])
        have h2 : 0 ≤ ((1 - a ^ 2) / R) ^ 2 * t * (1 - t) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) ht0) (by linarith [ht.2])
        linarith
      calc f t = (polarQuad a R (xtGL a R) t) ^ ((m : ℝ) / 2) := rfl
        _ ≤ (1 : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_le_rpow hP0 hPle hm_pos.le
        _ = 1 := Real.one_rpow _
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    linarith
  rw [hsplit]
  linarith

/-- `AS10` Theorem 4A(ii) universal dominance: ANY `(a, R, xt)` satisfying the Polar channel
inequality automatically satisfies `xtGL a R < xt` strictly. Adjoining scalar Gauss–Lucas
adds zero constraint anywhere on `(0, 1)`. -/
theorem polar_strictly_implies_gt_xtGL {m : ℕ} {a R xt : ℝ} (hm : 1 ≤ m)
    (ha0 : 0 < a) (ha1 : a < 1) (hR : 0 < R) (hgl : -1 ≤ xtGL a R) (hxt : -1 ≤ xt)
    (hpol : 1 ≤ ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2)) :
    xtGL a R < xt := by
  by_contra hle; push Not at hle
  have hmono : ∫ t in (0 : ℝ)..1, (polarQuad a R xt t) ^ ((m : ℝ) / 2) ≤
      ∫ t in (0 : ℝ)..1, (polarQuad a R (xtGL a R) t) ^ ((m : ℝ) / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht => ?_
    · have hc : Continuous (fun t : ℝ => polarQuad a R xt t) := by unfold polarQuad; fun_prop
      exact (hc.rpow_const fun _ => Or.inr (by positivity)).intervalIntegrable 0 1
    · have hc : Continuous (fun t : ℝ => polarQuad a R (xtGL a R) t) := by unfold polarQuad; fun_prop
      exact (hc.rpow_const fun _ => Or.inr (by positivity)).intervalIntegrable 0 1
    · exact Real.rpow_le_rpow (polarQuad_nonneg hR ha0.le ha1.le ht.1 hxt)
        (polarQuad_mono_x hR ha0.le ha1.le ht.1 hle) (by positivity)
  have hlt := polar_integral_at_xtGL_lt_one hm ha0 ha1 hR hgl
  linarith

/-! ## `AS10` Theorem 4A(iii): Universal All-`n` Cohn `SC2` Single-Cluster Limit `1/3` -/

/-- Single-cluster boundary test polynomial `p(z) = (z + (R - a))^n - R^n`,
whose `n - 1` critical points all coincide at `a - R` (so `q̃_j = 1`). -/
noncomputable def singleClusterPoly (n : ℕ) (a R : ℝ) : Polynomial ℂ :=
  (X + C ((R - a : ℝ) : ℂ)) ^ n - C ((R ^ n : ℝ) : ℂ)

/-- Exact Cohn `SC2` margin `(1 - |e_{n-1}|^2) - |e_{n-2} - e_1 e_{n-1}|` on
`singleClusterPoly n (1 - ε) (1 - c (1 - ε) ε)`. -/
noncomputable def sc2SingleClusterQ0 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (R ^ n - α ^ n) / a

noncomputable def sc2SingleClusterQp0 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (sc2SingleClusterQ0 n c ε - (n : ℝ) * α ^ (n - 1)) / a

noncomputable def sc2SingleClusterE1 (n : ℕ) (c ε : ℝ) : ℝ :=
  let a := 1 - ε
  let R := 1 - c * a * ε
  let α := R - a
  (-a) - (n : ℝ) * α

noncomputable def sc2SingleClusterMargin (n : ℕ) (c ε : ℝ) : ℝ :=
  (1 - (sc2SingleClusterQ0 n c ε) ^ 2) -
    |sc2SingleClusterQp0 n c ε + sc2SingleClusterE1 n c ε * sc2SingleClusterQ0 n c ε|

/-- If `singleClusterPoly (m + 1) (1 - ε) (1 - c (1 - ε) ε)` has all roots in the closed unit disk,
then `cohn_SC2_general` forces `0 ≤ sc2SingleClusterMargin (m + 1) c ε`. -/
theorem sc2SingleClusterMargin_nonneg_of_unit_disk {m : ℕ} (hm : 2 ≤ m) {c ε : ℝ}
    (_hε0 : 0 < ε) (hε1 : ε < 1)
    (hp : HasUnitDiskRoots (singleClusterPoly (m + 1) (1 - ε) (1 - c * (1 - ε) * ε)) (m + 1) (1 - ε)) :
    0 ≤ sc2SingleClusterMargin (m + 1) c ε := by
  set a : ℝ := 1 - ε
  set R : ℝ := 1 - c * a * ε
  set α : ℝ := R - a
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  obtain ⟨z, _, hp_fac, _, hz_norm, _, _, _⟩ := exists_roots_and_crit_tuples (by omega : 1 ≤ m) hp
  set Q : Polynomial ℂ := ∏ k : Fin m, (X - C (z k))
  set e₁ : ℂ := ∑ k : Fin m, z k
  set em1 : ℂ := ∑ k : Fin m, ∏ j ∈ Finset.univ.erase k, z j
  set em : ℂ := ∏ k : Fin m, z k
  have hp_eq : singleClusterPoly (m + 1) a R = (X - C (a : ℂ)) * Q := hp_fac
  -- 1. Evaluate `p(0)` to extract `Q(0)` and `e_m`:
  have hQ0 : Q.eval 0 = ((sc2SingleClusterQ0 (m + 1) c ε : ℝ) : ℂ) := by
    have hp0_l : (singleClusterPoly (m + 1) a R).eval 0 =
        ((α ^ (m + 1) - R ^ (m + 1) : ℝ) : ℂ) := by
      simp only [singleClusterPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add]
      push_cast [α]; rfl
    have hp0_r : ((X - C (a : ℂ)) * Q).eval 0 = -(a : ℂ) * Q.eval 0 := by
      simp [Polynomial.eval_mul, Polynomial.eval_sub]
    have hmul : -(a : ℂ) * Q.eval 0 = ((α ^ (m + 1) - R ^ (m + 1) : ℝ) : ℂ) := by
      rw [← hp0_r, ← hp_eq, hp0_l]
    have hq0_def : ((sc2SingleClusterQ0 (m + 1) c ε : ℝ) : ℂ) =
        (((R ^ (m + 1) - α ^ (m + 1)) / a : ℝ) : ℂ) := rfl
    rw [hq0_def]
    push_cast
    apply mul_left_cancel₀ (neg_ne_zero.mpr ha_ne)
    rw [hmul]
    push_cast
    field_simp [ha_ne]
    ring
  have hem_eq : em = ((-1 : ℂ) ^ m) * ((sc2SingleClusterQ0 (m + 1) c ε : ℝ) : ℂ) := by
    have hQ0_prod : Q.eval 0 = (-1 : ℂ) ^ m * em := by
      simp only [Q, em, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    rw [← hQ0, hQ0_prod, ← mul_assoc, hsign, one_mul]
  -- 2. Evaluate `p'(0)` to extract `Q'(0)` and `e_{m-1}`:
  have hp'_poly : (singleClusterPoly (m + 1) a R).derivative =
      C (((m + 1 : ℕ) : ℂ)) * (X + C (α : ℂ)) ^ m := by
    unfold singleClusterPoly
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
      add_zero, mul_one, Nat.add_one_sub_one, α]
  have hQp0 : Q.derivative.eval 0 = ((sc2SingleClusterQp0 (m + 1) c ε : ℝ) : ℂ) := by
    have hp'0_l : (singleClusterPoly (m + 1) a R).derivative.eval 0 =
        ((((m + 1 : ℕ) : ℝ) * α ^ m : ℝ) : ℂ) := by
      rw [hp'_poly]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, zero_add]
      push_cast; rfl
    have hp'0_r : ((X - C (a : ℂ)) * Q).derivative.eval 0 = Q.eval 0 - (a : ℂ) * Q.derivative.eval 0 := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub]
      ring
    have hmul : (a : ℂ) * Q.derivative.eval 0 =
        Q.eval 0 - ((((m + 1 : ℕ) : ℝ) * α ^ m : ℝ) : ℂ) := by
      have : Q.eval 0 - (a : ℂ) * Q.derivative.eval 0 =
          ((((m + 1 : ℕ) : ℝ) * α ^ m : ℝ) : ℂ) := by
        rw [← hp'0_r, ← hp_eq, hp'0_l]
      linear_combination -this
    rw [hQ0] at hmul
    apply mul_left_cancel₀ ha_ne
    rw [hmul]
    unfold sc2SingleClusterQp0
    dsimp only
    push_cast [α, R, a]
    have hne : (1 : ℂ) - (ε : ℂ) ≠ 0 := by simpa [a] using ha_ne
    field_simp [hne]
  have hem1_eq : em1 = ((-1 : ℂ) ^ (m - 1)) * ((sc2SingleClusterQp0 (m + 1) c ε : ℝ) : ℂ) := by
    have hQp0_prod : Q.derivative.eval 0 = (-1 : ℂ) ^ (m - 1) * em1 := by
      rw [derivative_prod_X_sub_C]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      simp_rw [Finset.prod_neg]
      have hcard : ∀ k : Fin m, (Finset.univ.erase k).card = m - 1 := fun k => by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      simp_rw [hcard, ← Finset.mul_sum]
      rfl
    have hsign : (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [← hQp0, hQp0_prod, ← mul_assoc, hsign, one_mul]
  -- 3. Extract `coeff m` of `p` to get `e_1`:
  have he1_eq : e₁ = ((sc2SingleClusterE1 (m + 1) c ε : ℝ) : ℂ) := by
    have hcoeff_l : (singleClusterPoly (m + 1) a R).coeff m = (((m + 1 : ℕ) : ℂ)) * (α : ℂ) := by
      unfold singleClusterPoly
      rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => by omega), sub_zero]
      rw [add_pow, Polynomial.finsetSum_coeff]
      have hterm : ∀ k ∈ Finset.range (m + 1 + 1),
          (X ^ k * C (α : ℂ) ^ (m + 1 - k) * ((m + 1).choose k : Polynomial ℂ)).coeff m =
            if k = m then (((m + 1 : ℕ) : ℂ)) * (α : ℂ) else 0 := by
        intro k _
        have hrew : X ^ k * C (α : ℂ) ^ (m + 1 - k) * ((m + 1).choose k : Polynomial ℂ) =
            C ((α : ℂ) ^ (m + 1 - k) * ((m + 1).choose k : ℂ)) * X ^ k := by
          simp only [← C_pow, ← C_eq_natCast, map_mul]; ring
        rw [hrew, Polynomial.coeff_C_mul_X_pow]
        by_cases hkm : k = m
        · subst hkm
          have hsub : k + 1 - k = 1 := by omega
          simp [hsub]; ring
        · simp [hkm, Ne.symm hkm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ m]
      simp [Finset.mem_range]
    have hcoeff_r : ((X - C (a : ℂ)) * Q).coeff m = -e₁ - (a : ℂ) := by
      have hQpred : Q.coeff (m - 1) = -e₁ := by
        have h := coeff_prod_X_sub_C_pred (s := Finset.univ) (r := z) (by simp; omega)
        simpa [Q, e₁] using h
      have hQlead : Q.coeff m = 1 := by
        have hmon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
        have hdeg : Q.natDegree = m := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
          simp
        rw [← hdeg]; exact hmon.leadingCoeff
      have hXm : (X * Q).coeff m = Q.coeff (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [Polynomial.coeff_X_mul]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hXm, hQpred, hQlead, mul_one]
    have hceq : -e₁ - (a : ℂ) = (((m + 1 : ℕ) : ℂ)) * (α : ℂ) := by
      rw [← hcoeff_r, ← hp_eq, hcoeff_l]
    dsimp only [α, R, a] at hceq
    unfold sc2SingleClusterE1
    dsimp only
    push_cast at hceq ⊢
    linear_combination -hceq
  -- 4. Apply `cohn_SC2_general`:
  have hsc2 := cohn_SC2_general z hz_norm
  have hnorm_em : ‖em‖ ^ 2 = (sc2SingleClusterQ0 (m + 1) c ε) ^ 2 := by
    rw [hem_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_lhs : ‖em1 - conj e₁ * em‖ =
      |sc2SingleClusterQp0 (m + 1) c ε + sc2SingleClusterE1 (m + 1) c ε * sc2SingleClusterQ0 (m + 1) c ε| := by
    rw [hem1_eq, he1_eq, hem_eq, Complex.conj_ofReal]
    have hpow : (-1 : ℂ) ^ m = -((-1 : ℂ) ^ (m - 1)) := by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ]
    rw [hpow]
    have hfac : (-1 : ℂ) ^ (m - 1) * ↑(sc2SingleClusterQp0 (m + 1) c ε) -
        ↑(sc2SingleClusterE1 (m + 1) c ε) * (-(-1 : ℂ) ^ (m - 1) * ↑(sc2SingleClusterQ0 (m + 1) c ε)) =
        (-1 : ℂ) ^ (m - 1) *
          ↑(sc2SingleClusterQp0 (m + 1) c ε + sc2SingleClusterE1 (m + 1) c ε * sc2SingleClusterQ0 (m + 1) c ε) := by
      push_cast; ring
    rw [hfac, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  unfold sc2SingleClusterMargin
  change 0 ≤ (1 - (sc2SingleClusterQ0 (m + 1) c ε) ^ 2) -
    |sc2SingleClusterQp0 (m + 1) c ε + sc2SingleClusterE1 (m + 1) c ε * sc2SingleClusterQ0 (m + 1) c ε|
  rw [← hnorm_em, ← hnorm_lhs]
  have hsc2' : ‖em1 - conj e₁ * em‖ ≤ 1 - ‖em‖ ^ 2 := hsc2
  linarith

private theorem hasDerivAt_one_sub_zero : HasDerivAt (fun ε : ℝ => 1 - ε) (-1) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
  convert h using 1 <;> norm_num

private theorem hasDerivAt_R_c_zero (c : ℝ) : HasDerivAt (fun ε : ℝ => 1 - c * (1 - ε) * ε) (-c) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => c * (1 - ε) * ε) c 0 := by
    have h := (hasDerivAt_one_sub_zero.const_mul c).fun_mul (hasDerivAt_id (0 : ℝ))
    convert h using 1 <;> simp
  have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
  convert h2 using 1
  ring

/-- Exact `HasDerivAt` of `sc2SingleClusterQ0 n c` at `ε = 0`:
value `1`, derivative `1 - n * c`. -/
theorem hasDerivAt_sc2SingleClusterQ0 {n : ℕ} (hn : 4 ≤ n) (c : ℝ) :
    HasDerivAt (sc2SingleClusterQ0 n c) (1 - (n : ℝ) * c) 0 := by
  have ha := hasDerivAt_one_sub_zero
  have hR := hasDerivAt_R_c_zero c
  have hRn : HasDerivAt (fun ε : ℝ => (1 - c * (1 - ε) * ε) ^ n) (-(n : ℝ) * c) 0 := by
    convert (hR.pow n) using 1
    simp only [mul_zero, sub_zero, one_pow, mul_one]; ring
  have hα : HasDerivAt (fun ε : ℝ => (1 - c * (1 - ε) * ε) - (1 - ε)) (1 - c) 0 := by
    convert (hR.fun_sub ha) using 1; ring
  have hαn : HasDerivAt (fun ε : ℝ => ((1 - c * (1 - ε) * ε) - (1 - ε)) ^ n) 0 0 := by
    convert (hα.pow n) using 1
    have hsub : (1 - c * (1 - (0 : ℝ)) * 0) - (1 - 0) = 0 := by ring
    rw [hsub, zero_pow (by omega : n - 1 ≠ 0)]
    ring
  have hnum : HasDerivAt (fun ε : ℝ => (1 - c * (1 - ε) * ε) ^ n - ((1 - c * (1 - ε) * ε) - (1 - ε)) ^ n)
      (-(n : ℝ) * c) 0 := by
    convert (hRn.fun_sub hαn) using 1; ring
  have hdiv := hnum.fun_div ha (by norm_num : (1 - (0 : ℝ)) ≠ 0)
  have hfn : sc2SingleClusterQ0 n c =
      (fun ε : ℝ => ((1 - c * (1 - ε) * ε) ^ n - ((1 - c * (1 - ε) * ε) - (1 - ε)) ^ n) / (1 - ε)) := rfl
  rw [hfn]
  convert hdiv using 1
  have hsub : (1 - c * (1 - (0 : ℝ)) * 0) - (1 - 0) = 0 := by ring
  rw [hsub, zero_pow (by omega : n ≠ 0)]
  simp only [mul_zero, sub_zero, one_pow]
  ring

/-- Exact `HasDerivAt` of `sc2SingleClusterQp0 n c` at `ε = 0`:
value `1`, derivative `2 - n * c`. -/
theorem hasDerivAt_sc2SingleClusterQp0 {n : ℕ} (hn : 4 ≤ n) (c : ℝ) :
    HasDerivAt (sc2SingleClusterQp0 n c) (2 - (n : ℝ) * c) 0 := by
  have ha := hasDerivAt_one_sub_zero
  have hR := hasDerivAt_R_c_zero c
  have hα : HasDerivAt (fun ε : ℝ => (1 - c * (1 - ε) * ε) - (1 - ε)) (1 - c) 0 := by
    convert (hR.fun_sub ha) using 1; ring
  have hαm : HasDerivAt (fun ε : ℝ => (n : ℝ) * ((1 - c * (1 - ε) * ε) - (1 - ε)) ^ (n - 1)) 0 0 := by
    convert ((hα.pow (n - 1)).const_mul (n : ℝ)) using 1
    have hsub : (1 - c * (1 - (0 : ℝ)) * 0) - (1 - 0) = 0 := by ring
    rw [hsub, zero_pow (by omega : n - 1 - 1 ≠ 0)]
    ring
  have hq0 := hasDerivAt_sc2SingleClusterQ0 hn c
  have hq0_val : sc2SingleClusterQ0 n c 0 = 1 := by
    unfold sc2SingleClusterQ0; dsimp only
    have hsub : (1 - c * (1 - (0 : ℝ)) * 0) - (1 - 0) = 0 := by ring
    rw [hsub, zero_pow (by omega : n ≠ 0)]; simp
  have hnum : HasDerivAt (fun ε : ℝ => sc2SingleClusterQ0 n c ε -
      (n : ℝ) * ((1 - c * (1 - ε) * ε) - (1 - ε)) ^ (n - 1)) (1 - (n : ℝ) * c) 0 := by
    convert (hq0.fun_sub hαm) using 1; ring
  have hdiv := hnum.fun_div ha (by norm_num : (1 - (0 : ℝ)) ≠ 0)
  have hfn : sc2SingleClusterQp0 n c =
      (fun ε : ℝ => (sc2SingleClusterQ0 n c ε - (n : ℝ) * ((1 - c * (1 - ε) * ε) - (1 - ε)) ^ (n - 1)) / (1 - ε)) := rfl
  rw [hfn]
  convert hdiv using 1
  have hsub : (1 - c * (1 - (0 : ℝ)) * 0) - (1 - 0) = 0 := by ring
  rw [hsub, zero_pow (by omega : n - 1 ≠ 0), hq0_val]
  ring

/-- `AS10` Theorem 4A(iii): exact right-derivative slope `(3 c - 1) * n` of the Cohn `SC2`
single-cluster margin for EVERY `n ≥ 4` and EVERY `c < 1 / 2`. -/
theorem sc2SingleClusterMargin_tendsto_slope {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc : c < 1 / 2) :
    Filter.Tendsto (fun ε : ℝ => sc2SingleClusterMargin n c ε / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 * c - 1) * (n : ℝ))) := by
  have hq0 := hasDerivAt_sc2SingleClusterQ0 hn c
  have hqp0 := hasDerivAt_sc2SingleClusterQp0 hn c
  have hq0_0 : sc2SingleClusterQ0 n c 0 = 1 := by
    unfold sc2SingleClusterQ0; dsimp only
    have hsub : (1 - c * (1 - (0 : ℝ)) * 0) - (1 - 0) = 0 := by ring
    rw [hsub, zero_pow (by omega : n ≠ 0)]; simp
  have hqp0_0 : sc2SingleClusterQp0 n c 0 = 1 := by
    unfold sc2SingleClusterQp0; dsimp only
    have hsub : (1 - c * (1 - (0 : ℝ)) * 0) - (1 - 0) = 0 := by ring
    rw [hsub, zero_pow (by omega : n - 1 ≠ 0), hq0_0]; norm_num
  have he1 : HasDerivAt (sc2SingleClusterE1 n c) (1 - (n : ℝ) * (1 - c)) 0 := by
    have ha := hasDerivAt_one_sub_zero
    have hR := hasDerivAt_R_c_zero c
    have hα : HasDerivAt (fun ε : ℝ => (1 - c * (1 - ε) * ε) - (1 - ε)) (1 - c) 0 := by
      convert (hR.fun_sub ha) using 1; ring
    have hfn : sc2SingleClusterE1 n c =
        (fun ε : ℝ => -(1 - ε) - (n : ℝ) * ((1 - c * (1 - ε) * ε) - (1 - ε))) := rfl
    rw [hfn]
    convert (ha.fun_neg.fun_sub (hα.const_mul (n : ℝ))) using 1; ring
  have he1_0 : sc2SingleClusterE1 n c 0 = -1 := by
    unfold sc2SingleClusterE1; dsimp only; ring
  set g : ℝ → ℝ := fun ε => -(sc2SingleClusterQp0 n c ε + sc2SingleClusterE1 n c ε * sc2SingleClusterQ0 n c ε)
  have hg : HasDerivAt g (((n : ℝ) - 2) - (n : ℝ) * c) 0 := by
    have hprod := he1.fun_mul hq0
    have hsum := hqp0.fun_add hprod
    convert hsum.fun_neg using 1
    rw [he1_0, hq0_0]; ring
  have hg_0 : g 0 = 0 := by simp [g, hqp0_0, he1_0, hq0_0]
  have hf1 : HasDerivAt (fun ε : ℝ => 1 - (sc2SingleClusterQ0 n c ε) ^ 2) (2 * (n : ℝ) * c - 2) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hq0.pow 2)) using 1
    rw [hq0_0]; ring
  have hfg : HasDerivAt (fun ε : ℝ => (1 - (sc2SingleClusterQ0 n c ε) ^ 2) - g ε)
      ((3 * c - 1) * (n : ℝ)) 0 := by
    convert (hf1.fun_sub hg) using 1; ring
  have hfg_0 : (1 - (sc2SingleClusterQ0 n c 0) ^ 2) - g 0 = 0 := by
    rw [hq0_0, hg_0]; ring
  have hslope_fg : Filter.Tendsto
      (fun ε : ℝ => ((1 - (sc2SingleClusterQ0 n c ε) ^ 2) - g ε) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 * c - 1) * (n : ℝ))) := by
    have h := hfg.tendsto_slope_zero_right
    simpa [hfg_0, smul_eq_mul, div_eq_inv_mul] using h
  have hg_pos_slope : 0 < ((n : ℝ) - 2) - (n : ℝ) * c := by
    have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hg_slope := hg.tendsto_slope_zero_right
  have hg_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < g ε := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε⁻¹ • (g (0 + ε) - g 0) :=
      hg_slope.eventually (Ioi_mem_nhds hg_pos_slope)
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε hpos
    rw [zero_add, hg_0, sub_zero, smul_eq_mul] at hε
    have hpos' : (0 : ℝ) < ε := hpos
    nlinarith [inv_pos.mpr hpos']
  refine hslope_fg.congr' ?_
  filter_upwards [hg_ev] with ε hε
  unfold sc2SingleClusterMargin
  have habs : |sc2SingleClusterQp0 n c ε + sc2SingleClusterE1 n c ε * sc2SingleClusterQ0 n c ε| = g ε := by
    have : sc2SingleClusterQp0 n c ε + sc2SingleClusterE1 n c ε * sc2SingleClusterQ0 n c ε = -g ε := by
      simp [g]
    rw [this, abs_neg, abs_of_pos hε]
  rw [habs]

/-- `AS10` Theorem 4A(iii) elimination below `1/3`: for EVERY `n ≥ 4` and EVERY `c < 1 / 3`,
there exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀)`, `singleClusterPoly n (1 - ε) R`
CANNOT have all roots in the closed unit disk (eliminated by Cohn's `SC2`). -/
theorem sc2_single_cluster_eliminates_below_one_third {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc : c < 1 / 3) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ¬ HasUnitDiskRoots (singleClusterPoly n (1 - ε) (1 - c * (1 - ε) * ε)) n (1 - ε) := by
  have htend := sc2SingleClusterMargin_tendsto_slope hn (by linarith : c < 1 / 2)
  have hneg : (3 * c - 1) * (n : ℝ) < 0 := by
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), sc2SingleClusterMargin n c ε / ε < 0 :=
    htend.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun ε hε hp => ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hmarg_neg : sc2SingleClusterMargin n c ε < 0 := by
    have hdiv := hδ hε_dist hε_pos
    have := (div_lt_iff₀ hε_pos).mp hdiv
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmarg_nn := sc2SingleClusterMargin_nonneg_of_unit_disk (by omega : 2 ≤ m) hε_pos hε_lt1 hp
  linarith

/-- `AS10` Theorem 4A(iii) sharpness above `1/3`: for EVERY `n ≥ 4` and `c ∈ (1/3, 1/2)`,
the Cohn `SC2` single-cluster margin is strictly positive for all sufficiently small `ε > 0`. -/
theorem sc2_single_cluster_feasible_above_one_third {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc1 : 1 / 3 < c) (hc2 : c < 1 / 2) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, 0 < sc2SingleClusterMargin n c ε := by
  have htend := sc2SingleClusterMargin_tendsto_slope hn hc2
  have hpos : 0 < (3 * c - 1) * (n : ℝ) := by
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < sc2SingleClusterMargin n c ε / ε :=
    htend.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun ε hε => ?_⟩
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2
  have hdiv := hδ hε_dist hε.1
  have := (lt_div_iff₀ hε.1).mp hdiv
  linarith

/-! ## `AS10` Theorem 4B: All-`n` Doubled `[0, 1/n]` & Logarithmic `[0, ⌊log_3(n/2)⌋/(2n)]` Windows -/

/-- Exact quadratic bound `c_2 ≥ 1/2` on the full interval `[0, 1]`. -/
theorem quadratic_sendov_gap_half : IsValidSendovGapConst 2 (1 / 2) := by
  intro p a hp
  have ha0 : 0 ≤ a := hp.2.2.2.1
  have ha1 : a ≤ 1 := hp.2.2.2.2.1
  obtain ⟨z, _, hp_fac, _, hz_norm, _, _, _⟩ := exists_roots_and_crit_tuples (by omega : 1 ≤ 1) hp
  set z₀ : ℂ := z 0
  have hp_eq : p = (X - C (a : ℂ)) * (X - C z₀) := by simpa [z₀] using hp_fac
  have hp'_eq : p.derivative = C (2 : ℂ) * X - C ((a : ℂ) + z₀) := by
    rw [hp_eq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, Polynomial.derivative_X_sub_C]
    simp only [one_mul, mul_one, map_add, map_ofNat]; ring
  set ζ : ℂ := ((a : ℂ) + z₀) / 2
  refine ⟨ζ, ?_, ?_⟩
  · rw [Polynomial.IsRoot, hp'_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ζ]
    ring
  · have hdiff : ζ - (a : ℂ) = (z₀ - (a : ℂ)) / 2 := by simp only [ζ]; ring
    rw [hdiff, norm_div, Complex.norm_ofNat]
    have htri : ‖z₀ - (a : ℂ)‖ ≤ ‖z₀‖ + ‖(a : ℂ)‖ := norm_sub_le z₀ (a : ℂ)
    have hnorma : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]
    have h1 : ‖z₀ - (a : ℂ)‖ / 2 ≤ (1 + a) / 2 := by linarith [hz_norm 0]
    have h2 : (1 + a) / 2 ≤ 1 - (1 / 2 : ℝ) * a * (1 - a) := by nlinarith [sq_nonneg (1 - a)]
    linarith

/-- Integer polynomial encoding `2^(m + 1) * ((m + 1) R^m (1 - a^2) - ((a R + (1 - a^2))^(m + 1) - (a R)^(m + 1)))`
at `R = 1 - (1/2) a (1 - a)`. -/
def zCenterMarginPoly (m : ℕ) : List ℤ :=
  let twoR : List ℤ := [2, -1, 1]
  let aTwoR : List ℤ := [0, 2, -1, 1]
  let twoOneMa2 : List ℤ := [2, 0, -2]
  let lhs := zPolyScale ((m + 1 : ℕ) : ℤ) (zPolyMul (zPolyPow twoR m) twoOneMa2)
  let rhs := zPolySub (zPolyPow (zPolyAdd aTwoR twoOneMa2) (m + 1)) (zPolyPow aTwoR (m + 1))
  zPolySub lhs rhs

theorem zCenterMarginPoly_eval (m : ℕ) (a : ℝ) :
    let R : ℝ := 1 - (1 / 2 : ℝ) * a * (1 - a)
    zPolyEval (zCenterMarginPoly m) a =
      2 ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * R ^ m * (1 - a ^ 2) -
        ((a * R + (1 - a ^ 2)) ^ (m + 1) - (a * R) ^ (m + 1))) := by
  dsimp only [zCenterMarginPoly]
  rw [zPolyEval_sub, zPolyEval_scale, zPolyEval_mul, zPolyEval_pow, zPolyEval_sub,
    zPolyEval_pow, zPolyEval_add, zPolyEval_pow]
  have h1 : zPolyEval [2, -1, 1] a = 2 * (1 - (1 / 2 : ℝ) * a * (1 - a)) := by
    simp [zPolyEval]; ring
  have h2 : zPolyEval [0, 2, -1, 1] a = 2 * (a * (1 - (1 / 2 : ℝ) * a * (1 - a))) := by
    simp [zPolyEval]; ring
  have h3 : zPolyEval [2, 0, -2] a = 2 * (1 - a ^ 2) := by
    simp [zPolyEval]; ring
  rw [h1, h2, h3, mul_pow, ← mul_add, mul_pow, mul_pow]
  push_cast
  ring

theorem zCenterMarginPoly_cert_3 : zBernsteinPosOn (zCenterMarginPoly 2) 0 1 3 = true := by
  decide

theorem zCenterMarginPoly_cert_4 : zBernsteinPosOn (zCenterMarginPoly 3) 0 1 4 = true := by
  decide

/-- Elementary binomial-factorial bound: `(n.choose j : ℝ) / n^j ≤ 1 / j!`. -/
theorem choose_div_pow_le_inv_factorial (n j : ℕ) (hn : 1 ≤ n) :
    (n.choose j : ℝ) / (n : ℝ) ^ j ≤ 1 / (j.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  rw [div_le_div_iff₀ (pow_pos hn_pos j) hfac_pos, one_mul]
  have hnat : n.choose j * j.factorial ≤ n ^ j := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n j
  exact_mod_cast hnat

/-- Elementary factorial lower bound: `2^(j - 1) ≤ j!` for all `j ≥ 1`. -/
theorem two_pow_pred_le_factorial : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hfac : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    have hle : 2 * 2 ^ k ≤ (k + 2) * (k + 1).factorial :=
      Nat.mul_le_mul (by omega) ih
    simpa [hstep, hfac] using hle

/-- Elementary factorial lower bound: `24 * 5^(j - 4) ≤ j!` for all `j ≥ 4`. -/
theorem factorial_ge_24_mul_five_pow : ∀ j : ℕ, 4 ≤ j → 24 * 5 ^ (j - 4) ≤ j.factorial
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := factorial_ge_24_mul_five_pow (k + 4) (by omega)
    have hpow : 24 * 5 ^ (k + 1) = 5 * (24 * 5 ^ k) := by ring
    have hfac : (k + 5).factorial = (k + 5) * (k + 4).factorial := Nat.factorial_succ (k + 4)
    have hle : 5 * (24 * 5 ^ k) ≤ (k + 5) * (k + 4).factorial :=
      Nat.mul_le_mul (by omega) ih
    simpa [hpow, hfac] using hle

/-- Zero-transcendental upper bound `(1 + 1 / n)^n < 3` for all `n ≥ 1`. -/
theorem one_add_inv_pow_lt_three {n : ℕ} (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  rw [add_comm, add_pow]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (1 / (n : ℝ)) ^ j * 1 ^ (n - j) * (n.choose j : ℝ) ≤ 1 / (j.factorial : ℝ) := by
    intro j _
    rw [one_pow, mul_one, one_div, inv_pow, ← div_eq_inv_mul]
    exact choose_div_pow_le_inv_factorial n j hn
  have h1 : ∑ j ∈ Finset.range (n + 1), (1 / (n : ℝ)) ^ j * 1 ^ (n - j) * (n.choose j : ℝ) ≤
      ∑ j ∈ Finset.range (n + 1), (1 / (j.factorial : ℝ)) := Finset.sum_le_sum hterm
  have hsplit : ∑ j ∈ Finset.range (n + 1), (1 / (j.factorial : ℝ)) =
      2 + ∑ r ∈ Finset.range (n - 1), (1 / ((r + 2).factorial : ℝ)) := by
    have hdecomp : n + 1 = 2 + (n - 1) := by omega
    rw [hdecomp, Finset.sum_range_add]
    have h2 : ∑ j ∈ Finset.range 2, (1 / (j.factorial : ℝ)) = 2 := by
      simp [Finset.sum_range_succ]; norm_num
    rw [h2]
    congr 1; apply Finset.sum_congr rfl; intro r _; rw [add_comm 2 r]
  have htail : ∑ r ∈ Finset.range (n - 1), (1 / ((r + 2).factorial : ℝ)) < 1 := by
    have hle : ∑ r ∈ Finset.range (n - 1), (1 / ((r + 2).factorial : ℝ)) ≤
        ∑ r ∈ Finset.range (n - 1), ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hfac : (2 ^ (r + 1) : ℝ) ≤ ((r + 2).factorial : ℝ) := by
        exact_mod_cast two_pow_pred_le_factorial (r + 2) (by omega)
      have hpos : (0 : ℝ) < (2 ^ (r + 1) : ℝ) := by positivity
      calc 1 / ((r + 2).factorial : ℝ) ≤ 1 / (2 ^ (r + 1) : ℝ) :=
            one_div_le_one_div_of_le hpos hfac
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by rw [pow_succ', one_div, mul_inv, ← inv_pow]; ring
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)] at hle
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n - 1) := by positivity
    have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (n - 1) - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ (n - 1) := by
      ring
    linarith
  linarith

/-- Zero-transcendental upper bound `(1 + 5 / (3 n))^n ≤ 6881 / 1296` for all `n ≥ 6`. -/
theorem pow_one_add_five_over_three_n_le {n : ℕ} (hn : 6 ≤ n) :
    (1 + 5 / (3 * (n : ℝ))) ^ n ≤ 6881 / 1296 := by
  rw [add_comm, add_pow]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (5 / (3 * (n : ℝ))) ^ j * 1 ^ (n - j) * (n.choose j : ℝ) ≤ (5 / 3 : ℝ) ^ j / (j.factorial : ℝ) := by
    intro j _
    rw [one_pow, mul_one]
    have hsplit : (5 / (3 * (n : ℝ))) ^ j * (n.choose j : ℝ) =
        (5 / 3 : ℝ) ^ j * ((n.choose j : ℝ) / (n : ℝ) ^ j) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_pow, mul_pow, div_pow]; field_simp [hn_ne]
    rw [hsplit]
    have hle := choose_div_pow_le_inv_factorial n j (by omega)
    calc (5 / 3 : ℝ) ^ j * ((n.choose j : ℝ) / (n : ℝ) ^ j)
        ≤ (5 / 3 : ℝ) ^ j * (1 / (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (5 / 3 : ℝ) ^ j / (j.factorial : ℝ) := by ring
  have h1 : ∑ j ∈ Finset.range (n + 1), (5 / (3 * (n : ℝ))) ^ j * 1 ^ (n - j) * (n.choose j : ℝ) ≤
      ∑ j ∈ Finset.range (n + 1), ((5 / 3 : ℝ) ^ j / (j.factorial : ℝ)) := Finset.sum_le_sum hterm
  have hsplit : ∑ j ∈ Finset.range (n + 1), ((5 / 3 : ℝ) ^ j / (j.factorial : ℝ)) =
      (6256 / 1296 : ℝ) + ∑ r ∈ Finset.range (n - 3), ((5 / 3 : ℝ) ^ (r + 4) / ((r + 4).factorial : ℝ)) := by
    have hdecomp : n + 1 = 4 + (n - 3) := by omega
    rw [hdecomp, Finset.sum_range_add]
    have h4 : ∑ j ∈ Finset.range 4, ((5 / 3 : ℝ) ^ j / (j.factorial : ℝ)) = 6256 / 1296 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    rw [h4]
    congr 1; apply Finset.sum_congr rfl; intro r _; rw [add_comm 4 r]
  have htail : ∑ r ∈ Finset.range (n - 3), ((5 / 3 : ℝ) ^ (r + 4) / ((r + 4).factorial : ℝ)) ≤
      625 / 1296 := by
    have hle : ∑ r ∈ Finset.range (n - 3), ((5 / 3 : ℝ) ^ (r + 4) / ((r + 4).factorial : ℝ)) ≤
        ∑ r ∈ Finset.range (n - 3), (((5 / 3 : ℝ) ^ 4 / 24) * (1 / 3 : ℝ) ^ r) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hfac : (24 * 5 ^ r : ℝ) ≤ ((r + 4).factorial : ℝ) := by
        exact_mod_cast factorial_ge_24_mul_five_pow (r + 4) (by omega)
      have hpos : (0 : ℝ) < (24 * 5 ^ r : ℝ) := by positivity
      calc (5 / 3 : ℝ) ^ (r + 4) / ((r + 4).factorial : ℝ)
          ≤ (5 / 3 : ℝ) ^ (r + 4) / (24 * 5 ^ r : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hpos hfac
        _ = ((5 / 3 : ℝ) ^ 4 / 24) * (1 / 3 : ℝ) ^ r := by
            rw [pow_add, div_pow, div_pow, div_pow, one_pow]
            have h5ne : (5 : ℝ) ^ r ≠ 0 := by positivity
            field_simp [h5ne]
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)] at hle
    have hpow_nn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (n - 3) := by positivity
    have hsimp : (5 / 3 : ℝ) ^ 4 / 24 * (((1 / 3 : ℝ) ^ (n - 3) - 1) / (1 / 3 - 1)) =
        (625 / 1296 : ℝ) * (1 - (1 / 3 : ℝ) ^ (n - 3)) := by ring
    linarith
  linarith

/-- `AS10` Theorem 4B(i): Doubled all-degree center window!
For EVERY `n ≥ 2` and EVERY `a ∈ [0, 1 / n]`, every monic degree-`n` polynomial with roots
in the closed unit disk and root `a` has a critical point within `1 - (1/2) a (1 - a)` of `a`. -/
theorem center_window_inv_n {n : ℕ} (hn : 2 ≤ n) {p : Polynomial ℂ} {a : ℝ}
    (hp : HasUnitDiskRoots p n a) (ha_hi : a ≤ 1 / (n : ℝ)) :
    SatisfiesSendovGap p a (1 - (1 / 2 : ℝ) * a * (1 - a)) := by
  have ha0 : 0 ≤ a := hp.2.2.2.1
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · simpa using satisfiesSendovGap_zero hp
  by_cases hn2 : n = 2
  · subst hn2; exact quadratic_sendov_gap_half p a hp
  have hn3 : 3 ≤ n := by omega
  have ha1 : a < 1 := by
    have : 1 / (n : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : 1 < n)
    linarith
  set R : ℝ := 1 - (1 / 2 : ℝ) * a * (1 - a)
  have hR_pos : 0 < R := by dsimp only [R]; nlinarith
  have hR_lt1 : R < 1 := by dsimp only [R]; nlinarith
  by_contra hno
  simp only [SatisfiesSendovGap, not_exists, not_and, not_le] at hno
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, _, _⟩ := exists_roots_and_crit_tuples (by omega : 1 ≤ m) hp
  have hd : ∀ j : Fin m, R ≤ ‖w j - (a : ℂ)‖ := by
    intro j
    have hw_root : p.derivative.IsRoot (w j) := by
      rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    exact (hno (w j) hw_root).le
  have hsc := polar_channel_scalar_bound (by omega : 1 ≤ m) ha0' ha1 hR_pos hp_fac hp'_fac hz_norm hd
  by_cases hm2 : m = 2
  · subst hm2
    have hpos := zPolyEval_pos_of_zBernsteinPosOn (zCenterMarginPoly 2) 0 1 3 (by decide) (by decide)
      zCenterMarginPoly_cert_3 (by norm_num; exact ha0) (by norm_num at ha_hi ⊢; exact ha_hi)
    rw [zCenterMarginPoly_eval] at hpos
    dsimp only [R] at hsc
    have h8 : (0 : ℝ) < (2 : ℝ) ^ (2 + 1) := by norm_num
    nlinarith
  by_cases hm3 : m = 3
  · subst hm3
    have hpos := zPolyEval_pos_of_zBernsteinPosOn (zCenterMarginPoly 3) 0 1 4 (by decide) (by decide)
      zCenterMarginPoly_cert_4 (by norm_num; exact ha0) (by norm_num at ha_hi ⊢; exact ha_hi)
    rw [zCenterMarginPoly_eval] at hpos
    dsimp only [R] at hsc
    have h16 : (0 : ℝ) < (2 : ℝ) ^ (3 + 1) := by norm_num
    nlinarith
  -- General case `m + 1 ≥ 5`: divide `hsc` by `R^(m + 1) > 0`:
  have hm4 : 4 ≤ m := by omega
  have hdiv_sc : ((m + 1 : ℕ) : ℝ) * (1 - a ^ 2) / R < ((a * R + (1 - a ^ 2)) / R) ^ (m + 1) := by
    have haR_pos : 0 < (a * R) ^ (m + 1) := pow_pos (mul_pos ha0' hR_pos) (m + 1)
    have hstrict : ((m + 1 : ℕ) : ℝ) * R ^ m * (1 - a ^ 2) < (a * R + (1 - a ^ 2)) ^ (m + 1) := by
      linarith
    have hRm1_pos : 0 < R ^ (m + 1) := pow_pos hR_pos (m + 1)
    rw [div_pow, lt_div_iff₀ hRm1_pos]
    have hlhs : ((m + 1 : ℕ) : ℝ) * (1 - a ^ 2) / R * R ^ (m + 1) =
        ((m + 1 : ℕ) : ℝ) * R ^ m * (1 - a ^ 2) := by
      rw [pow_succ]; field_simp [hR_pos.ne']; ring
    linarith
  set N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hR_lb : (2 * N - 1) / (2 * N) < R := by
    have h1 : a * (1 - a) < a := by nlinarith
    have h2 : a * (1 - a) < 1 / N := lt_of_lt_of_le h1 ha_hi
    have h3 : a * (1 - a) * N < 1 := (lt_div_iff₀ hN_pos).mp h2
    dsimp only [R]
    rw [div_lt_iff₀ (by linarith : 0 < 2 * N)]
    nlinarith
  have hnum_ub : a * R + (1 - a ^ 2) < 1 + 1 / N := by
    have h1 : a * (R - a) < a := by nlinarith
    have h2 : a * R + (1 - a ^ 2) = 1 + a * (R - a) := by ring
    linarith
  have hbase_nn : 0 ≤ (a * R + (1 - a ^ 2)) / R := by
    have : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  have hratio_ub : (a * R + (1 - a ^ 2)) / R < 1 + 3 / (2 * N - 1) := by
    have h2N1 : 0 < 2 * N - 1 := by
      have : (5 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 5 ≤ m + 1)
      linarith
    have h1 : (a * R + (1 - a ^ 2)) / R < (1 + 1 / N) / ((2 * N - 1) / (2 * N)) :=
      lt_trans (div_lt_div_of_pos_right hnum_ub hR_pos)
        (div_lt_div_of_pos_left (by positivity) (div_pos h2N1 (by linarith)) hR_lb)
    have h2 : (1 + 1 / N) / ((2 * N - 1) / (2 * N)) = 1 + 3 / (2 * N - 1) := by
      have h2N1_ne : 2 * N - 1 ≠ 0 := h2N1.ne'
      have hN_ne : N ≠ 0 := hN_pos.ne'
      have h2N_ne : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN_ne
      rw [div_eq_iff (div_ne_zero h2N1_ne h2N_ne)]
      apply mul_right_cancel₀ h2N_ne
      rw [mul_assoc, div_mul_cancel₀ _ h2N_ne]
      have hL : (1 + 1 / N) * (2 * N) = 2 * N + 2 := by
        rw [add_mul, one_mul, one_div, inv_mul_eq_div, mul_div_cancel_right₀ _ hN_ne]
      have hR : (1 + 3 / (2 * N - 1)) * (2 * N - 1) = 2 * N + 2 := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ h2N1_ne]; ring
      rw [hL, hR]
    linarith
  have hden_lb : N - 1 / N < N * (1 - a ^ 2) / R := by
    have ha2_le : a ^ 2 ≤ (1 / N) ^ 2 := by nlinarith
    have h1 : N - 1 / N ≤ N * (1 - a ^ 2) := by
      have hNne : N ≠ 0 := hN_pos.ne'
      have h2 : N * (1 - (1 / N) ^ 2) = N - 1 / N := by field_simp [hNne]
      nlinarith
    have hpos_num : 0 < N * (1 - a ^ 2) := mul_pos hN_pos (by nlinarith)
    have h2 : N * (1 - a ^ 2) < N * (1 - a ^ 2) / R := by
      rw [lt_div_iff₀ hR_pos]; nlinarith
    linarith
  by_cases hm4eq : m = 4
  · subst hm4eq
    have hN5 : N = 5 := by dsimp only [N]; norm_num
    rw [hN5] at hratio_ub hden_lb
    have h43 : (a * R + (1 - a ^ 2)) / R < 4 / 3 := by linarith
    have hpow : ((a * R + (1 - a ^ 2)) / R) ^ 5 < (4 / 3 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ h43 hbase_nn (by omega)
    have hnum : (4 / 3 : ℝ) ^ 5 < 5 - 1 / 5 := by norm_num
    change N * (1 - a ^ 2) / R < _ at hdiv_sc
    rw [hN5] at hdiv_sc
    linarith
  · have hm5 : 6 ≤ m + 1 := by omega
    have hN6 : (6 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hm5
    have h53 : 1 + 3 / (2 * N - 1) < 1 + 5 / (3 * N) := by
      have h2N1 : 0 < 2 * N - 1 := by linarith
      have h3N : 0 < 3 * N := by linarith
      rw [add_lt_add_iff_left, div_lt_div_iff₀ h2N1 h3N]
      linarith
    have hpow_lt : ((a * R + (1 - a ^ 2)) / R) ^ (m + 1) < (1 + 5 / (3 * N)) ^ (m + 1) :=
      pow_lt_pow_left₀ (lt_trans hratio_ub h53) hbase_nn (by omega)
    have hcap := pow_one_add_five_over_three_n_le hm5
    have hN_lb : (35 / 6 : ℝ) ≤ N - 1 / N := by
      have : 1 / N ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hN6
      linarith
    have hgap : (6881 / 1296 : ℝ) < 35 / 6 := by norm_num
    change N * (1 - a ^ 2) / R < _ at hdiv_sc
    linarith

/-- Elementary inequality `k ≤ 3 ^ (k - 1)` for all `k ≥ 1`. -/
theorem le_three_pow_pred : ∀ k : ℕ, 1 ≤ k → k ≤ 3 ^ (k - 1)
  | 0, h => by omega
  | 1, _ => by decide
  | j + 2, _ => by
    have ih := le_three_pow_pred (j + 1) (by omega)
    have hsub1 : j + 1 - 1 = j := by omega
    have hsub2 : j + 2 - 1 = j + 1 := by omega
    rw [hsub1] at ih
    rw [hsub2]
    have hpow : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
    omega

/-- `AS10` Theorem 4B(ii): Logarithmic all-degree center window `[0, k / (2 n)]` with `c = 1/2`
whenever `n ≥ 6`, `k ≥ 1`, and `2 * 3^k ≤ n` (zero transcendentals, via Bernoulli's inequality). -/
theorem center_window_log {n k : ℕ} (hn : 6 ≤ n) (hk : 1 ≤ k) (h3k : 2 * 3 ^ k ≤ n)
    {p : Polynomial ℂ} {a : ℝ} (hp : HasUnitDiskRoots p n a)
    (ha_hi : a ≤ (k : ℝ) / (2 * (n : ℝ))) :
    SatisfiesSendovGap p a (1 - (1 / 2 : ℝ) * a * (1 - a)) := by
  have ha0 : 0 ≤ a := hp.2.2.2.1
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · simpa using satisfiesSendovGap_zero hp
  have hN_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3k_real : (2 : ℝ) * (3 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h3k
  have hk_le : 6 * k ≤ n := by
    have h1 := le_three_pow_pred k hk
    have h2 : 3 ^ k = 3 * 3 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ j => simp [pow_succ']
    omega
  have ha_lt_sixth : a < 1 / 6 := by
    have hk_le_r : 6 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
    have h1 : (k : ℝ) / (2 * (n : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have ha1 : a < 1 := by linarith
  set R : ℝ := 1 - (1 / 2 : ℝ) * a * (1 - a)
  have hR_pos : 0 < R := by dsimp only [R]; nlinarith
  have hR_lt1 : R < 1 := by dsimp only [R]; nlinarith
  by_contra hno
  simp only [SatisfiesSendovGap, not_exists, not_and, not_le] at hno
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, w, hp_fac, hp'_fac, hz_norm, _, _, _⟩ := exists_roots_and_crit_tuples (by omega : 1 ≤ m) hp
  have hd : ∀ j : Fin m, R ≤ ‖w j - (a : ℂ)‖ := by
    intro j
    have hw_root : p.derivative.IsRoot (w j) := by
      rw [Polynomial.IsRoot, hp'_fac, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
    exact (hno (w j) hw_root).le
  have hsc := polar_channel_scalar_bound (by omega : 1 ≤ m) ha0' ha1 hR_pos hp_fac hp'_fac hz_norm hd
  have hdiv_sc : ((m + 1 : ℕ) : ℝ) * (1 - a ^ 2) / R < ((a * R + (1 - a ^ 2)) / R) ^ (m + 1) := by
    have haR_pos : 0 < (a * R) ^ (m + 1) := pow_pos (mul_pos ha0' hR_pos) (m + 1)
    have hstrict : ((m + 1 : ℕ) : ℝ) * R ^ m * (1 - a ^ 2) < (a * R + (1 - a ^ 2)) ^ (m + 1) := by
      linarith
    have hRm1_pos : 0 < R ^ (m + 1) := pow_pos hR_pos (m + 1)
    rw [div_pow, lt_div_iff₀ hRm1_pos]
    have hlhs : ((m + 1 : ℕ) : ℝ) * (1 - a ^ 2) / R * R ^ (m + 1) =
        ((m + 1 : ℕ) : ℝ) * R ^ m * (1 - a ^ 2) := by
      rw [pow_succ]; field_simp [hR_pos.ne']; ring
    linarith
  have hratio_lt : (a * R + (1 - a ^ 2)) / R < 1 + 2 * a := by
    rw [div_lt_iff₀ hR_pos]
    have h1 : 1 - a / 2 < R := by dsimp only [R]; nlinarith
    have h2 : a * R + (1 - a ^ 2) < 1 + a := by nlinarith
    have h3 : 1 + a < (1 + 2 * a) * (1 - a / 2) := by nlinarith
    nlinarith
  have h2a_le : 1 + 2 * a ≤ 1 + (k : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    have : 2 * a ≤ (k : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ha_hi (by norm_num : (0 : ℝ) ≤ 2)
      have h2 : 2 * ((k : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) = (k : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        field_simp [hN_pos.ne']
      linarith
    linarith
  have hbern : 1 + (k : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ k := by
    have h := one_add_mul_le_pow (a := 1 / ((m + 1 : ℕ) : ℝ))
      (by linarith [div_pos one_pos hN_pos]) k
    have heq : (k : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = (k : ℝ) / ((m + 1 : ℕ) : ℝ) := by ring
    linarith
  have hbase_nn : 0 ≤ (a * R + (1 - a ^ 2)) / R := by
    have : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  have hpow_lt : ((a * R + (1 - a ^ 2)) / R) ^ (m + 1) < (3 : ℝ) ^ k := by
    calc ((a * R + (1 - a ^ 2)) / R) ^ (m + 1)
        < ((1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ k) ^ (m + 1) :=
          pow_lt_pow_left₀ (lt_of_lt_of_le hratio_lt (h2a_le.trans hbern)) hbase_nn (by omega)
      _ = ((1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ < (3 : ℝ) ^ k :=
          pow_lt_pow_left₀ (one_add_inv_pow_lt_three (by omega)) (by positivity) (by omega)
  have h3k_half : (3 : ℝ) ^ k ≤ ((m + 1 : ℕ) : ℝ) / 2 := by linarith
  have hden_gt : ((m + 1 : ℕ) : ℝ) / 2 < ((m + 1 : ℕ) : ℝ) * (1 - a ^ 2) / R := by
    have h1 : (35 / 36 : ℝ) < 1 - a ^ 2 := by nlinarith
    have h2 : ((m + 1 : ℕ) : ℝ) / 2 < ((m + 1 : ℕ) : ℝ) * (1 - a ^ 2) := by nlinarith
    rw [lt_div_iff₀ hR_pos]; nlinarith
  linarith

/-- Concrete `Nat.log 3 (n / 2)` corollary of `AS10` Theorem 4B(ii):
for ALL `n ≥ 6`, `a ∈ [0, ⌊log_3(n/2)⌋ / (2 n)]` satisfies `r_n(a) ≤ 1 - (1/2) a (1 - a)`. -/
theorem center_window_nat_log {n : ℕ} (hn : 6 ≤ n) {p : Polynomial ℂ} {a : ℝ}
    (hp : HasUnitDiskRoots p n a)
    (ha_hi : a ≤ (Nat.log 3 (n / 2) : ℝ) / (2 * (n : ℝ))) :
    SatisfiesSendovGap p a (1 - (1 / 2 : ℝ) * a * (1 - a)) := by
  have hk : 1 ≤ Nat.log 3 (n / 2) := by
    have h1 : 1 = Nat.log 3 3 := by decide
    rw [h1]; exact Nat.log_mono_right (by omega)
  have h3k : 2 * 3 ^ Nat.log 3 (n / 2) ≤ n := by
    have hpow := Nat.pow_log_le_self 3 (by omega : n / 2 ≠ 0)
    omega
  exact center_window_log hn hk h3k hp ha_hi

/-! ## `AS10` Theorem 4C: Exact `1 / n` Boundary Cap of Borcea 2-Variance for All `n ≥ 3` -/

/-- Complex unit-circle root of `z^2 + a z + 1 = 0` (`a ∈ (0, 1)`). -/
noncomputable def borceaOddOmega (a : ℝ) : ℂ :=
  ⟨-a / ((2 : ℕ) : ℝ), Real.sqrt (((4 : ℕ) : ℝ) - a ^ 2) / ((2 : ℕ) : ℝ)⟩

/-- Complex unit-circle root of `z^2 - (1 - a) z + 1 = 0` (`a ∈ (0, 1)`). -/
noncomputable def borceaEvenOmega (a : ℝ) : ℂ :=
  ⟨(1 - a) / ((2 : ℕ) : ℝ), Real.sqrt (((4 : ℕ) : ℝ) - (1 - a) ^ 2) / ((2 : ℕ) : ℝ)⟩

theorem norm_borceaOddOmega {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖borceaOddOmega a‖ = 1 := by
  have h4 : 0 ≤ 4 - a ^ 2 := by nlinarith
  have hsq : ‖borceaOddOmega a‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [borceaOddOmega]
    have hs : Real.sqrt (4 - a ^ 2) * Real.sqrt (4 - a ^ 2) = 4 - a ^ 2 := Real.mul_self_sqrt h4
    nlinarith
  nlinarith [norm_nonneg (borceaOddOmega a)]

theorem norm_borceaEvenOmega {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖borceaEvenOmega a‖ = 1 := by
  have h4 : 0 ≤ 4 - (1 - a) ^ 2 := by nlinarith
  have hsq : ‖borceaEvenOmega a‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [borceaEvenOmega]
    have hs : Real.sqrt (4 - (1 - a) ^ 2) * Real.sqrt (4 - (1 - a) ^ 2) = 4 - (1 - a) ^ 2 :=
      Real.mul_self_sqrt h4
    nlinarith
  nlinarith [norm_nonneg (borceaEvenOmega a)]

/-- Explicit root tuple of `P_{n, a}(z)` (`AS10` Theorem 4C) for all `n ≥ 3` and `a ∈ [0, 1]`:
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

/-- Explicit monic polynomial `P_{n, a}(z)` whose roots are `borceaCapRoots n a`. -/
noncomputable def borceaCapPoly (n : ℕ) (a : ℝ) : Polynomial ℂ :=
  ∏ k : Fin n, (X - C (borceaCapRoots n a k))

theorem sum_alt_pm_one : ∀ r : ℕ, ∑ i ∈ Finset.range (2 * r), (if i % 2 = 0 then (1 : ℂ) else -1) = 0
  | 0 => by simp
  | m + 1 => by
    have h : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, sum_alt_pm_one m]
    have h0 : (2 * m) % 2 = 0 := by omega
    simp [h0]

theorem borceaCapRoots_norm_rest {n : ℕ} (_hn : 3 ≤ n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (k : Fin n) (hk : k.val ≠ 0) : ‖borceaCapRoots n a k‖ = 1 := by
  unfold borceaCapRoots
  split_ifs with hodd
  · rcases k with ⟨v, hv⟩
    cases v with
    | zero => exact absurd rfl hk
    | succ v1 =>
      cases v1 with
      | zero => exact norm_borceaOddOmega ha0 ha1
      | succ v2 =>
        cases v2 with
        | zero =>
          change ‖conj (borceaOddOmega a)‖ = 1
          rw [Complex.norm_conj]; exact norm_borceaOddOmega ha0 ha1
        | succ v3 =>
          change ‖if (v3 + 3) % 2 = 1 then (1 : ℂ) else -1‖ = 1
          split_ifs <;> simp
  · rcases k with ⟨v, hv⟩
    cases v with
    | zero => exact absurd rfl hk
    | succ v1 =>
      cases v1 with
      | zero => simp
      | succ v2 =>
        cases v2 with
        | zero => exact norm_borceaEvenOmega ha0 ha1
        | succ v3 =>
          cases v3 with
          | zero =>
            change ‖conj (borceaEvenOmega a)‖ = 1
            rw [Complex.norm_conj]; exact norm_borceaEvenOmega ha0 ha1
          | succ v4 =>
            change ‖if (v4 + 4) % 2 = 0 then (1 : ℂ) else -1‖ = 1
            split_ifs <;> simp

theorem borceaCapPoly_hasUnitDiskRoots {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    HasUnitDiskRoots (borceaCapPoly n a) n a := by
  refine ⟨?_, ?_, by omega, ha0, ha1, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  · rw [borceaCapPoly, Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp
  · rw [Polynomial.IsRoot, borceaCapPoly, Polynomial.eval_prod]
    let k0 : Fin n := ⟨0, by omega⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
    have hk0 : borceaCapRoots n a k0 = (a : ℂ) := by unfold borceaCapRoots; split_ifs <;> rfl
    simp [hk0]
  · intro z hz
    rw [Polynomial.IsRoot, borceaCapPoly, Polynomial.eval_prod] at hz
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hz
    have hzk : z = borceaCapRoots n a k := sub_eq_zero.mp (by simpa using hk)
    rw [hzk]
    by_cases hk0 : k.val = 0
    · have : borceaCapRoots n a k = (a : ℂ) := by
        unfold borceaCapRoots; split_ifs <;> simp [hk0]
      rw [this, Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1
    · exact (borceaCapRoots_norm_rest hn ha0 ha1 k hk0).le

theorem borceaCapRoots_centroid_zero {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    rootCentroid (borceaCapRoots n a) = 0 := by
  unfold rootCentroid
  have hsum : ∑ k : Fin n, borceaCapRoots n a k = 0 := by
    have hsum_range : ∑ k : Fin n, borceaCapRoots n a k =
        ∑ i ∈ Finset.range n, (if h : i < n then borceaCapRoots n a ⟨i, h⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    rw [hsum_range]
    by_cases hodd : n % 2 = 1
    · obtain ⟨r, rfl⟩ : ∃ r, n = 3 + 2 * r := ⟨(n - 3) / 2, by omega⟩
      rw [Finset.sum_range_add]
      have hhead : ∑ i ∈ Finset.range 3,
          (if h : i < 3 + 2 * r then borceaCapRoots (3 + 2 * r) a ⟨i, h⟩ else 0) = 0 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hlt0 : 0 < 3 + 2 * r := by omega
        have hlt1 : 1 < 3 + 2 * r := by omega
        have hlt2 : 2 < 3 + 2 * r := by omega
        simp only [hlt0, hlt1, hlt2, ↓reduceDIte, borceaCapRoots, hodd, ↓reduceIte]
        apply Complex.ext
        · simp [borceaOddOmega]; ring
        · simp [borceaOddOmega]
      have htail : ∑ i ∈ Finset.range (2 * r),
          (if h : 3 + i < 3 + 2 * r then borceaCapRoots (3 + 2 * r) a ⟨3 + i, h⟩ else 0) = 0 := by
        have hcongr : ∀ i ∈ Finset.range (2 * r),
            (if h : 3 + i < 3 + 2 * r then borceaCapRoots (3 + 2 * r) a ⟨3 + i, h⟩ else 0) =
              (if i % 2 = 0 then (1 : ℂ) else -1) := by
          intro i hi
          have hlt : 3 + i < 3 + 2 * r := by
            rw [Finset.mem_range] at hi; omega
          simp only [hlt, ↓reduceDIte, borceaCapRoots, hodd, ↓reduceIte]
          have hm : (3 + i) % 2 = 1 ↔ i % 2 = 0 := by omega
          cases hi_eq : 3 + i with
          | zero => omega
          | succ a1 =>
            cases a1 with
            | zero => omega
            | succ a2 =>
              cases a2 with
              | zero => omega
              | succ a3 =>
                change (if (a3 + 3) % 2 = 1 then (1 : ℂ) else -1) = _
                have heq3 : a3 + 3 = 3 + i := by omega
                rw [heq3]
                by_cases hmod : i % 2 = 0
                · simp [hmod, hm.mpr hmod]
                · have hmod' : ¬ (3 + i) % 2 = 1 := fun h => hmod (hm.mp h)
                  simp [hmod, hmod']
        rw [Finset.sum_congr rfl hcongr]
        exact sum_alt_pm_one r
      rw [hhead, htail, add_zero]
    · obtain ⟨r, rfl⟩ : ∃ r, n = 4 + 2 * r := ⟨(n - 4) / 2, by omega⟩
      rw [Finset.sum_range_add]
      have hhead : ∑ i ∈ Finset.range 4,
          (if h : i < 4 + 2 * r then borceaCapRoots (4 + 2 * r) a ⟨i, h⟩ else 0) = 0 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hlt0 : 0 < 4 + 2 * r := by omega
        have hlt1 : 1 < 4 + 2 * r := by omega
        have hlt2 : 2 < 4 + 2 * r := by omega
        have hlt3 : 3 < 4 + 2 * r := by omega
        simp only [hlt0, hlt1, hlt2, hlt3, ↓reduceDIte, borceaCapRoots, hodd, ↓reduceIte]
        apply Complex.ext
        · simp [borceaEvenOmega]; ring
        · simp [borceaEvenOmega]
      have htail : ∑ i ∈ Finset.range (2 * r),
          (if h : 4 + i < 4 + 2 * r then borceaCapRoots (4 + 2 * r) a ⟨4 + i, h⟩ else 0) = 0 := by
        have hcongr : ∀ i ∈ Finset.range (2 * r),
            (if h : 4 + i < 4 + 2 * r then borceaCapRoots (4 + 2 * r) a ⟨4 + i, h⟩ else 0) =
              (if i % 2 = 0 then (1 : ℂ) else -1) := by
          intro i hi
          have hlt : 4 + i < 4 + 2 * r := by
            rw [Finset.mem_range] at hi; omega
          simp only [hlt, ↓reduceDIte, borceaCapRoots, hodd, ↓reduceIte]
          have hm : (4 + i) % 2 = 0 ↔ i % 2 = 0 := by omega
          cases hi_eq : 4 + i with
          | zero => omega
          | succ a1 =>
            cases a1 with
            | zero => omega
            | succ a2 =>
              cases a2 with
              | zero => omega
              | succ a3 =>
                cases a3 with
                | zero => omega
                | succ a4 =>
                  change (if (a4 + 4) % 2 = 0 then (1 : ℂ) else -1) = _
                  have heq4 : a4 + 4 = 4 + i := by omega
                  rw [heq4]
                  by_cases hmod : i % 2 = 0
                  · simp [hmod, hm.mpr hmod]
                  · have hmod' : ¬ (4 + i) % 2 = 0 := fun h => hmod (hm.mp h)
                    simp [hmod, hmod']
        rw [Finset.sum_congr rfl hcongr]
        exact sum_alt_pm_one r
      rw [hhead, htail, add_zero]
  rw [hsum, mul_zero]

theorem borceaCapRoots_twoVarianceSq {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    rootTwoVarianceSq (borceaCapRoots n a) = 1 - (1 - a ^ 2) / (n : ℝ) := by
  unfold rootTwoVarianceSq
  rw [borceaCapRoots_centroid_zero hn a, norm_zero, zero_pow (by norm_num), sub_zero]
  let k0 : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k => ‖borceaCapRoots n a k‖ ^ 2) (Finset.mem_univ k0)]
  have hk0 : ‖borceaCapRoots n a k0‖ ^ 2 = a ^ 2 := by
    have : borceaCapRoots n a k0 = (a : ℂ) := by unfold borceaCapRoots; split_ifs <;> rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg ha0]
  have hrest : ∑ k ∈ Finset.univ.erase k0, ‖borceaCapRoots n a k‖ ^ 2 = ((n - 1 : ℕ) : ℝ) := by
    have hcongr : ∀ k ∈ Finset.univ.erase k0, ‖borceaCapRoots n a k‖ ^ 2 = 1 := by
      intro k hk
      have hne : k.val ≠ 0 := by
        intro h0
        have : k = k0 := Fin.ext h0
        exact (Finset.mem_erase.mp hk).1 this
      rw [borceaCapRoots_norm_rest hn ha0 ha1 k hne, one_pow]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0)]
    simp
  rw [hk0, hrest, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]; ring

/-- `AS10` Theorem 4C (Exact `1/n` Cap of Borcea 2-Variance):
for EVERY `n ≥ 3` and EVERY `c > 1 / n`, there exists `a ∈ (0, 1)` where the explicit
unit-circle polynomial `borceaCapPoly n a` (`HasUnitDiskRoots`, centroid `0`) satisfies
`1 - c * a * (1 - a) < Real.sqrt (rootTwoVarianceSq (borceaCapRoots n a))`.
Hence Borcea's 2-variance theorem can never prove `c_n > 1 / n` for any `n ≥ 3`. -/
theorem borcea_two_variance_cannot_exceed_inv_n {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : 1 / (n : ℝ) < c) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      1 - c * a * (1 - a) < Real.sqrt (rootTwoVarianceSq (borceaCapRoots n a)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ : ℝ := c - 1 / (n : ℝ)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hc_pos : 0 < c := by linarith [div_pos one_pos hn_pos]
  set ε : ℝ := min (1 / 2) (δ / (2 * c + c ^ 2 + 1))
  have hden : 0 < 2 * c + c ^ 2 + 1 := by positivity
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hden)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_div : ε ≤ δ / (2 * c + c ^ 2 + 1) := min_le_right _ _
  set a : ℝ := 1 - ε
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  refine ⟨a, ⟨ha0, ha1⟩, ?_⟩
  rw [borceaCapRoots_twoVarianceSq hn ha0.le ha1.le]
  have hvar_nn : 0 ≤ 1 - (1 - a ^ 2) / (n : ℝ) := by
    have h1 : (1 - a ^ 2) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith
  by_cases hR_neg : 1 - c * a * (1 - a) < 0
  · exact lt_of_lt_of_le hR_neg (Real.sqrt_nonneg _)
  push Not at hR_neg
  have hsq_lt : (1 - c * a * (1 - a)) ^ 2 < 1 - (1 - a ^ 2) / (n : ℝ) := by
    have hdiff : (1 - (1 - a ^ 2) / (n : ℝ)) - (1 - c * a * (1 - a)) ^ 2 =
        ε * (2 * δ + (1 / (n : ℝ) - 2 * c - c ^ 2) * ε + 2 * c ^ 2 * ε ^ 2 - c ^ 2 * ε ^ 3) := by
      simp only [a, δ]; field_simp [hn_pos.ne']; ring
    have hε3 : ε ^ 3 ≤ 2 * ε ^ 2 := by nlinarith [sq_nonneg ε]
    have htail : 0 ≤ 2 * c ^ 2 * ε ^ 2 - c ^ 2 * ε ^ 3 := by nlinarith [sq_nonneg c]
    have hlin : (2 * c + c ^ 2) * ε < 2 * δ := by
      have hm := (le_div_iff₀ hden).mp hε_div
      nlinarith
    have hinner : 0 < 2 * δ + (1 / (n : ℝ) - 2 * c - c ^ 2) * ε + 2 * c ^ 2 * ε ^ 2 - c ^ 2 * ε ^ 3 := by
      have h1 : 0 < (1 / (n : ℝ)) * ε := mul_pos (div_pos one_pos hn_pos) hε_pos
      nlinarith
    have hpos : 0 < ε * (2 * δ + (1 / (n : ℝ) - 2 * c - c ^ 2) * ε + 2 * c ^ 2 * ε ^ 2 - c ^ 2 * ε ^ 3) :=
      mul_pos hε_pos hinner
    linarith
  have hsqrt := Real.sq_sqrt hvar_nn
  nlinarith [Real.sqrt_nonneg (1 - (1 - a ^ 2) / (n : ℝ))]

end SendovGap
