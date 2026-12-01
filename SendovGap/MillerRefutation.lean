/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap.Basic
public import SendovGap.MillerCert
public import SendovGap.CubicAndQuartic
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic

/-!
# SendovGap.MillerRefutation

Pure-kernel Lean 4 formalization of `AS10` Theorem 3:
1. Self-contained **Marden–Schur–Cohn Open-Unit-Disk Theorem** (`schurCohn_step_open_disk`),
   proved directly from the Complex Maximum Modulus Principle
   (`Complex.norm_le_of_forall_mem_frontier_norm_le`) and connectedness of `[0, 1]`
   (`isPreconnected_Icc`), with zero contour integrals, zero Rouché axioms, and zero
   floating-point arithmetic.
2. Soundness bridges for both the real-integer (`List ℤ`) and Gaussian-integer (`List (ℤ × ℤ)`)
   Bareiss-scaled Schur–Cohn & critical-point witness checkers in `SendovGap.MillerCert`.
3. Pure-kernel certification of **all 11** exact `ℚ[i]` adversarial polynomials from
   `AS10` Theorem 3 (`n ∈ {4, 5, 6, 8, 11, 12, 15, 20, 25, 30}` plus the non-conjugate
   nonreal `ℚ[i][z]` witness at `n = 12`).
4. **Unconditional Refutation & Separation Theorems:**
   - `refute_universal_one_third`: `¬ (∀ n ≥ 3, IsValidSendovGapConst n (1 / 3))` (refuted at `n = 5`, `c_5 ≤ 318000 / 999799 < 1 / 3`).
   - `refute_miller_2004_three_tenths`: `¬ (∀ n ≥ 2, IsValidSendovGapConst n (3 / 10))` (refuted at `n = 25` and `n = 30`).
   - `quartic_two_sided_sandwich`: `31 / 100 ≤ c_4 ≤ 3077500 / 8630697`.
   - `unconditional_separation_c30_lt_3_10_lt_31_100_le_c4`:
     `c_30 ≤ 7600 / 26477 < 3 / 10 < 31 / 100 ≤ c_4`.
-/

@[expose] public section

namespace SendovGap

open Polynomial

local notation "conj" => starRingEnd ℂ

/-! ## Section 1: Pure-Kernel Marden–Schur–Cohn Open-Unit-Disk Theorem -/

/-- Local root existence via the Complex Maximum Modulus Principle:
if a polynomial `P : Polynomial ℂ` satisfies `‖P.eval z₀‖ < m` at the center `z₀` and
`m ≤ ‖P.eval z‖` on `Metric.sphere z₀ ε` (`ε > 0`, `m > 0`), then `P` has a root in
`Metric.closedBall z₀ ε`. -/
theorem poly_exists_root_of_sphere_bound (P : Polynomial ℂ) (z₀ : ℂ) {ε m : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (h0 : ‖P.eval z₀‖ < m)
    (hsph : ∀ z ∈ Metric.sphere z₀ ε, m ≤ ‖P.eval z‖) :
    ∃ z ∈ Metric.closedBall z₀ ε, P.eval z = 0 := by
  by_contra hno
  push Not at hno
  let f : ℂ → ℂ := fun z => (P.eval z)⁻¹
  have hcl_sub : closure (Metric.ball z₀ ε) ⊆ Metric.closedBall z₀ ε :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hfr_sub : frontier (Metric.ball z₀ ε) ⊆ Metric.sphere z₀ ε := by
    intro z hz
    have hcl : z ∈ Metric.closedBall z₀ ε := hcl_sub hz.1
    have hnot : z ∉ Metric.ball z₀ ε := by
      have hi := hz.2
      rwa [Metric.isOpen_ball.interior_eq] at hi
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    rw [Metric.mem_sphere]
    exact le_antisymm hcl hnot
  have hdiff : DiffContOnCl ℂ f (Metric.ball z₀ ε) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hne : P.eval z ≠ 0 := hno z (Metric.ball_subset_closedBall hz)
      exact (P.differentiable.differentiableAt.inv hne).differentiableWithinAt
    · intro z hz
      have hne : P.eval z ≠ 0 := hno z (hcl_sub hz)
      exact (P.continuous.continuousAt.inv₀ hne).continuousWithinAt
  have hfr : ∀ z ∈ frontier (Metric.ball z₀ ε), ‖f z‖ ≤ m⁻¹ := by
    intro z hz
    simp only [f, norm_inv]
    exact inv_anti₀ hm (hsph z (hfr_sub hz))
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfr
    (subset_closure (Metric.mem_ball_self hε))
  simp only [f, norm_inv] at hle
  have hz0_ne : P.eval z₀ ≠ 0 := hno z₀ (Metric.mem_closedBall_self hε.le)
  have hpos : 0 < ‖P.eval z₀‖ := norm_pos_iff.mpr hz0_ne
  have hge : m ≤ ‖P.eval z₀‖ := (inv_le_inv₀ hpos hm).mp hle
  linarith

/-- The degree-`d` conjugate-reciprocal polynomial `p*(z) = ∑_{k=0}^d conj(p.coeff (d - k)) * z^k`. -/
noncomputable def polyRev (d : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1), C (conj (p.coeff (d - k))) * X ^ k

theorem polyRev_coeff (d : ℕ) (p : Polynomial ℂ) (k : ℕ) :
    (polyRev d p).coeff k = if k ≤ d then conj (p.coeff (d - k)) else 0 := by
  simp only [polyRev, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ d
  · have hmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact absurd hmem h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    apply Finset.sum_eq_zero
    intro j hj
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : k ≠ j := by omega
    simp [hne]

theorem polyRev_natDegree_le (d : ℕ) (p : Polynomial ℂ) : (polyRev d p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [polyRev_coeff, ite_eq_right_iff.mpr (by omega)]

/-- On the unit circle `‖z‖ = 1`, `p*(z) = z^d * conj(p(z))`. -/
theorem polyRev_eval_unit_circle {d : ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ d)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (polyRev d p).eval z = z ^ d * conj (p.eval z) := by
  have hz_conj : z * conj z = 1 := by
    rw [Complex.mul_conj', hz]; norm_num
  have hpow : ∀ j ≤ d, z ^ d * (conj z) ^ j = z ^ (d - j) := by
    intro j hj
    have hsplit : d = (d - j) + j := (Nat.sub_add_cancel hj).symm
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, hz_conj, one_pow, mul_one]
  have hp_eval : p.eval z = ∑ j ∈ Finset.range (d + 1), p.coeff j * z ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [hp_eval, map_sum, Finset.mul_sum]
  simp only [polyRev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
  rw [← Finset.sum_range_reflect (fun k => conj (p.coeff (d - k)) * z ^ k) (d + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  have hsub2 : d - (d - j) = j := Nat.sub_sub_self hjle
  rw [hsub, hsub2, ← hpow j hjle]
  ring

theorem polyRev_norm_unit_circle {d : ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ d)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(polyRev d p).eval z‖ = ‖p.eval z‖ := by
  rw [polyRev_eval_unit_circle hdeg hz, norm_mul, norm_pow, hz, one_pow, one_mul,
    Complex.norm_conj]

/-- Helper: isolate a root `z₀` (with `1 < ‖z₀‖`) of a nonzero polynomial `P : Polynomial ℂ`
on a small circle `Metric.sphere z₀ ε` inside `{z | 1 < ‖z‖}` containing no roots of `P`. -/
private theorem exists_isolating_radius {P : Polynomial ℂ} (hP : P ≠ 0) {z₀ : ℂ}
    (hz₀ : 1 < ‖z₀‖) :
    ∃ ε : ℝ, 0 < ε ∧ ε < (‖z₀‖ - 1) / 2 ∧ ∀ z ∈ Metric.sphere z₀ ε, P.eval z ≠ 0 := by
  have hfin : ∀ S : Finset ℂ, (∀ w ∈ S, w ≠ z₀) →
      ∃ ε : ℝ, 0 < ε ∧ ε < (‖z₀‖ - 1) / 2 ∧ ∀ w ∈ S, ε < ‖w - z₀‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨(‖z₀‖ - 1) / 4, by linarith, by linarith, by simp⟩
    | @insert a s ha ih =>
      intro hne
      obtain ⟨ε, hε0, hε1, hεs⟩ := ih (fun w hw => hne w (Finset.mem_insert_of_mem hw))
      have ha_ne : a ≠ z₀ := hne a (Finset.mem_insert_self a s)
      have ha_pos : 0 < ‖a - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha_ne)
      refine ⟨min ε (‖a - z₀‖ / 2), lt_min hε0 (by linarith),
        (min_le_left _ _).trans_lt hε1, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (hεs w hws)
  let S := P.roots.toFinset.erase z₀
  obtain ⟨ε, hε0, hε1, hεS⟩ := hfin S (fun w hw => (Finset.mem_erase.mp hw).1)
  refine ⟨ε, hε0, hε1, ?_⟩
  intro z hz hzero
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hz_ne : z ≠ z₀ := by
    intro heq; rw [heq, sub_self, norm_zero] at hz; linarith
  have hz_mem : z ∈ S := by
    rw [Finset.mem_erase]
    exact ⟨hz_ne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hzero)⟩
  have hlt := hεS z hz_mem
  linarith

/-- **Pure-Kernel Marden–Schur–Cohn Inductive Step:**
if `p : Polynomial ℂ` has `natDegree ≤ d` (`d ≥ 1`), `‖p.coeff 0‖ < ‖p.coeff d‖`, and
`X * q = C (conj (p.coeff d)) * p - C (p.coeff 0) * polyRev d p` where every root of `q`
lies in the open unit disk `‖z‖ < 1`, then every root of `p` lies in the open unit disk `‖z‖ < 1`. -/
theorem schurCohn_step_open_disk {d : ℕ} {p q : Polynomial ℂ} (hd : 1 ≤ d)
    (hdeg : p.natDegree ≤ d)
    (hlt : ‖p.coeff 0‖ < ‖p.coeff d‖)
    (hq_eq : X * q = C (conj (p.coeff d)) * p - C (p.coeff 0) * polyRev d p)
    (hq_roots : ∀ z : ℂ, q.eval z = 0 → ‖z‖ < 1) :
    ∀ z : ℂ, p.eval z = 0 → ‖z‖ < 1 := by
  set a0 : ℂ := p.coeff 0
  set ad : ℂ := p.coeff d
  have had_pos : 0 < ‖ad‖ := lt_of_le_of_lt (norm_nonneg a0) hlt
  have had_ne : ad ≠ 0 := norm_pos_iff.mp had_pos
  -- Linear homotopy `P t = conj(ad) * p - t * a0 * p*` connecting `P 1 = X * q` to `P 0 = conj(ad) * p`:
  let P : ℝ → Polynomial ℂ := fun t =>
    C (conj ad) * p - C ((t : ℂ) * a0) * polyRev d p
  -- Step 1: `p` has no roots on the unit circle `‖z‖ = 1` (else `q` would have a root there):
  have hp_unit : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0 := by
    intro z hz hpz
    have hrev0 : (polyRev d p).eval z = 0 := by
      rw [polyRev_eval_unit_circle hdeg hz, hpz, map_zero, mul_zero]
    have hq0 : z * q.eval z = 0 := by
      have h := congrArg (Polynomial.eval z) hq_eq
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        hpz, hrev0, mul_zero, sub_self] at h
      exact h
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    have hqz : q.eval z = 0 := (mul_eq_zero.mp hq0).resolve_left hz_ne
    have := hq_roots z hqz
    linarith
  -- Step 2: For every `t ∈ [0, 1]`, `P t` has no roots on the unit circle `‖z‖ = 1`:
  have hP_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → (P t).eval z ≠ 0 := by
    intro t ht z hz hzero
    have hsub : conj ad * p.eval z = (t : ℂ) * a0 * (polyRev d p).eval z := by
      have h : (P t).eval z = conj ad * p.eval z - (t : ℂ) * a0 * (polyRev d p).eval z := by
        simp [P]
      rw [h] at hzero
      exact sub_eq_zero.mp hzero
    have hnorm := congrArg norm hsub
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg ht.1,
      polyRev_norm_unit_circle hdeg hz] at hnorm
    have hpz_pos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr (hp_unit z hz)
    have hle : t * ‖a0‖ ≤ ‖a0‖ := by nlinarith [ht.2, norm_nonneg a0]
    nlinarith
  -- Step 3: Uniform outer root bound `R_big ≥ 2` for all `t ∈ [0, 1]`:
  set δ : ℝ := ‖ad‖ ^ 2 - ‖a0‖ ^ 2
  have hδ_pos : 0 < δ := by
    have : ‖a0‖ ^ 2 < ‖ad‖ ^ 2 := by nlinarith [norm_nonneg a0]
    linarith
  set M_c : ℝ := ∑ k ∈ Finset.range (d + 1), ‖p.coeff k‖
  have hMc_nn : 0 ≤ M_c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set R_big : ℝ := max 2 (1 + (‖ad‖ + ‖a0‖) * M_c / δ)
  have hR_ge2 : 2 ≤ R_big := le_max_left _ _
  have hP_deg_le : ∀ t : ℝ, (P t).natDegree ≤ d := by
    intro t
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hpk : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)
    have hrk : (polyRev d p).coeff k = 0 := by rw [polyRev_coeff, ite_eq_right_iff.mpr (by omega)]
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hpk, hrk, mul_zero, sub_self]
  have hP_coeff_d : ∀ t : ℝ, (P t).coeff d = ((‖ad‖ ^ 2 - t * ‖a0‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, polyRev_coeff, le_refl, ↓reduceIte,
      Nat.sub_self]
    have h1 : conj ad * ad = ((‖ad‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have h2 : a0 * conj a0 = ((‖a0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    push_cast at h1 h2 ⊢
    linear_combination h1 - (t : ℂ) * h2
  have hP_ne_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t ≠ 0 := by
    intro t ht hzero
    have hc := congrArg (fun f => Polynomial.coeff f d) hzero
    rw [hP_coeff_d, Polynomial.coeff_zero, Complex.ofReal_eq_zero] at hc
    have : 0 < ‖ad‖ ^ 2 - t * ‖a0‖ ^ 2 := by nlinarith [ht.2, sq_nonneg ‖a0‖]
    linarith
  have hP_outer : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, R_big < ‖z‖ → (P t).eval z ≠ 0 := by
    intro t ht z hz hzero
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hev : (P t).eval z = (P t).coeff d * z ^ d +
        ∑ k ∈ Finset.range d, (P t).coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hP_deg_le t)), Finset.sum_range_succ, add_comm]
    rw [hev] at hzero
    have hlead_eq : (P t).coeff d * z ^ d = -(∑ k ∈ Finset.range d, (P t).coeff k * z ^ k) :=
      eq_neg_of_add_eq_zero_left hzero
    have hlead_norm : δ * ‖z‖ ^ d ≤ ‖(P t).coeff d * z ^ d‖ := by
      rw [hP_coeff_d, norm_mul, Complex.norm_real, norm_pow]
      have hpos_c : 0 ≤ ‖ad‖ ^ 2 - t * ‖a0‖ ^ 2 := by nlinarith [ht.2, sq_nonneg ‖a0‖]
      rw [Real.norm_of_nonneg hpos_c]
      have hge : δ ≤ ‖ad‖ ^ 2 - t * ‖a0‖ ^ 2 := by nlinarith [ht.2, sq_nonneg ‖a0‖]
      exact mul_le_mul_of_nonneg_right hge (pow_nonneg (by linarith) d)
    have htail_norm : ‖∑ k ∈ Finset.range d, (P t).coeff k * z ^ k‖ ≤
        (‖ad‖ + ‖a0‖) * M_c * ‖z‖ ^ (d - 1) := by
      have h1 : ‖∑ k ∈ Finset.range d, (P t).coeff k * z ^ k‖ ≤
          ∑ k ∈ Finset.range d, ‖(P t).coeff k‖ * ‖z‖ ^ k := by
        simpa [norm_mul, norm_pow] using norm_sum_le (Finset.range d) (fun k => (P t).coeff k * z ^ k)
      have h2 : ∑ k ∈ Finset.range d, ‖(P t).coeff k‖ * ‖z‖ ^ k ≤
          (∑ k ∈ Finset.range d, ‖(P t).coeff k‖) * ‖z‖ ^ (d - 1) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        have hkle : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkle) (norm_nonneg _)
      have h3 : ∑ k ∈ Finset.range d, ‖(P t).coeff k‖ ≤ (‖ad‖ + ‖a0‖) * M_c := by
        have hterm : ∀ k ∈ Finset.range d,
            ‖(P t).coeff k‖ ≤ ‖ad‖ * ‖p.coeff k‖ + ‖a0‖ * ‖p.coeff (d - k)‖ := by
          intro k hk
          have hkle : k ≤ d := le_of_lt (Finset.mem_range.mp hk)
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, polyRev_coeff, hkle, ↓reduceIte]
          calc ‖conj ad * p.coeff k - (t : ℂ) * a0 * conj (p.coeff (d - k))‖
              ≤ ‖conj ad * p.coeff k‖ + ‖(t : ℂ) * a0 * conj (p.coeff (d - k))‖ := norm_sub_le _ _
            _ = ‖ad‖ * ‖p.coeff k‖ + t * ‖a0‖ * ‖p.coeff (d - k)‖ := by
                simp [Complex.norm_real, Real.norm_of_nonneg ht.1]
            _ ≤ ‖ad‖ * ‖p.coeff k‖ + ‖a0‖ * ‖p.coeff (d - k)‖ := by
                have : t * ‖a0‖ ≤ ‖a0‖ := by nlinarith [ht.2, norm_nonneg a0]
                nlinarith [norm_nonneg (p.coeff (d - k))]
        have hs1 : ∑ k ∈ Finset.range d, ‖p.coeff k‖ ≤ M_c := by
          simp only [M_c, Finset.sum_range_succ]; linarith [norm_nonneg (p.coeff d)]
        have hs2 : ∑ k ∈ Finset.range d, ‖p.coeff (d - k)‖ ≤ M_c := by
          have hsub : ∑ k ∈ Finset.range d, ‖p.coeff (d - k)‖ ≤
              ∑ k ∈ Finset.range (d + 1), ‖p.coeff (d - k)‖ := by
            rw [Finset.sum_range_succ]; linarith [norm_nonneg (p.coeff (d - d))]
          have href : ∑ k ∈ Finset.range (d + 1), ‖p.coeff (d - k)‖ = M_c := by
            simp only [M_c]
            rw [← Finset.sum_range_reflect (fun k => ‖p.coeff k‖) (d + 1)]
            apply Finset.sum_congr rfl
            intro k hk
            have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            congr 2
          linarith
        calc ∑ k ∈ Finset.range d, ‖(P t).coeff k‖
            ≤ ∑ k ∈ Finset.range d, (‖ad‖ * ‖p.coeff k‖ + ‖a0‖ * ‖p.coeff (d - k)‖) :=
              Finset.sum_le_sum hterm
          _ = ‖ad‖ * (∑ k ∈ Finset.range d, ‖p.coeff k‖) +
              ‖a0‖ * (∑ k ∈ Finset.range d, ‖p.coeff (d - k)‖) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ ‖ad‖ * M_c + ‖a0‖ * M_c := by
              nlinarith [norm_nonneg ad, norm_nonneg a0]
          _ = (‖ad‖ + ‖a0‖) * M_c := by ring
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _)))
    have hcomb : δ * ‖z‖ ^ d ≤ (‖ad‖ + ‖a0‖) * M_c * ‖z‖ ^ (d - 1) := by
      have h := hlead_norm
      rw [hlead_eq, norm_neg] at h
      exact h.trans htail_norm
    have hpow_d : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    have hpow_pos : 0 < ‖z‖ ^ (d - 1) := pow_pos (by linarith) _
    rw [hpow_d] at hcomb
    have hdiv : δ * ‖z‖ ≤ (‖ad‖ + ‖a0‖) * M_c := by nlinarith
    have hR_lt : (‖ad‖ + ‖a0‖) * M_c / δ < ‖z‖ := by
      have hle : 1 + (‖ad‖ + ‖a0‖) * M_c / δ ≤ R_big := le_max_right _ _
      linarith
    have hlt2 : (‖ad‖ + ‖a0‖) * M_c < δ * ‖z‖ := by
      have := (div_lt_iff₀ hδ_pos).mp hR_lt; linarith
    linarith
  -- Step 4: Two open sets `U'` (no roots in annulus `K`) and `V'` (has a root with `‖z‖ > 1`):
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R_big ∩ { z : ℂ | 1 ≤ ‖z‖ }
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R_big).inter_right (isClosed_le continuous_const continuous_norm)
  have hK_nonempty : K.Nonempty := ⟨1, by simp [K]; linarith⟩
  let U' : Set ℝ := { t : ℝ | ∀ z ∈ K, (P t).eval z ≠ 0 }
  let V' : Set ℝ := { t : ℝ | P t ≠ 0 ∧ ∃ z : ℂ, 1 < ‖z‖ ∧ (P t).eval z = 0 }
  -- Helper: uniform bound on `‖(polyRev d p).eval z‖` on any ball `‖z‖ ≤ R`:
  have hRev_bound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖(polyRev d p).eval z‖ ≤ M := by
    intro R hR
    refine ⟨1 + ∑ k ∈ Finset.range (d + 1), ‖p.coeff (d - k)‖ * R ^ k, ?_, ?_⟩
    · have : 0 ≤ ∑ k ∈ Finset.range (d + 1), ‖p.coeff (d - k)‖ * R ^ k :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)
      linarith
    · intro z hz
      simp only [polyRev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      calc ‖∑ k ∈ Finset.range (d + 1), conj (p.coeff (d - k)) * z ^ k‖
          ≤ ∑ k ∈ Finset.range (d + 1), ‖conj (p.coeff (d - k)) * z ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (d + 1), ‖p.coeff (d - k)‖ * ‖z‖ ^ k := by
            apply Finset.sum_congr rfl; intro k _; simp
        _ ≤ ∑ k ∈ Finset.range (d + 1), ‖p.coeff (d - k)‖ * R ^ k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)
        _ ≤ 1 + ∑ k ∈ Finset.range (d + 1), ‖p.coeff (d - k)‖ * R ^ k := by linarith
  have hP_diff : ∀ t t₀ : ℝ, ∀ z : ℂ,
      (P t).eval z - (P t₀).eval z = -((t - t₀ : ℝ) : ℂ) * a0 * (polyRev d p).eval z := by
    intro t t₀ z; simp [P]; ring
  -- `U'` is open in `ℝ`:
  have hU_open : IsOpen U' := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    have hcont : ContinuousOn (fun z => ‖(P t₀).eval z‖) K :=
      ((P t₀).continuous.norm).continuousOn
    obtain ⟨w, hwK, hwMin⟩ := hK_compact.exists_isMinOn hK_nonempty hcont
    set m := ‖(P t₀).eval w‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (ht₀ w hwK)
    obtain ⟨M, hM1, hM⟩ := hRev_bound R_big (by linarith)
    set r := m / (2 * (‖a0‖ + 1) * M)
    have hr_pos : 0 < r := div_pos hm_pos (by positivity)
    refine ⟨r, hr_pos, ?_⟩
    intro t ht z hzK hzero
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hzR : ‖z‖ ≤ R_big := by simpa [K, Metric.mem_closedBall] using hzK.1
    have hdiff_le : ‖(P t).eval z - (P t₀).eval z‖ < m / 2 := by
      rw [hP_diff, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |t - t₀| * ‖a0‖ * ‖(polyRev d p).eval z‖ ≤ |t - t₀| * (‖a0‖ + 1) * M := by
        have hstep1 : |t - t₀| * ‖a0‖ ≤ |t - t₀| * (‖a0‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        exact mul_le_mul hstep1 (hM z hzR) (norm_nonneg _) (by positivity)
      have h2 : |t - t₀| * (‖a0‖ + 1) * M < m / 2 := by
        have hr_eq : r * (‖a0‖ + 1) * M = m / 2 := by
          simp only [r]; field_simp [(show ‖a0‖ + 1 ≠ 0 by positivity), (show M ≠ 0 by linarith)]
        have hmul := mul_lt_mul_of_pos_right ht (show 0 < (‖a0‖ + 1) * M by positivity)
        linarith
      exact h1.trans_lt h2
    have hge : m ≤ ‖(P t₀).eval z‖ := hwMin hzK
    rw [hzero, zero_sub, norm_neg] at hdiff_le
    linarith
  -- `V'` is open in `ℝ`:
  have hV_open : IsOpen V' := by
    rw [Metric.isOpen_iff]
    intro t₀ ⟨hPt₀_ne, z₀, hz₀_gt1, hPt₀_z0⟩
    obtain ⟨ε, hε0, hε1, hε_no⟩ := exists_isolating_radius hPt₀_ne hz₀_gt1
    have hsph_ne : (Metric.sphere z₀ ε).Nonempty := by
      refine ⟨z₀ + (ε : ℂ), ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hε0.le]
    have hcont : ContinuousOn (fun z => ‖(P t₀).eval z‖) (Metric.sphere z₀ ε) :=
      ((P t₀).continuous.norm).continuousOn
    obtain ⟨w, hwS, hwMin⟩ := (isCompact_sphere z₀ ε).exists_isMinOn hsph_ne hcont
    set m := ‖(P t₀).eval w‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hε_no w hwS)
    obtain ⟨M, hM1, hM⟩ := hRev_bound (‖z₀‖ + ε) (by positivity)
    set r := m / (2 * (‖a0‖ + 1) * M)
    have hr_pos : 0 < r := div_pos hm_pos (by positivity)
    refine ⟨r, hr_pos, ?_⟩
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hdiff_on : ∀ z ∈ Metric.closedBall z₀ ε, ‖(P t).eval z - (P t₀).eval z‖ < m / 2 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hzn : ‖z‖ ≤ ‖z₀‖ + ε := by
        have h := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at h; linarith
      rw [hP_diff, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |t - t₀| * ‖a0‖ * ‖(polyRev d p).eval z‖ ≤ |t - t₀| * (‖a0‖ + 1) * M := by
        have hstep1 : |t - t₀| * ‖a0‖ ≤ |t - t₀| * (‖a0‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        exact mul_le_mul hstep1 (hM z hzn) (norm_nonneg _) (by positivity)
      have h2 : |t - t₀| * (‖a0‖ + 1) * M < m / 2 := by
        have hr_eq : r * (‖a0‖ + 1) * M = m / 2 := by
          simp only [r]; field_simp [(show ‖a0‖ + 1 ≠ 0 by positivity), (show M ≠ 0 by linarith)]
        have hmul := mul_lt_mul_of_pos_right ht (show 0 < (‖a0‖ + 1) * M by positivity)
        linarith
      exact h1.trans_lt h2
    have h0_lt : ‖(P t).eval z₀‖ < m / 2 := by
      have h := hdiff_on z₀ (Metric.mem_closedBall_self hε0.le)
      rwa [hPt₀_z0, sub_zero] at h
    have hsph_ge : ∀ z ∈ Metric.sphere z₀ ε, m / 2 ≤ ‖(P t).eval z‖ := by
      intro z hz
      have h1 : m ≤ ‖(P t₀).eval z‖ := hwMin hz
      have h2 : ‖(P t).eval z - (P t₀).eval z‖ < m / 2 := hdiff_on z (Metric.sphere_subset_closedBall hz)
      have htri : ‖(P t₀).eval z‖ ≤ ‖(P t).eval z‖ + ‖(P t).eval z - (P t₀).eval z‖ := by
        have := norm_sub_le ((P t).eval z) ((P t).eval z - (P t₀).eval z)
        simpa using this
      linarith
    have hPt_ne : P t ≠ 0 := by
      intro hzero
      have h := hsph_ge w hwS
      rw [hzero, Polynomial.eval_zero, norm_zero] at h
      linarith
    obtain ⟨z, hzB, hz0⟩ := poly_exists_root_of_sphere_bound (P t) z₀ hε0 (by linarith : 0 < m / 2) h0_lt hsph_ge
    rw [Metric.mem_closedBall, dist_eq_norm] at hzB
    have hz_gt1 : 1 < ‖z‖ := by
      have h := norm_sub_le z (z - z₀)
      rw [sub_sub_cancel] at h
      linarith
    exact ⟨hPt_ne, z, hz_gt1, hz0⟩
  -- Step 5: Connectedness of `[0, 1]` transfers root-freeness from `t = 1` (`X * q`) to `t = 0` (`conj(ad) * p`):
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ U' ∪ V' := by
    intro t ht
    by_cases h : t ∈ U'
    · exact Or.inl h
    · right
      simp only [U', Set.mem_ofPred_eq, not_forall, not_not] at h
      obtain ⟨z, hzK, hzero⟩ := h
      have hz_ge1 : 1 ≤ ‖z‖ := hzK.2
      have hz_ne1 : ‖z‖ ≠ 1 := fun h1 => hP_unit t ht z h1 hzero
      exact ⟨hP_ne_zero t ht, z, lt_of_le_of_ne hz_ge1 (Ne.symm hz_ne1), hzero⟩
  have h1_in_U : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U' := by
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    intro z hzK hzero
    have hP1 : P 1 = X * q := by simp [P, hq_eq]
    rw [hP1, Polynomial.eval_mul, Polynomial.eval_X] at hzero
    have hz_ge1 : 1 ≤ ‖z‖ := hzK.2
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_ge1; linarith
    have hqz : q.eval z = 0 := (mul_eq_zero.mp hzero).resolve_left hz_ne
    linarith [hq_roots z hqz]
  have hdisj : Set.Icc (0 : ℝ) 1 ∩ (U' ∩ V') = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht htU ⟨_, z, hz_gt1, hzero⟩
    have hz_leR : ‖z‖ ≤ R_big := by
      by_contra hgt
      push Not at hgt
      exact hP_outer t ht z hgt hzero
    have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall] using hz_leR, hz_gt1.le⟩
    exact htU z hzK hzero
  have h0_not_V : (0 : ℝ) ∉ V' := by
    intro h0V
    have hne := isPreconnected_Icc (a := (0 : ℝ)) (b := 1) U' V' hU_open hV_open hcover
      ⟨1, h1_in_U⟩ ⟨0, ⟨⟨le_rfl, by norm_num⟩, h0V⟩⟩
    rw [hdisj] at hne
    exact hne.ne_empty rfl
  have h0_in_U : (0 : ℝ) ∈ U' := (hcover ⟨le_rfl, by norm_num⟩).resolve_right h0_not_V
  -- Step 6: Extract `‖z‖ < 1` for every root `z` of `p`!
  intro z hpz
  have hP0z : (P 0).eval z = 0 := by simp [P, hpz]
  by_contra hge
  push Not at hge
  have hz_leR : ‖z‖ ≤ R_big := by
    by_contra hgt
    push Not at hgt
    exact hP_outer 0 ⟨le_rfl, by norm_num⟩ z hgt hP0z
  exact h0_in_U z ⟨by simpa [Metric.mem_closedBall] using hz_leR, hge⟩ hP0z

/-! ## Section 2: Bridge for Real-Integer (`List ℤ`) Witnesses -/

/-- Convert a coefficient list `[c_0, c_1, ..., c_n] : List ℤ` to `Polynomial ℂ`. -/
noncomputable def zPolyToC : List ℤ → Polynomial ℂ
  | [] => 0
  | c :: rest => C (c : ℂ) + X * zPolyToC rest

theorem zPolyToC_coeff (cs : List ℤ) (k : ℕ) :
    (zPolyToC cs).coeff k = ((cs.getD k 0 : ℤ) : ℂ) := by
  induction cs generalizing k with
  | nil => simp [zPolyToC]
  | cons c rest ih =>
    cases k with
    | zero => simp [zPolyToC]
    | succ k =>
      simp only [zPolyToC, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
        zero_add, List.getD_cons_succ, ih]

theorem zPolyToC_natDegree_le (cs : List ℤ) : (zPolyToC cs).natDegree ≤ cs.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [zPolyToC_coeff]
  have hge : cs.length ≤ k := by omega
  have hget : cs.getD k 0 = 0 := by
    unfold List.getD; rw [List.getElem?_eq_none hge]; rfl
  rw [hget, Int.cast_zero]

theorem list_getD_last_eq {α : Type*} [Inhabited α] (l : List α) (hne : l ≠ []) (d : α) :
    l.getD (l.length - 1) d = l.getLast! := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      have hsub : (a :: b :: rest').length - 1 = ((b :: rest').length - 1) + 1 := by simp
      rw [hsub, List.getD_cons_succ, ih (List.cons_ne_nil b rest')]
      simp

theorem zPolyToC_natDegree_eq (cs : List ℤ) (hne : cs ≠ []) (hlast : cs.getLast! ≠ 0) :
    (zPolyToC cs).natDegree = cs.length - 1 ∧
      (zPolyToC cs).leadingCoeff = (cs.getLast! : ℂ) := by
  have hcoeff : (zPolyToC cs).coeff (cs.length - 1) = (cs.getLast! : ℂ) := by
    rw [zPolyToC_coeff, list_getD_last_eq cs hne 0]
  have hneC : (zPolyToC cs).coeff (cs.length - 1) ≠ 0 := by
    rw [hcoeff]; exact Int.cast_ne_zero.mpr hlast
  have hge : cs.length - 1 ≤ (zPolyToC cs).natDegree := Polynomial.le_natDegree_of_ne_zero hneC
  have hdeg : (zPolyToC cs).natDegree = cs.length - 1 := le_antisymm (zPolyToC_natDegree_le cs) hge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff]

theorem zPolyToC_add (p q : List ℤ) :
    zPolyToC (zPolyAdd p q) = zPolyToC p + zPolyToC q := by
  induction p generalizing q with
  | nil => simp [zPolyAdd, zPolyToC]
  | cons a p ih =>
    cases q with
    | nil => simp [zPolyAdd, zPolyToC]
    | cons b q =>
      simp only [zPolyAdd, zPolyToC, ih, Int.cast_add, map_add]
      ring

theorem zPolyToC_scale (s : ℤ) (p : List ℤ) :
    zPolyToC (zPolyScale s p) = C (s : ℂ) * zPolyToC p := by
  induction p with
  | nil => simp [zPolyScale, zPolyToC]
  | cons a p ih =>
    unfold zPolyScale at ih ⊢
    simp only [List.map_cons, zPolyToC, ih, Int.cast_mul, map_mul]
    ring

theorem zPolyToC_mul (p q : List ℤ) :
    zPolyToC (zPolyMul p q) = zPolyToC p * zPolyToC q := by
  induction p with
  | nil => simp [zPolyMul, zPolyToC]
  | cons a p ih =>
    simp only [zPolyMul, zPolyToC_add, zPolyToC_scale, zPolyToC, ih, Int.cast_zero, map_zero, zero_add]
    ring

theorem zPolyToC_pow (p : List ℤ) (m : ℕ) :
    zPolyToC (zPolyPow p m) = (zPolyToC p) ^ m := by
  induction m with
  | zero => simp [zPolyPow, zPolyToC]
  | succ m ih => simp [zPolyPow, zPolyToC_mul, ih, pow_succ']

theorem zDerivAux_getD (k : ℕ) (cs : List ℤ) (i : ℕ) :
    (zDerivAux k cs).getD i 0 = ((k + i : ℕ) : ℤ) * cs.getD i 0 := by
  induction cs generalizing k i with
  | nil => simp [zDerivAux]
  | cons c rest ih =>
    cases i with
    | zero => simp [zDerivAux]
    | succ i =>
      simp only [zDerivAux, List.getD_cons_succ, ih]
      push_cast; ring

theorem zPolyToC_deriv (cs : List ℤ) :
    (zPolyToC cs).derivative = zPolyToC (zDeriv cs) := by
  ext k
  rw [Polynomial.coeff_derivative, zPolyToC_coeff, zPolyToC_coeff]
  cases cs with
  | nil => simp [zDeriv]
  | cons c rest =>
    simp only [zDeriv, List.getD_cons_succ, zDerivAux_getD]
    push_cast; ring

theorem zHomogEval_eq (cs : List ℤ) (aN aD : ℤ) (haD : (aD : ℂ) ≠ 0) :
    ((zHomogEval cs aN aD : ℤ) : ℂ) =
      (aD : ℂ) ^ (cs.length - 1) * (zPolyToC cs).eval ((aN : ℂ) / (aD : ℂ)) := by
  induction cs with
  | nil => simp [zHomogEval, zPolyToC]
  | cons c rest ih =>
    cases rest with
    | nil => simp [zHomogEval, zPolyToC]
    | cons c1 rest1 =>
      simp only [zHomogEval, zPolyToC, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      push_cast
      rw [ih]
      field_simp [haD]
      ring

theorem zSchurCohnStep_sound {cs nxt : List ℤ} {divK : ℤ}
    (hstep : zSchurCohnStep cs divK = some nxt) :
    2 ≤ cs.length ∧ nxt.length = cs.length - 1 ∧ 0 < divK ∧
      ‖(zPolyToC cs).coeff 0‖ < ‖(zPolyToC cs).coeff (cs.length - 1)‖ ∧
      X * (C (divK : ℂ) * zPolyToC nxt) =
        C (conj ((zPolyToC cs).coeff (cs.length - 1))) * zPolyToC cs -
          C ((zPolyToC cs).coeff 0) * polyRev (cs.length - 1) (zPolyToC cs) := by
  cases cs with
  | nil => simp [zSchurCohnStep] at hstep
  | cons a0 rest =>
    cases rest with
    | nil => simp [zSchurCohnStep] at hstep
    | cons a1 rest1 =>
      simp only [zSchurCohnStep] at hstep
      set L := a0 :: a1 :: rest1
      set an := (a1 :: rest1).getLast!
      split_ifs at hstep with hcond hdiv
      · injection hstep with hnxt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨han_pos, hlt_abs⟩, hdiv_pos⟩
        simp only [List.all_eq_true, beq_iff_eq] at hdiv
        set raw := (List.zipWith (fun c r => an * c - a0 * r) L L.reverse).tail
        have hL_len : L.length = rest1.length + 2 := by simp [L]
        have hraw_len : raw.length = L.length - 1 := by
          simp [raw, List.length_tail, List.length_zipWith, List.length_reverse]
        have hnxt_len : nxt.length = L.length - 1 := by rw [← hnxt]; simp [hraw_len]
        have hL_ne : L ≠ [] := List.cons_ne_nil _ _
        have hlast_eq : L.getLast! = an := by simp [L, an]
        have hcoeff_last : (zPolyToC L).coeff (L.length - 1) = (an : ℂ) := by
          rw [zPolyToC_coeff, list_getD_last_eq L hL_ne 0, hlast_eq]
        have hcoeff_0 : (zPolyToC L).coeff 0 = (a0 : ℂ) := by
          rw [zPolyToC_coeff]; simp [L]
        have hlt_norm : ‖(zPolyToC L).coeff 0‖ < ‖(zPolyToC L).coeff (L.length - 1)‖ := by
          rw [hcoeff_0, hcoeff_last]
          have h1 : ‖(a0 : ℂ)‖ = (a0.natAbs : ℝ) := by
            rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
          have h2 : ‖(an : ℂ)‖ = (an.natAbs : ℝ) := by
            rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [h1, h2]; exact Nat.cast_lt.mpr hlt_abs
        refine ⟨by omega, hnxt_len, hdiv_pos, hlt_norm, ?_⟩
        ext k
        cases k with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, hcoeff_last, hcoeff_0, polyRev_coeff]
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hcoeff_last, map_intCast]
          ring
        | succ k =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hcoeff_last, hcoeff_0, polyRev_coeff,
            zPolyToC_coeff, zPolyToC_coeff]
          simp only [map_intCast]
          by_cases hk : k + 1 ≤ L.length - 1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), zPolyToC_coeff]
            have hk_lt_raw : k < raw.length := by omega
            have hk1_lt_L : k + 1 < L.length := by omega
            have hnxt_get : nxt.getD k 0 = raw[k] / divK := by
              rw [← hnxt]
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hk_lt_raw]
            have hraw_mod : raw[k] % divK = 0 := hdiv raw[k] (List.getElem_mem hk_lt_raw)
            have hmul_div : divK * (raw[k] / divK) = raw[k] := by
              have := Int.mul_ediv_add_emod raw[k] divK; omega
            have hraw_val : raw[k] = an * L[k + 1] - a0 * L[L.length - 1 - (k + 1)] := by
              have hrev_idx : L.reverse[k + 1]'(by simpa using hk1_lt_L) = L[L.length - 1 - (k + 1)] := by
                rw [List.getElem_reverse]
              simp only [raw, List.getElem_tail, List.getElem_zipWith, hrev_idx]
            have hLk1 : L.getD (k + 1) 0 = L[k + 1] := by
              simp [List.getD, List.getElem?_eq_getElem hk1_lt_L]
            have hLsub : L.getD (L.length - 1 - (k + 1)) 0 = L[L.length - 1 - (k + 1)] := by
              have hlt' : L.length - 1 - (k + 1) < L.length := by omega
              simp [List.getD, List.getElem?_eq_getElem hlt']
            rw [hnxt_get, hLk1, hLsub, map_intCast]
            norm_cast
            rw [hmul_div, hraw_val]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
            have hge_nxt : nxt.length ≤ k := by omega
            have hge_L : L.length ≤ k + 1 := by omega
            have h1 : nxt.getD k 0 = 0 := by unfold List.getD; rw [List.getElem?_eq_none hge_nxt]; rfl
            have h2 : L.getD (k + 1) 0 = 0 := by unfold List.getD; rw [List.getElem?_eq_none hge_L]; rfl
            rw [h1, h2]; simp

theorem zSchurCohnLoop_sound :
    ∀ (fuel : ℕ) (cs : List ℤ) (stepIdx : ℕ) (prevLead : ℤ),
      zSchurCohnLoop fuel cs stepIdx prevLead = true →
      ∀ z : ℂ, (zPolyToC cs).eval z = 0 → ‖z‖ < 1 := by
  intro fuel
  induction fuel with
  | zero => intro cs s pl h; simp [zSchurCohnLoop] at h
  | succ fuel ih =>
    intro cs stepIdx prevLead hchk
    cases cs with
    | nil => simp [zSchurCohnLoop] at hchk
    | cons a0 rest =>
      cases rest with
      | nil =>
        simp only [zSchurCohnLoop, decide_eq_true_eq] at hchk
        intro z hz
        simp only [zPolyToC, Polynomial.eval_C, mul_zero, add_zero] at hz
        have : (a0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hchk.ne'
        exact absurd hz this
      | cons a1 rest1 =>
        unfold zSchurCohnLoop at hchk
        dsimp only at hchk
        set L := a0 :: a1 :: rest1
        cases hstep : zSchurCohnStep L (if stepIdx < 2 then 1 else prevLead) with
        | none => rw [hstep] at hchk; simp at hchk
        | some nxt =>
          rw [hstep] at hchk
          obtain ⟨hlen, _, hdiv_pos, hlt, hq_eq⟩ := zSchurCohnStep_sound hstep
          have hnxt_roots := ih nxt (stepIdx + 1) L.getLast! hchk
          have hscaled_roots : ∀ z : ℂ, (C ((if stepIdx < 2 then 1 else prevLead : ℤ) : ℂ) * zPolyToC nxt).eval z = 0 → ‖z‖ < 1 := by
            intro z hz
            simp only [Polynomial.eval_mul, Polynomial.eval_C] at hz
            have hdiv_ne : ((if stepIdx < 2 then 1 else prevLead : ℤ) : ℂ) ≠ 0 :=
              Int.cast_ne_zero.mpr hdiv_pos.ne'
            exact hnxt_roots z ((mul_eq_zero.mp hz).resolve_left hdiv_ne)
          exact schurCohn_step_open_disk (d := L.length - 1) (by omega) (zPolyToC_natDegree_le L)
            hlt hq_eq hscaled_roots

theorem zSchurCohnCheck_sound {cs : List ℤ} (h : zSchurCohnCheck cs = true) :
    ∀ z : ℂ, (zPolyToC cs).eval z = 0 → ‖z‖ < 1 :=
  zSchurCohnLoop_sound cs.length cs 0 1 h

private theorem zFacProd_eval_zero {wD : ℤ} (hwD : 0 < wD)
    {quads : List (ℤ × ℤ × ℕ)} {lins : List (ℤ × ℕ)} {ζ : ℂ}
    (hzero : (zPolyToC (zFacProd wD quads lins)).eval ζ = 0) :
    (∃ rx ry m, (rx, ry, m) ∈ quads ∧
      ((wD : ℂ) * ζ = (rx : ℂ) + (ry : ℂ) * Complex.I ∨
       (wD : ℂ) * ζ = (rx : ℂ) - (ry : ℂ) * Complex.I)) ∨
    (∃ rx m, (rx, m) ∈ lins ∧ (wD : ℂ) * ζ = (rx : ℂ)) := by
  have hfold_lin : ∀ (init : List ℤ) (ls : List (ℤ × ℕ)),
      (zPolyToC (ls.foldl (fun acc (rx, m) => zPolyMul acc (zPolyPow (zLinFacPoly wD rx) m)) init)).eval ζ = 0 →
      (zPolyToC init).eval ζ = 0 ∨ ∃ rx m, (rx, m) ∈ ls ∧ (wD : ℂ) * ζ = (rx : ℂ) := by
    intro init ls
    induction ls generalizing init with
    | nil => intro h; exact Or.inl h
    | cons hd tl ih =>
      rcases hd with ⟨rx, m⟩
      intro h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨rx', m', hmem, heq⟩
      · rw [zPolyToC_mul, zPolyToC_pow, Polynomial.eval_mul, Polynomial.eval_pow] at h1
        rcases mul_eq_zero.mp h1 with hi | hpow
        · exact Or.inl hi
        · right
          have hlin : (zPolyToC (zLinFacPoly wD rx)).eval ζ = 0 := eq_zero_of_pow_eq_zero hpow
          simp only [zLinFacPoly, zPolyToC, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero] at hlin
          push_cast at hlin
          exact ⟨rx, m, List.mem_cons_self, by linear_combination hlin⟩
      · exact Or.inr ⟨rx', m', List.mem_cons_of_mem _ hmem, heq⟩
  have hfold_quad : ∀ (init : List ℤ) (qs : List (ℤ × ℤ × ℕ)),
      (zPolyToC (qs.foldl (fun acc (rx, ry, m) => zPolyMul acc (zPolyPow (zQuadFacPoly wD rx ry) m)) init)).eval ζ = 0 →
      (zPolyToC init).eval ζ = 0 ∨
        ∃ rx ry m, (rx, ry, m) ∈ qs ∧
          ((wD : ℂ) * ζ = (rx : ℂ) + (ry : ℂ) * Complex.I ∨
           (wD : ℂ) * ζ = (rx : ℂ) - (ry : ℂ) * Complex.I) := by
    intro init qs
    induction qs generalizing init with
    | nil => intro h; exact Or.inl h
    | cons hd tl ih =>
      rcases hd with ⟨rx, ry, m⟩
      intro h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨rx', ry', m', hmem, heq⟩
      · rw [zPolyToC_mul, zPolyToC_pow, Polynomial.eval_mul, Polynomial.eval_pow] at h1
        rcases mul_eq_zero.mp h1 with hi | hpow
        · exact Or.inl hi
        · right
          have hq : (zPolyToC (zQuadFacPoly wD rx ry)).eval ζ = 0 := eq_zero_of_pow_eq_zero hpow
          simp only [zQuadFacPoly, zPolyToC, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero] at hq
          push_cast at hq
          have hfac : ((wD : ℂ) * ζ - ((rx : ℂ) + (ry : ℂ) * Complex.I)) *
              ((wD : ℂ) * ζ - ((rx : ℂ) - (ry : ℂ) * Complex.I)) = 0 := by
            linear_combination hq - (ry : ℂ) ^ 2 * Complex.I_sq
          rcases mul_eq_zero.mp hfac with hf1 | hf2
          · exact ⟨rx, ry, m, List.mem_cons_self, Or.inl (sub_eq_zero.mp hf1)⟩
          · exact ⟨rx, ry, m, List.mem_cons_self, Or.inr (sub_eq_zero.mp hf2)⟩
      · exact Or.inr ⟨rx', ry', m', List.mem_cons_of_mem _ hmem, heq⟩
  have _ := hwD
  rcases hfold_lin _ lins hzero with hq | hlin
  · rcases hfold_quad [1] quads hq with h1 | hquad
    · simp [zPolyToC] at h1
    · exact Or.inl hquad
  · exact Or.inr hlin

/-- Unified pure-kernel soundness theorem for real-coefficient `ℚ[z]` witnesses:
if `checkRealWitness deg aN aD rN rD wD cs quads lins = true`, then EVERY valid Sendov gap
constant `c` at degree `deg` satisfies `c ≤ (1 - rN / rD) / ((aN / aD) * (1 - aN / aD))`. -/
theorem realWitness_upper_bound {deg : ℕ} {aN aD rN rD wD : ℤ} {cs : List ℤ}
    {quads : List (ℤ × ℤ × ℕ)} {lins : List (ℤ × ℕ)}
    (hcert : checkRealWitness deg aN aD rN rD wD cs quads lins = true) :
    ∀ c : ℝ, IsValidSendovGapConst deg c →
      c ≤ (1 - (rN : ℝ) / (rD : ℝ)) / (((aN : ℝ) / (aD : ℝ)) * (1 - (aN : ℝ) / (aD : ℝ))) := by
  unfold checkRealWitness at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdeg2, hcs_len⟩, hcs_last⟩, haN_pos⟩, haN_lt⟩, hrN_pos⟩,
    hrD_pos⟩, hwD_pos⟩, hhomog⟩, hsc⟩, _hdLen⟩, _hfLen⟩, hdLead_pos⟩, hfLead_pos⟩, hderiv_eq⟩,
    hquad_dist⟩, hlin_dist⟩
  have haD_pos : 0 < aD := lt_trans haN_pos haN_lt
  have haD_posR : (0 : ℝ) < aD := Int.cast_pos.mpr haD_pos
  have hrD_posR : (0 : ℝ) < rD := Int.cast_pos.mpr hrD_pos
  have hwD_posR : (0 : ℝ) < wD := Int.cast_pos.mpr hwD_pos
  have hlead_posR : (0 : ℝ) < cs.getLast! := Int.cast_pos.mpr hcs_last
  have hlead_neC : (cs.getLast! : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hcs_last.ne'
  set a : ℝ := (aN : ℝ) / (aD : ℝ)
  set R_lo : ℝ := (rN : ℝ) / (rD : ℝ)
  have ha0 : 0 < a := div_pos (Int.cast_pos.mpr haN_pos) haD_posR
  have ha1 : a < 1 := (div_lt_one haD_posR).mpr (Int.cast_lt.mpr haN_lt)
  have hR_pos : 0 < R_lo := div_pos (Int.cast_pos.mpr hrN_pos) hrD_posR
  set p : Polynomial ℂ := C ((cs.getLast! : ℂ)⁻¹) * zPolyToC cs
  have hcs_ne : cs ≠ [] := by intro h; rw [h] at hcs_len; simp at hcs_len
  obtain ⟨hndeg, hlc⟩ := zPolyToC_natDegree_eq cs hcs_ne hcs_last.ne'
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc, inv_mul_cancel₀ hlead_neC]
  have hp_deg : p.natDegree = deg := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlead_neC), hndeg, hcs_len]; omega
  have hp_roots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1 := by
    intro z hz
    rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hlead_neC)
    exact (zSchurCohnCheck_sound hsc z h0).le
  have hp_root_a : p.IsRoot (a : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C]
    have ha_eq : (a : ℂ) = (aN : ℂ) / (aD : ℂ) := by simp [a]
    have hev := zHomogEval_eq cs aN aD (Int.cast_ne_zero.mpr haD_pos.ne')
    rw [hhomog, Int.cast_zero] at hev
    have hpow_ne : (aD : ℂ) ^ (cs.length - 1) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr haD_pos.ne')
    have h0 : (zPolyToC cs).eval (a : ℂ) = 0 := by
      rw [ha_eq]; exact (mul_eq_zero.mp hev.symm).resolve_left hpow_ne
    rw [h0, mul_zero]
  have hp_ud : HasUnitDiskRoots p deg a :=
    ⟨hp_monic, hp_deg, hdeg2, ha0.le, ha1.le, hp_root_a, hp_roots⟩
  -- Critical-point distance lower bound `∀ ζ, p'.IsRoot ζ → R_lo ≤ ‖ζ - a‖`:
  have hcrit_lb : ∀ ζ : ℂ, p.derivative.IsRoot ζ → R_lo ≤ ‖ζ - (a : ℂ)‖ := by
    intro ζ hζ
    rw [Polynomial.IsRoot, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at hζ
    have hd0 : (zPolyToC cs).derivative.eval ζ = 0 :=
      (mul_eq_zero.mp hζ).resolve_left (inv_ne_zero hlead_neC)
    rw [zPolyToC_deriv] at hd0
    have hfp0 : (zPolyToC (zFacProd wD quads lins)).eval ζ = 0 := by
      have hpoly := congrArg zPolyToC hderiv_eq
      rw [zPolyToC_scale, zPolyToC_scale] at hpoly
      have hev := congrArg (Polynomial.eval ζ) hpoly
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hd0, mul_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (Int.cast_ne_zero.mpr hdLead_pos.ne')
    rcases zFacProd_eval_zero hwD_pos hfp0 with ⟨rx, ry, m, hmem, heq⟩ | ⟨rx, m, hmem, heq⟩
    · have hineq : rN * rN * (wD * aD) * (wD * aD) ≤
          rD * rD * ((rx * aD - aN * wD) * (rx * aD - aN * wD) + (ry * aD) * (ry * aD)) :=
        hquad_dist (rx, ry, m) hmem
      have hnorm_sq : ‖ζ - (a : ℂ)‖ ^ 2 =
          ((rx : ℝ) / (wD : ℝ) - a) ^ 2 + ((ry : ℝ) / (wD : ℝ)) ^ 2 := by
        have hζ_eq : ζ = ((rx : ℝ) / (wD : ℝ) : ℂ) + ((ry : ℝ) / (wD : ℝ) : ℂ) * Complex.I ∨
            ζ = ((rx : ℝ) / (wD : ℝ) : ℂ) - ((ry : ℝ) / (wD : ℝ) : ℂ) * Complex.I := by
          have hwC : (wD : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hwD_pos.ne'
          rcases heq with h | h
          · left; apply mul_left_cancel₀ hwC; rw [h]; push_cast; field_simp [hwC]
          · right; apply mul_left_cancel₀ hwC; rw [h]; push_cast; field_simp [hwC]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rcases hζ_eq with hζ1 | hζ2
        · rw [hζ1]; simp; ring
        · rw [hζ2]; simp; ring
      have hsq_le : R_lo ^ 2 ≤ ‖ζ - (a : ℂ)‖ ^ 2 := by
        rw [hnorm_sq]
        have hineqR : (rN : ℝ) * rN * (wD * aD) * (wD * aD) ≤
            (rD : ℝ) * rD * ((rx * aD - aN * wD) * (rx * aD - aN * wD) + (ry * aD) * (ry * aD)) := by
          exact_mod_cast hineq
        have hden : 0 < ((rD : ℝ) * wD * aD) ^ 2 := by positivity
        rw [show R_lo ^ 2 = ((rN : ℝ) ^ 2 * (wD * aD) ^ 2) / ((rD : ℝ) * wD * aD) ^ 2 by
          simp only [R_lo]; field_simp [hrD_posR.ne', hwD_posR.ne', haD_posR.ne']]
        rw [show ((rx : ℝ) / (wD : ℝ) - a) ^ 2 + ((ry : ℝ) / (wD : ℝ)) ^ 2 =
            ((rD : ℝ) ^ 2 * ((rx * aD - aN * wD) ^ 2 + (ry * aD) ^ 2)) / ((rD : ℝ) * wD * aD) ^ 2 by
          simp only [a]; field_simp [hrD_posR.ne', hwD_posR.ne', haD_posR.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      nlinarith [norm_nonneg (ζ - (a : ℂ)), hR_pos]
    · have hineq : rN * rN * (wD * aD) * (wD * aD) ≤
          rD * rD * ((rx * aD - aN * wD) * (rx * aD - aN * wD)) :=
        hlin_dist (rx, m) hmem
      have hζ_eq : ζ = ((rx : ℝ) / (wD : ℝ) : ℂ) := by
        have hwC : (wD : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hwD_pos.ne'
        apply mul_left_cancel₀ hwC; rw [heq]; push_cast; field_simp [hwC]
      have hnorm_sq : ‖ζ - (a : ℂ)‖ ^ 2 = ((rx : ℝ) / (wD : ℝ) - a) ^ 2 := by
        rw [hζ_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have hsq_le : R_lo ^ 2 ≤ ‖ζ - (a : ℂ)‖ ^ 2 := by
        rw [hnorm_sq]
        have hineqR : (rN : ℝ) * rN * (wD * aD) * (wD * aD) ≤
            (rD : ℝ) * rD * ((rx * aD - aN * wD) * (rx * aD - aN * wD)) := by
          exact_mod_cast hineq
        have hden : 0 < ((rD : ℝ) * wD * aD) ^ 2 := by positivity
        rw [show R_lo ^ 2 = ((rN : ℝ) ^ 2 * (wD * aD) ^ 2) / ((rD : ℝ) * wD * aD) ^ 2 by
          simp only [R_lo]; field_simp [hrD_posR.ne', hwD_posR.ne', haD_posR.ne']]
        rw [show ((rx : ℝ) / (wD : ℝ) - a) ^ 2 =
            ((rD : ℝ) ^ 2 * (rx * aD - aN * wD) ^ 2) / ((rD : ℝ) * wD * aD) ^ 2 by
          simp only [a]; field_simp [hrD_posR.ne', hwD_posR.ne', haD_posR.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      nlinarith [norm_nonneg (ζ - (a : ℂ)), hR_pos]
  -- Conclude `c ≤ (1 - R_lo) / (a * (1 - a))`:
  intro c hc
  obtain ⟨ζ, hζ_root, hζ_dist⟩ := hc p a hp_ud
  have hle : R_lo ≤ 1 - c * a * (1 - a) := (hcrit_lb ζ hζ_root).trans hζ_dist
  have hden : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
  rw [le_div_iff₀ hden]
  linarith

/-! ## Section 3: Bridge for Gaussian-Integer (`List (ℤ × ℤ)`) Non-Conjugate Witnesses -/

/-- Embed `ZI = ℤ × ℤ` into `ℂ`. -/
noncomputable def ziToC (c : ZI) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * Complex.I

/-- Convert `List ZI` to `Polynomial ℂ`. -/
noncomputable def ziPolyToC : List ZI → Polynomial ℂ
  | [] => 0
  | c :: rest => C (ziToC c) + X * ziPolyToC rest

theorem ziToC_add (x y : ZI) : ziToC (ziAdd x y) = ziToC x + ziToC y := by
  simp [ziToC, ziAdd]; ring

theorem ziToC_sub (x y : ZI) : ziToC (ziSub x y) = ziToC x - ziToC y := by
  simp [ziToC, ziSub]; ring

theorem ziToC_mul (x y : ZI) : ziToC (ziMul x y) = ziToC x * ziToC y := by
  simp only [ziToC, ziMul]; push_cast
  linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * Complex.I_sq

theorem ziToC_conj (x : ZI) : ziToC (ziConj x) = conj (ziToC x) := by
  simp [ziToC, ziConj]

theorem ziToC_scaleZ (s : ℤ) (x : ZI) : ziToC (ziScaleZ s x) = (s : ℂ) * ziToC x := by
  simp [ziToC, ziScaleZ]; ring

theorem ziToC_norm_sq (x : ZI) : ‖ziToC x‖ ^ 2 = (ziNormSq x : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [ziToC, ziNormSq, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero]
  push_cast; ring

theorem ziPolyToC_coeff (cs : List ZI) (k : ℕ) :
    (ziPolyToC cs).coeff k = ziToC (cs.getD k (0, 0)) := by
  induction cs generalizing k with
  | nil => simp [ziPolyToC, ziToC]
  | cons c rest ih =>
    cases k with
    | zero => simp [ziPolyToC]
    | succ k =>
      simp only [ziPolyToC, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
        zero_add, List.getD_cons_succ, ih]

theorem ziPolyToC_natDegree_le (cs : List ZI) : (ziPolyToC cs).natDegree ≤ cs.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [ziPolyToC_coeff]
  have hge : cs.length ≤ k := by omega
  have hget : cs.getD k (0, 0) = (0, 0) := by
    unfold List.getD; rw [List.getElem?_eq_none hge]; rfl
  rw [hget]; simp [ziToC]

theorem ziPolyToC_natDegree_eq (cs : List ZI) (hne : cs ≠ []) (hlast : ziToC cs.getLast! ≠ 0) :
    (ziPolyToC cs).natDegree = cs.length - 1 ∧
      (ziPolyToC cs).leadingCoeff = ziToC cs.getLast! := by
  have hcoeff : (ziPolyToC cs).coeff (cs.length - 1) = ziToC cs.getLast! := by
    rw [ziPolyToC_coeff, list_getD_last_eq cs hne (0, 0)]
  have hge : cs.length - 1 ≤ (ziPolyToC cs).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ hlast)
  have hdeg : (ziPolyToC cs).natDegree = cs.length - 1 := le_antisymm (ziPolyToC_natDegree_le cs) hge
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff]⟩

theorem ziPolyToC_add (p q : List ZI) :
    ziPolyToC (ziPolyAdd p q) = ziPolyToC p + ziPolyToC q := by
  induction p generalizing q with
  | nil => simp [ziPolyAdd, ziPolyToC]
  | cons a p ih =>
    cases q with
    | nil => simp [ziPolyAdd, ziPolyToC]
    | cons b q => simp only [ziPolyAdd, ziPolyToC, ih, ziToC_add, map_add]; ring

theorem ziPolyToC_scale (c : ZI) (p : List ZI) :
    ziPolyToC (ziPolyScale c p) = C (ziToC c) * ziPolyToC p := by
  induction p with
  | nil => simp [ziPolyScale, ziPolyToC]
  | cons a p ih =>
    unfold ziPolyScale at ih ⊢
    simp only [List.map_cons, ziPolyToC, ih, ziToC_mul, map_mul]; ring

theorem ziPolyToC_scaleZ (s : ℤ) (p : List ZI) :
    ziPolyToC (ziPolyScaleZ s p) = C (s : ℂ) * ziPolyToC p := by
  induction p with
  | nil => simp [ziPolyScaleZ, ziPolyToC]
  | cons a p ih =>
    unfold ziPolyScaleZ at ih ⊢
    simp only [List.map_cons, ziPolyToC, ih, ziToC_scaleZ, map_mul]; ring

theorem ziPolyToC_mul (p q : List ZI) :
    ziPolyToC (ziPolyMul p q) = ziPolyToC p * ziPolyToC q := by
  induction p with
  | nil => simp [ziPolyMul, ziPolyToC]
  | cons a p ih =>
    simp only [ziPolyMul, ziPolyToC_add, ziPolyToC_scale, ziPolyToC, ih, ziToC,
      Int.cast_zero, zero_mul, add_zero, map_zero, zero_add]
    ring

theorem ziPolyToC_pow (p : List ZI) (m : ℕ) :
    ziPolyToC (ziPolyPow p m) = (ziPolyToC p) ^ m := by
  induction m with
  | zero => simp [ziPolyPow, ziPolyToC, ziToC]
  | succ m ih => simp [ziPolyPow, ziPolyToC_mul, ih, pow_succ']

theorem ziDerivAux_getD (k : ℕ) (cs : List ZI) (i : ℕ) :
    (ziDerivAux k cs).getD i (0, 0) = ziScaleZ ((k + i : ℕ) : ℤ) (cs.getD i (0, 0)) := by
  induction cs generalizing k i with
  | nil => simp [ziDerivAux, ziScaleZ]
  | cons c rest ih =>
    cases i with
    | zero => simp [ziDerivAux]
    | succ i =>
      simp only [ziDerivAux, List.getD_cons_succ, ih, ziScaleZ]
      ext <;> push_cast <;> ring

theorem ziPolyToC_deriv (cs : List ZI) :
    (ziPolyToC cs).derivative = ziPolyToC (ziDeriv cs) := by
  ext k
  rw [Polynomial.coeff_derivative, ziPolyToC_coeff, ziPolyToC_coeff]
  cases cs with
  | nil => simp [ziDeriv, ziToC]
  | cons c rest =>
    simp only [ziDeriv, List.getD_cons_succ, ziDerivAux_getD, ziToC_scaleZ]
    push_cast; ring

theorem ziHomogEval_eq (cs : List ZI) (aN aD : ℤ) (haD : (aD : ℂ) ≠ 0) :
    ziToC (ziHomogEval cs aN aD) =
      (aD : ℂ) ^ (cs.length - 1) * (ziPolyToC cs).eval ((aN : ℂ) / (aD : ℂ)) := by
  induction cs with
  | nil => simp [ziHomogEval, ziPolyToC, ziToC]
  | cons c rest ih =>
    cases rest with
    | nil => simp [ziHomogEval, ziPolyToC]
    | cons c1 rest1 =>
      simp only [ziHomogEval, ziPolyToC, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, List.length_cons, Nat.add_sub_cancel, ziToC_add, ziToC_scaleZ] at ih ⊢
      push_cast
      rw [ih]
      field_simp [haD]
      ring

theorem ziSchurCohnStep_sound {cs nxt : List ZI} {divK : ℤ}
    (hstep : ziSchurCohnStep cs divK = some nxt) :
    2 ≤ cs.length ∧ nxt.length = cs.length - 1 ∧ 0 < divK ∧
      ‖(ziPolyToC cs).coeff 0‖ < ‖(ziPolyToC cs).coeff (cs.length - 1)‖ ∧
      X * (C (divK : ℂ) * ziPolyToC nxt) =
        C (conj ((ziPolyToC cs).coeff (cs.length - 1))) * ziPolyToC cs -
          C ((ziPolyToC cs).coeff 0) * polyRev (cs.length - 1) (ziPolyToC cs) := by
  cases cs with
  | nil => simp [ziSchurCohnStep] at hstep
  | cons a0 rest =>
    cases rest with
    | nil => simp [ziSchurCohnStep] at hstep
    | cons a1 rest1 =>
      simp only [ziSchurCohnStep] at hstep
      set L := a0 :: a1 :: rest1
      set an := (a1 :: rest1).getLast!
      split_ifs at hstep with hcond hdiv
      · injection hstep with hnxt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hlt_sq, hdiv_pos⟩
        simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hdiv
        set raw := (List.zipWith (fun c r => ziSub (ziMul (ziConj an) c) (ziMul a0 r)) L (L.reverse.map ziConj)).tail
        have hL_len : L.length = rest1.length + 2 := by simp [L]
        have hraw_len : raw.length = L.length - 1 := by
          simp [raw, List.length_tail, List.length_zipWith, List.length_reverse]
        have hnxt_len : nxt.length = L.length - 1 := by rw [← hnxt]; simp [hraw_len]
        have hL_ne : L ≠ [] := List.cons_ne_nil _ _
        have hlast_eq : L.getLast! = an := by simp [L, an]
        have hcoeff_last : (ziPolyToC L).coeff (L.length - 1) = ziToC an := by
          rw [ziPolyToC_coeff, list_getD_last_eq L hL_ne (0, 0), hlast_eq]
        have hcoeff_0 : (ziPolyToC L).coeff 0 = ziToC a0 := by
          rw [ziPolyToC_coeff]; simp [L]
        have hlt_norm : ‖(ziPolyToC L).coeff 0‖ < ‖(ziPolyToC L).coeff (L.length - 1)‖ := by
          rw [hcoeff_0, hcoeff_last]
          have h1 : ‖ziToC a0‖ ^ 2 < ‖ziToC an‖ ^ 2 := by
            rw [ziToC_norm_sq, ziToC_norm_sq]; exact_mod_cast hlt_sq
          nlinarith [norm_nonneg (ziToC a0), norm_nonneg (ziToC an)]
        refine ⟨by omega, hnxt_len, hdiv_pos, hlt_norm, ?_⟩
        ext k
        cases k with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, hcoeff_last, hcoeff_0, polyRev_coeff]
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hcoeff_last]
          ring
        | succ k =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hcoeff_last, hcoeff_0, polyRev_coeff,
            ziPolyToC_coeff, ziPolyToC_coeff]
          by_cases hk : k + 1 ≤ L.length - 1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), ziPolyToC_coeff]
            have hk_lt_raw : k < raw.length := by omega
            have hk1_lt_L : k + 1 < L.length := by omega
            have hnxt_get : nxt.getD k (0, 0) = (raw[k].1 / divK, raw[k].2 / divK) := by
              rw [← hnxt]
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hk_lt_raw]
            have hraw_mod := hdiv raw[k] (List.getElem_mem hk_lt_raw)
            have hmul1 : divK * (raw[k].1 / divK) = raw[k].1 := by
              have := Int.mul_ediv_add_emod raw[k].1 divK; omega
            have hmul2 : divK * (raw[k].2 / divK) = raw[k].2 := by
              have := Int.mul_ediv_add_emod raw[k].2 divK; omega
            have hraw_val : raw[k] = ziSub (ziMul (ziConj an) L[k + 1])
                (ziMul a0 (ziConj L[L.length - 1 - (k + 1)])) := by
              have hrev_idx : (L.reverse.map ziConj)[k + 1]'(by simpa using hk1_lt_L) =
                  ziConj L[L.length - 1 - (k + 1)] := by
                rw [List.getElem_map, List.getElem_reverse]
              simp only [raw, List.getElem_tail, List.getElem_zipWith, hrev_idx]
            have hLk1 : L.getD (k + 1) (0, 0) = L[k + 1] := by
              simp [List.getD, List.getElem?_eq_getElem hk1_lt_L]
            have hLsub : L.getD (L.length - 1 - (k + 1)) (0, 0) = L[L.length - 1 - (k + 1)] := by
              have hlt' : L.length - 1 - (k + 1) < L.length := by omega
              simp [List.getD, List.getElem?_eq_getElem hlt']
            rw [hnxt_get, hLk1, hLsub]
            have hscale : (divK : ℂ) * ziToC (raw[k].1 / divK, raw[k].2 / divK) = ziToC raw[k] := by
              rw [← ziToC_scaleZ]; simp only [ziScaleZ, hmul1, hmul2]
            rw [hscale, hraw_val, ziToC_sub, ziToC_mul, ziToC_mul, ziToC_conj, ziToC_conj]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
            have hge_nxt : nxt.length ≤ k := by omega
            have hge_L : L.length ≤ k + 1 := by omega
            have h1 : nxt.getD k (0, 0) = (0, 0) := by unfold List.getD; rw [List.getElem?_eq_none hge_nxt]; rfl
            have h2 : L.getD (k + 1) (0, 0) = (0, 0) := by unfold List.getD; rw [List.getElem?_eq_none hge_L]; rfl
            rw [h1, h2]; simp [ziToC]

theorem ziSchurCohnLoop_sound :
    ∀ (fuel : ℕ) (cs : List ZI) (stepIdx : ℕ) (prevLead : ℤ),
      ziSchurCohnLoop fuel cs stepIdx prevLead = true →
      ∀ z : ℂ, (ziPolyToC cs).eval z = 0 → ‖z‖ < 1 := by
  intro fuel
  induction fuel with
  | zero => intro cs s pl h; simp [ziSchurCohnLoop] at h
  | succ fuel ih =>
    intro cs stepIdx prevLead hchk
    cases cs with
    | nil => simp [ziSchurCohnLoop] at hchk
    | cons a0 rest =>
      cases rest with
      | nil =>
        simp only [ziSchurCohnLoop, decide_eq_true_eq] at hchk
        intro z hz
        simp only [ziPolyToC, Polynomial.eval_C, mul_zero, add_zero] at hz
        have hpos : (0 : ℝ) < ‖ziToC a0‖ ^ 2 := by rw [ziToC_norm_sq]; exact_mod_cast hchk
        have hne : ziToC a0 ≠ 0 := by intro h; rw [h, norm_zero] at hpos; norm_num at hpos
        exact absurd hz hne
      | cons a1 rest1 =>
        unfold ziSchurCohnLoop at hchk
        dsimp only at hchk
        set L := a0 :: a1 :: rest1
        cases hstep : ziSchurCohnStep L (if stepIdx < 2 then 1 else prevLead) with
        | none => rw [hstep] at hchk; simp at hchk
        | some nxt =>
          rw [hstep] at hchk
          obtain ⟨hlen, _, hdiv_pos, hlt, hq_eq⟩ := ziSchurCohnStep_sound hstep
          have hnxt_roots := ih nxt (stepIdx + 1) (if stepIdx ≥ 1 then L.getLast!.1 else 1) hchk
          have hscaled_roots : ∀ z : ℂ,
              (C ((if stepIdx < 2 then 1 else prevLead : ℤ) : ℂ) * ziPolyToC nxt).eval z = 0 → ‖z‖ < 1 := by
            intro z hz
            simp only [Polynomial.eval_mul, Polynomial.eval_C] at hz
            have hdiv_ne : ((if stepIdx < 2 then 1 else prevLead : ℤ) : ℂ) ≠ 0 :=
              Int.cast_ne_zero.mpr hdiv_pos.ne'
            exact hnxt_roots z ((mul_eq_zero.mp hz).resolve_left hdiv_ne)
          exact schurCohn_step_open_disk (d := L.length - 1) (by omega) (ziPolyToC_natDegree_le L)
            hlt hq_eq hscaled_roots

theorem ziSchurCohnCheck_sound {cs : List ZI} (h : ziSchurCohnCheck cs = true) :
    ∀ z : ℂ, (ziPolyToC cs).eval z = 0 → ‖z‖ < 1 :=
  ziSchurCohnLoop_sound cs.length cs 0 1 h

private theorem ziFacProd_eval_zero {wD : ℤ} {facs : List (ℤ × ℤ × ℕ)} {ζ : ℂ}
    (hzero : (ziPolyToC (ziFacProd wD facs)).eval ζ = 0) :
    ∃ rx ry m, (rx, ry, m) ∈ facs ∧ (wD : ℂ) * ζ = (rx : ℂ) + (ry : ℂ) * Complex.I := by
  have hfold : ∀ (init : List ZI) (fs : List (ℤ × ℤ × ℕ)),
      (ziPolyToC (fs.foldl (fun acc (rx, ry, m) => ziPolyMul acc (ziPolyPow (ziLinFacPoly wD rx ry) m)) init)).eval ζ = 0 →
      (ziPolyToC init).eval ζ = 0 ∨
        ∃ rx ry m, (rx, ry, m) ∈ fs ∧ (wD : ℂ) * ζ = (rx : ℂ) + (ry : ℂ) * Complex.I := by
    intro init fs
    induction fs generalizing init with
    | nil => intro h; exact Or.inl h
    | cons hd tl ih =>
      rcases hd with ⟨rx, ry, m⟩
      intro h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨rx', ry', m', hmem, heq⟩
      · rw [ziPolyToC_mul, ziPolyToC_pow, Polynomial.eval_mul, Polynomial.eval_pow] at h1
        rcases mul_eq_zero.mp h1 with hi | hpow
        · exact Or.inl hi
        · right
          have hlin : (ziPolyToC (ziLinFacPoly wD rx ry)).eval ζ = 0 := eq_zero_of_pow_eq_zero hpow
          simp only [ziLinFacPoly, ziPolyToC, ziToC, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X, mul_zero, add_zero] at hlin
          push_cast at hlin
          exact ⟨rx, ry, m, List.mem_cons_self, by linear_combination hlin⟩
      · exact Or.inr ⟨rx', ry', m', List.mem_cons_of_mem _ hmem, heq⟩
  rcases hfold [(1, 0)] facs hzero with h1 | hfac
  · simp [ziPolyToC, ziToC] at h1
  · exact hfac

/-- Unified pure-kernel soundness theorem for general Gaussian-integer `ℚ[i][z]` witnesses
(including non-conjugate polynomials with genuinely nonreal coefficients!). -/
theorem qiWitness_upper_bound {deg : ℕ} {aN aD rN rD wD : ℤ} {cs : List ZI}
    {facs : List (ℤ × ℤ × ℕ)}
    (hcert : checkQIWitness deg aN aD rN rD wD cs facs = true) :
    ∃ p : Polynomial ℂ,
      HasUnitDiskRoots p deg ((aN : ℝ) / (aD : ℝ)) ∧
      (∀ ζ : ℂ, p.derivative.IsRoot ζ → (rN : ℝ) / (rD : ℝ) ≤ ‖ζ - (((aN : ℝ) / (aD : ℝ)) : ℂ)‖) ∧
      (cs.any (fun c => c.2 != 0) = true → ∃ k : ℕ, (p.coeff k).im ≠ 0) ∧
      (∀ c : ℝ, IsValidSendovGapConst deg c →
        c ≤ (1 - (rN : ℝ) / (rD : ℝ)) / (((aN : ℝ) / (aD : ℝ)) * (1 - (aN : ℝ) / (aD : ℝ)))) := by
  unfold checkQIWitness at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdeg2, hcs_len⟩, hlead_pos⟩, hlead_im⟩, haN_pos⟩, haN_lt⟩,
    hrN_pos⟩, hrD_pos⟩, hwD_pos⟩, hhomog⟩, hsc⟩, _hdLen⟩, _hfLen⟩, hdLead_pos⟩, hdLead_im⟩,
    hfLead_pos⟩, _hfLead_im⟩, hderiv_eq⟩, hfac_dist⟩
  have haD_pos : 0 < aD := lt_trans haN_pos haN_lt
  have haD_posR : (0 : ℝ) < aD := Int.cast_pos.mpr haD_pos
  have hrD_posR : (0 : ℝ) < rD := Int.cast_pos.mpr hrD_pos
  have hwD_posR : (0 : ℝ) < wD := Int.cast_pos.mpr hwD_pos
  have hlead_eqC : ziToC cs.getLast! = (cs.getLast!.1 : ℂ) := by
    simp only [ziToC, hlead_im, Int.cast_zero, zero_mul, add_zero]
  have hlead_neC : ziToC cs.getLast! ≠ 0 := by
    rw [hlead_eqC]; exact Int.cast_ne_zero.mpr hlead_pos.ne'
  set a : ℝ := (aN : ℝ) / (aD : ℝ)
  set R_lo : ℝ := (rN : ℝ) / (rD : ℝ)
  have ha0 : 0 < a := div_pos (Int.cast_pos.mpr haN_pos) haD_posR
  have ha1 : a < 1 := (div_lt_one haD_posR).mpr (Int.cast_lt.mpr haN_lt)
  have hR_pos : 0 < R_lo := div_pos (Int.cast_pos.mpr hrN_pos) hrD_posR
  set p : Polynomial ℂ := C ((cs.getLast!.1 : ℂ)⁻¹) * ziPolyToC cs
  have hcs_ne : cs ≠ [] := by intro h; rw [h] at hcs_len; simp at hcs_len
  obtain ⟨hndeg, hlc⟩ := ziPolyToC_natDegree_eq cs hcs_ne hlead_neC
  have hlc_real : (ziPolyToC cs).leadingCoeff = (cs.getLast!.1 : ℂ) := hlc.trans hlead_eqC
  have hlead1_ne : (cs.getLast!.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hlead_pos.ne'
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_real, inv_mul_cancel₀ hlead1_ne]
  have hp_deg : p.natDegree = deg := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlead1_ne), hndeg, hcs_len]; omega
  have hp_roots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1 := by
    intro z hz
    rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hlead1_ne)
    exact (ziSchurCohnCheck_sound hsc z h0).le
  have hp_root_a : p.IsRoot (a : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C]
    have ha_eq : (a : ℂ) = (aN : ℂ) / (aD : ℂ) := by simp [a]
    have hev := ziHomogEval_eq cs aN aD (Int.cast_ne_zero.mpr haD_pos.ne')
    rw [hhomog] at hev; simp only [ziToC, Int.cast_zero, zero_mul, add_zero] at hev
    have hpow_ne : (aD : ℂ) ^ (cs.length - 1) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr haD_pos.ne')
    have h0 : (ziPolyToC cs).eval (a : ℂ) = 0 := by
      rw [ha_eq]; exact (mul_eq_zero.mp hev.symm).resolve_left hpow_ne
    rw [h0, mul_zero]
  have hp_ud : HasUnitDiskRoots p deg a :=
    ⟨hp_monic, hp_deg, hdeg2, ha0.le, ha1.le, hp_root_a, hp_roots⟩
  have hcrit_lb : ∀ ζ : ℂ, p.derivative.IsRoot ζ → R_lo ≤ ‖ζ - (a : ℂ)‖ := by
    intro ζ hζ
    rw [Polynomial.IsRoot, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at hζ
    have hd0 : (ziPolyToC cs).derivative.eval ζ = 0 :=
      (mul_eq_zero.mp hζ).resolve_left (inv_ne_zero hlead1_ne)
    rw [ziPolyToC_deriv] at hd0
    have hfp0 : (ziPolyToC (ziFacProd wD facs)).eval ζ = 0 := by
      have hpoly := congrArg ziPolyToC hderiv_eq
      rw [ziPolyToC_scaleZ, ziPolyToC_scaleZ] at hpoly
      have hev := congrArg (Polynomial.eval ζ) hpoly
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hd0, mul_zero] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (Int.cast_ne_zero.mpr hdLead_pos.ne')
    obtain ⟨rx, ry, m, hmem, heq⟩ := ziFacProd_eval_zero hfp0
    have hineq : rN * rN * (wD * aD) * (wD * aD) ≤
        rD * rD * ((rx * aD - aN * wD) * (rx * aD - aN * wD) + (ry * aD) * (ry * aD)) :=
      hfac_dist (rx, ry, m) hmem
    have hζ_eq : ζ = ((rx : ℝ) / (wD : ℝ) : ℂ) + ((ry : ℝ) / (wD : ℝ) : ℂ) * Complex.I := by
      have hwC : (wD : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hwD_pos.ne'
      apply mul_left_cancel₀ hwC; rw [heq]; push_cast; field_simp [hwC]
    have hnorm_sq : ‖ζ - (a : ℂ)‖ ^ 2 =
        ((rx : ℝ) / (wD : ℝ) - a) ^ 2 + ((ry : ℝ) / (wD : ℝ)) ^ 2 := by
      rw [hζ_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hsq_le : R_lo ^ 2 ≤ ‖ζ - (a : ℂ)‖ ^ 2 := by
      rw [hnorm_sq]
      have hineqR : (rN : ℝ) * rN * (wD * aD) * (wD * aD) ≤
          (rD : ℝ) * rD * ((rx * aD - aN * wD) * (rx * aD - aN * wD) + (ry * aD) * (ry * aD)) := by
        exact_mod_cast hineq
      have hden : 0 < ((rD : ℝ) * wD * aD) ^ 2 := by positivity
      rw [show R_lo ^ 2 = ((rN : ℝ) ^ 2 * (wD * aD) ^ 2) / ((rD : ℝ) * wD * aD) ^ 2 by
        simp only [R_lo]; field_simp [hrD_posR.ne', hwD_posR.ne', haD_posR.ne']]
      rw [show ((rx : ℝ) / (wD : ℝ) - a) ^ 2 + ((ry : ℝ) / (wD : ℝ)) ^ 2 =
          ((rD : ℝ) ^ 2 * ((rx * aD - aN * wD) ^ 2 + (ry * aD) ^ 2)) / ((rD : ℝ) * wD * aD) ^ 2 by
        simp only [a]; field_simp [hrD_posR.ne', hwD_posR.ne', haD_posR.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    nlinarith [norm_nonneg (ζ - (a : ℂ)), hR_pos]
  refine ⟨p, hp_ud, by intro ζ hζ; simpa only [a, Complex.ofReal_div] using hcrit_lb ζ hζ, ?_, ?_⟩
  · intro hany
    simp only [List.any_eq_true, bne_iff_ne, ne_eq] at hany
    obtain ⟨c, hc_mem, hc_im⟩ := hany
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hc_mem
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_C_mul, ziPolyToC_coeff]
    have hget : cs.getD k (0, 0) = c := by
      simp [List.getD, List.getElem?_eq_getElem hk_lt, hk_eq]
    rw [hget]
    have hreal : ((cs.getLast!.1 : ℂ)⁻¹) = (((cs.getLast!.1 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal]
    simp only [ziToC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.intCast_im, Complex.intCast_re, Complex.I_im, Complex.I_re, zero_mul, zero_add, add_zero,
      mul_one, mul_zero]
    exact mul_ne_zero (inv_ne_zero (Int.cast_ne_zero.mpr hlead_pos.ne')) (Int.cast_ne_zero.mpr hc_im)
  · intro c hc
    obtain ⟨ζ, hζ_root, hζ_dist⟩ := hc p a hp_ud
    have hle : R_lo ≤ 1 - c * a * (1 - a) := (hcrit_lb ζ hζ_root).trans hζ_dist
    have hden : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
    rw [le_div_iff₀ hden]
    linarith

/-! ## Section 4: All 11 Certified Upper Bounds (`AS10` Theorem 3) -/

/-- `n = 4` exact upper bound: `c_4 ≤ 3077500 / 8630697 ≈ 0.356576`. -/
theorem miller_upper_n4 : ∀ c : ℝ, IsValidSendovGapConst 4 c → c ≤ 3077500 / 8630697 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n4 c hc
  norm_num at h; exact h

/-- `n = 5` exact upper bound: `c_5 ≤ 318000 / 999799 ≈ 0.318064 < 1 / 3`. -/
theorem miller_upper_n5 : ∀ c : ℝ, IsValidSendovGapConst 5 c → c ≤ 318000 / 999799 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n5 c hc
  norm_num at h; exact h

/-- `n = 6` exact upper bound: `c_6 ≤ 96250 / 262461 ≈ 0.366721`. -/
theorem miller_upper_n6 : ∀ c : ℝ, IsValidSendovGapConst 6 c → c ≤ 96250 / 262461 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n6 c hc
  norm_num at h; exact h

/-- `n = 8` exact upper bound: `c_8 ≤ 213125 / 621072 ≈ 0.343157`. -/
theorem miller_upper_n8 : ∀ c : ℝ, IsValidSendovGapConst 8 c → c ≤ 213125 / 621072 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n8 c hc
  norm_num at h; exact h

/-- `n = 11` exact upper bound: `c_11 ≤ 1056975 / 3253639 ≈ 0.324859 < 1 / 3`. -/
theorem miller_upper_n11 : ∀ c : ℝ, IsValidSendovGapConst 11 c → c ≤ 1056975 / 3253639 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n11 c hc
  norm_num at h; exact h

/-- `n = 12` exact real-coefficient upper bound: `c_12 ≤ 690425 / 2092479 ≈ 0.329956 < 1 / 3`. -/
theorem miller_upper_n12 : ∀ c : ℝ, IsValidSendovGapConst 12 c → c ≤ 690425 / 2092479 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n12 c hc
  norm_num at h; exact h

/-- `n = 15` exact upper bound: `c_15 ≤ 7150 / 22899 ≈ 0.312241 < 1 / 3`. -/
theorem miller_upper_n15 : ∀ c : ℝ, IsValidSendovGapConst 15 c → c ≤ 7150 / 22899 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n15 c hc
  norm_num at h; exact h

/-- `n = 20` exact upper bound: `c_20 ≤ 835000 / 2749359 ≈ 0.303707 < 1 / 3`. -/
theorem miller_upper_n20 : ∀ c : ℝ, IsValidSendovGapConst 20 c → c ≤ 835000 / 2749359 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n20 c hc
  norm_num at h; exact h

/-- `n = 25` exact upper bound: `c_25 ≤ 27086 / 92391 ≈ 0.293167 < 3 / 10`. -/
theorem miller_upper_n25 : ∀ c : ℝ, IsValidSendovGapConst 25 c → c ≤ 27086 / 92391 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n25 c hc
  norm_num at h; exact h

/-- `n = 30` exact upper bound: `c_30 ≤ 7600 / 26477 ≈ 0.287042 < 3 / 10`. -/
theorem miller_upper_n30 : ∀ c : ℝ, IsValidSendovGapConst 30 c → c ≤ 7600 / 26477 := by
  intro c hc
  have h := realWitness_upper_bound miller_cert_n30 c hc
  norm_num at h; exact h

/-- `n = 12` non-conjugate nonreal `ℚ[i][z]` witness:
certifies a genuinely nonreal complex degree-12 polynomial (`∃ k, (p.coeff k).im ≠ 0`) with
all 12 roots in the open unit disk, root `a = 789 / 800`, and every critical point at distance
`≥ 198969 / 200000` from `a` (yielding `c_12 ≤ 16496 / 43395`). -/
theorem miller_nonconj_qi_n12 :
    ∃ p : Polynomial ℂ,
      HasUnitDiskRoots p 12 (789 / 800) ∧
      (∃ k : ℕ, (p.coeff k).im ≠ 0) ∧
      (∀ ζ : ℂ, p.derivative.IsRoot ζ → (198969 / 200000 : ℝ) ≤ ‖ζ - ((789 / 800 : ℝ) : ℂ)‖) ∧
      (∀ c : ℝ, IsValidSendovGapConst 12 c → c ≤ 16496 / 43395) := by
  obtain ⟨p, hud, hcrit, hnonreal, hbound⟩ := qiWitness_upper_bound miller_cert_n12_qi
  refine ⟨p, ?_, hnonreal miller_cert_n12_qi_nonreal, ?_, ?_⟩
  · simpa using hud
  · simpa using hcrit
  · intro c hc
    have h := hbound c hc
    norm_num at h; exact h

/-! ## Section 5: Unconditional Refutation & Separation Theorems -/

/-- Unconditional refutation of universal `c_n ≥ 1 / 3` (already refuted at `n = 5`, where
`c_5 ≤ 318000 / 999799 < 1 / 3`). -/
theorem refute_universal_one_third : ¬ (∀ n ≥ 3, IsValidSendovGapConst n (1 / 3)) := by
  intro hall
  have h5 := miller_upper_n5 (1 / 3) (hall 5 (by omega))
  norm_num at h5

/-- Unconditional refutation of Miller's 2004 conjecture `c_n ≥ 3 / 10` for all `n ≥ 2`
(refuted at `n = 25` and `n = 30`, where `c_30 ≤ 7600 / 26477 < 3 / 10`). -/
theorem refute_miller_2004_three_tenths : ¬ (∀ n ≥ 2, IsValidSendovGapConst n (3 / 10)) := by
  intro hall
  have h30 := miller_upper_n30 (3 / 10) (hall 30 (by omega))
  norm_num at h30

/-- Unconditional two-sided quartic sandwich: `31 / 100 ≤ c_4 ≤ 3077500 / 8630697`. -/
theorem quartic_two_sided_sandwich :
    IsValidSendovGapConst 4 (31 / 100) ∧
      (∀ c : ℝ, IsValidSendovGapConst 4 c → c ≤ 3077500 / 8630697) :=
  ⟨quartic_sendov_gap_31_100, miller_upper_n4⟩

/-- **Combined Unconditional Separation Theorem (`AS10` Theorems 2 + 3):**
`c_30 ≤ 7600 / 26477 < 3 / 10 < 31 / 100 ≤ c_4` — unconditionally proving in the Lean 4 kernel
that complex quartics strictly beat Miller's 2004 constant `3/10` while degree 30 (and degree 25)
strictly fall below `3/10`. -/
theorem unconditional_separation_c30_lt_3_10_lt_31_100_le_c4 :
    (∀ c : ℝ, IsValidSendovGapConst 30 c → c ≤ 7600 / 26477) ∧
      (∀ c : ℝ, IsValidSendovGapConst 25 c → c ≤ 27086 / 92391) ∧
      (7600 / 26477 : ℝ) < 27086 / 92391 ∧
      (27086 / 92391 : ℝ) < 3 / 10 ∧
      (3 / 10 : ℝ) < 31 / 100 ∧
      IsValidSendovGapConst 4 (31 / 100) :=
  ⟨miller_upper_n30, miller_upper_n25, by norm_num, by norm_num, by norm_num,
    quartic_sendov_gap_31_100⟩

end SendovGap
