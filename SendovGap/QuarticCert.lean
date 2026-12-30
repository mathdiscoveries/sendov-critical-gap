/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap.Basic

public import Mathlib.Tactic.LinearCombination

/-!
# SendovGap.QuarticCert

Zero-GCD scaled-integer polynomial engine (`SPoly`) and pure-kernel Bernstein
certificates for the `12` rational subintervals (`384` Bernstein checks) of
Theorem 1.3 (`c_4 ≥ 31 / 100`).

Every certificate check is executed strictly inside the Lean 4 kernel via `decide`
(zero `native_decide`, zero `sorry`, zero custom axioms).
-/

@[expose] public section

namespace SendovGap

/-! ## Scaled Integer Polynomial Engine (`SPoly`, Zero GCD) -/

/-- A rational univariate polynomial represented as `num(x) / den`. The structure allows any integer `den`. The certificate checks test `den > 0`. `SPoly.eval_add` and `SPoly.eval_sub` require both input denominators to be positive. `SPoly.eval_ofRat` and `SPoly.eval_mul` have no positivity hypothesis. -/
structure SPoly where
  num : List ℤ
  den : ℤ
  deriving Repr, DecidableEq

/-- Real evaluation of an `SPoly`: `zPolyEval p.num x / p.den`. -/
noncomputable def SPoly.eval (p : SPoly) (x : ℝ) : ℝ :=
  zPolyEval p.num x / (p.den : ℝ)

def SPoly.ofInt (c : ℤ) : SPoly := ⟨[c], 1⟩

def SPoly.ofRat (n d : ℤ) : SPoly := ⟨[n], d⟩

def SPoly.varX : SPoly := ⟨[0, 1], 1⟩

def SPoly.add (p q : SPoly) : SPoly :=
  if p.den == q.den then
    ⟨zPolyTrim (zPolyAdd p.num q.num), p.den⟩
  else if p.den % q.den == 0 then
    ⟨zPolyTrim (zPolyAdd p.num (zPolyScale (p.den / q.den) q.num)), p.den⟩
  else if q.den % p.den == 0 then
    ⟨zPolyTrim (zPolyAdd (zPolyScale (q.den / p.den) p.num) q.num), q.den⟩
  else
    ⟨zPolyTrim (zPolyAdd (zPolyScale q.den p.num) (zPolyScale p.den q.num)), p.den * q.den⟩

def SPoly.scale (s : ℤ) (p : SPoly) : SPoly :=
  ⟨zPolyTrim (zPolyScale s p.num), p.den⟩

def SPoly.scaleQ (n d : ℤ) (p : SPoly) : SPoly :=
  ⟨zPolyTrim (zPolyScale n p.num), p.den * d⟩

def SPoly.sub (p q : SPoly) : SPoly :=
  p.add (q.scale (-1))

def SPoly.mul (p q : SPoly) : SPoly :=
  ⟨zPolyTrim (zPolyMul p.num q.num), p.den * q.den⟩

def SPoly.sq (p : SPoly) : SPoly := p.mul p

def SPoly.pow (p : SPoly) : ℕ → SPoly
  | 0 => SPoly.ofInt 1
  | n + 1 => p.mul (p.pow n)

/-- Pure-kernel strict positivity check on `[a0/den, a1/den]` (`den > 0`, `a0 < a1`). -/
def SPoly.posOn (p : SPoly) (a0 a1 den : ℤ) : Bool :=
  (p.den > 0) && zBernsteinPosOn p.num a0 a1 den

/-- Pure-kernel non-negativity check on `[a0/den, a1/den]` (`den > 0`, `a0 < a1`). -/
def SPoly.nonnegOn (p : SPoly) (a0 a1 den : ℤ) : Bool :=
  (p.den > 0) && zBernsteinNonnegOn p.num a0 a1 den

/-- Pure-kernel strict positivity check on `[a0/den, a1/den)` after dividing by `(1 - x)^k`. -/
def SPoly.div1mXPosOn (p : SPoly) (k : ℕ) (a0 a1 den : ℤ) : Bool :=
  let q := zPolyDiv1mX p.num k
  (p.den > 0) && (zPolyTrim (zPolyMul (zPolyPow [1, -1] k) q) == zPolyTrim p.num) &&
    zBernsteinPosOn q a0 a1 den

/-! ### Soundness Theorems for `SPoly` -/

theorem SPoly.eval_ofInt (c : ℤ) (x : ℝ) : (SPoly.ofInt c).eval x = (c : ℝ) := by
  simp [SPoly.eval, SPoly.ofInt, zPolyEval]

theorem SPoly.eval_ofRat (n d : ℤ) (x : ℝ) :
    (SPoly.ofRat n d).eval x = (n : ℝ) / (d : ℝ) := by
  simp [SPoly.eval, SPoly.ofRat, zPolyEval]

theorem SPoly.eval_varX (x : ℝ) : SPoly.varX.eval x = x := by
  simp [SPoly.eval, SPoly.varX, zPolyEval]

theorem SPoly.eval_scale (s : ℤ) (p : SPoly) (x : ℝ) :
    (p.scale s).eval x = (s : ℝ) * p.eval x := by
  simp only [SPoly.eval, SPoly.scale, zPolyEval_trim, zPolyEval_scale]
  ring

theorem SPoly.eval_scaleQ (n d : ℤ) (p : SPoly) (x : ℝ) :
    (p.scaleQ n d).eval x = ((n : ℝ) / (d : ℝ)) * p.eval x := by
  simp only [SPoly.eval, SPoly.scaleQ, zPolyEval_trim, zPolyEval_scale, Int.cast_mul]
  ring

theorem SPoly.eval_add (p q : SPoly) (hp : 0 < p.den) (hq : 0 < q.den) (x : ℝ) :
    (p.add q).eval x = p.eval x + q.eval x := by
  have hpR : (p.den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp.ne'
  have hqR : (q.den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq.ne'
  unfold SPoly.add
  split_ifs with h1 h2 h3
  · have heq : p.den = q.den := by simpa using h1
    simp only [SPoly.eval, zPolyEval_trim, zPolyEval_add, heq, add_div]
  · have hmod : p.den % q.den = 0 := by simpa using h2
    have hmul : q.den * (p.den / q.den) = p.den := by
      have h := Int.mul_ediv_add_emod p.den q.den
      omega
    have hmulR : (q.den : ℝ) * ((p.den / q.den : ℤ) : ℝ) = (p.den : ℝ) := by
      exact_mod_cast hmul
    simp only [SPoly.eval, zPolyEval_trim, zPolyEval_add, zPolyEval_scale]
    field_simp [hpR, hqR]
    linear_combination zPolyEval q.num x * hmulR
  · have hmod : q.den % p.den = 0 := by simpa using h3
    have hmul : p.den * (q.den / p.den) = q.den := by
      have h := Int.mul_ediv_add_emod q.den p.den
      omega
    have hmulR : (p.den : ℝ) * ((q.den / p.den : ℤ) : ℝ) = (q.den : ℝ) := by
      exact_mod_cast hmul
    simp only [SPoly.eval, zPolyEval_trim, zPolyEval_add, zPolyEval_scale]
    field_simp [hpR, hqR]
    linear_combination zPolyEval p.num x * hmulR
  · simp only [SPoly.eval, zPolyEval_trim, zPolyEval_add, zPolyEval_scale, Int.cast_mul]
    field_simp [hpR, hqR]

theorem SPoly.den_pos_add (p q : SPoly) (hp : 0 < p.den) (hq : 0 < q.den) :
    0 < (p.add q).den := by
  unfold SPoly.add
  split_ifs <;> positivity

theorem SPoly.den_pos_scale (s : ℤ) (p : SPoly) (hp : 0 < p.den) :
    0 < (p.scale s).den := hp

theorem SPoly.den_pos_scaleQ (n d : ℤ) (hd : 0 < d) (p : SPoly) (hp : 0 < p.den) :
    0 < (p.scaleQ n d).den := mul_pos hp hd

theorem SPoly.den_pos_sub (p q : SPoly) (hp : 0 < p.den) (hq : 0 < q.den) :
    0 < (p.sub q).den := SPoly.den_pos_add p (q.scale (-1)) hp hq

theorem SPoly.den_pos_mul (p q : SPoly) (hp : 0 < p.den) (hq : 0 < q.den) :
    0 < (p.mul q).den := mul_pos hp hq

theorem SPoly.den_pos_pow (p : SPoly) (hp : 0 < p.den) (n : ℕ) :
    0 < (p.pow n).den := by
  induction n with
  | zero => simp [SPoly.pow, SPoly.ofInt]
  | succ n ih => exact mul_pos hp ih

theorem SPoly.eval_sub (p q : SPoly) (hp : 0 < p.den) (hq : 0 < q.den) (x : ℝ) :
    (p.sub q).eval x = p.eval x - q.eval x := by
  rw [SPoly.sub, SPoly.eval_add p (q.scale (-1)) hp hq, SPoly.eval_scale]
  push_cast; ring

theorem SPoly.eval_mul (p q : SPoly) (x : ℝ) :
    (p.mul q).eval x = p.eval x * q.eval x := by
  simp only [SPoly.eval, SPoly.mul, zPolyEval_trim, zPolyEval_mul, Int.cast_mul]
  ring

theorem SPoly.eval_sq (p : SPoly) (x : ℝ) :
    p.sq.eval x = (p.eval x) ^ 2 := by
  rw [SPoly.sq, SPoly.eval_mul, _root_.sq]

theorem SPoly.eval_pow (p : SPoly) (n : ℕ) (x : ℝ) :
    (p.pow n).eval x = (p.eval x) ^ n := by
  induction n with
  | zero => simp [SPoly.pow, SPoly.eval_ofInt]
  | succ n ih => simp [SPoly.pow, SPoly.eval_mul, ih, pow_succ']

theorem SPoly.eval_pos_of_posOn (p : SPoly) (a0 a1 den : ℤ)
    (hden : 0 < den) (hord : a0 < a1) (hcert : p.posOn a0 a1 den = true)
    {x : ℝ} (hlo : (a0 : ℝ) / (den : ℝ) ≤ x) (hhi : x ≤ (a1 : ℝ) / (den : ℝ)) :
    0 < p.eval x := by
  simp only [SPoly.posOn, Bool.and_eq_true, decide_eq_true_eq] at hcert
  exact div_pos (zPolyEval_pos_of_zBernsteinPosOn p.num a0 a1 den hden hord hcert.2 hlo hhi)
    (Int.cast_pos.mpr hcert.1)

theorem SPoly.eval_nonneg_of_nonnegOn (p : SPoly) (a0 a1 den : ℤ)
    (hden : 0 < den) (hord : a0 < a1) (hcert : p.nonnegOn a0 a1 den = true)
    {x : ℝ} (hlo : (a0 : ℝ) / (den : ℝ) ≤ x) (hhi : x ≤ (a1 : ℝ) / (den : ℝ)) :
    0 ≤ p.eval x := by
  simp only [SPoly.nonnegOn, Bool.and_eq_true, decide_eq_true_eq] at hcert
  exact div_nonneg (zPolyEval_nonneg_of_zBernsteinNonnegOn p.num a0 a1 den hden hord hcert.2 hlo hhi)
    (Int.cast_pos.mpr hcert.1).le

theorem SPoly.eval_pos_of_div1mXPosOn (p : SPoly) (k : ℕ) (a0 a1 den : ℤ)
    (hden : 0 < den) (hord : a0 < a1) (hcert : p.div1mXPosOn k a0 a1 den = true)
    {x : ℝ} (hlo : (a0 : ℝ) / (den : ℝ) ≤ x) (hhi : x ≤ (a1 : ℝ) / (den : ℝ)) (hx1 : x < 1) :
    0 < p.eval x := by
  simp only [SPoly.div1mXPosOn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨hpden, hdiv⟩, hpos⟩
  have hfac := zPolyEval_of_div1mX_eq p.num (zPolyDiv1mX p.num k) k hdiv x
  have hqpos := zPolyEval_pos_of_zBernsteinPosOn (zPolyDiv1mX p.num k) a0 a1 den hden hord hpos hlo hhi
  have hnum : 0 < zPolyEval p.num x := by
    rw [hfac]; exact mul_pos (pow_pos (by linarith) k) hqpos
  exact div_pos hnum (Int.cast_pos.mpr hpden)

/-! ## Quartic `c = 31 / 100` Polynomial Builders (Exact Mirror of the Rational Quartic Certificate Verifier) -/

def q4_aP : SPoly := SPoly.varX
def q4_one : SPoly := SPoly.ofInt 1
def q4_oneMA : SPoly := ⟨[1, -1], 1⟩
def q4_oneMA2 : SPoly := ⟨[1, 0, -1], 1⟩
/-- `R(a) = 1 - (31/100) * a * (1 - a) = (100 - 31 a + 31 a^2) / 100`. -/
def q4_R : SPoly := ⟨[100, -31, 31], 100⟩

def q4_a2 : SPoly := q4_aP.pow 2
def q4_a3 : SPoly := q4_aP.pow 3
def q4_R2 : SPoly := q4_R.pow 2
def q4_R3 : SPoly := q4_R.pow 3

/-- Golden-Quartic coefficient polynomials `C0, C1, C2, D0, D1, D2, H0, H1, H2` at `c = 31/100`. -/
def q4_C0 : SPoly := (q4_R3.scale 4 |>.add (q4_a2.mul q4_R |>.scale 4)).sub
  ((q4_aP.mul q4_R2 |>.scale 6).add q4_a3)
def q4_C1 : SPoly := ((q4_aP.mul q4_R2 |>.scale 2).sub (q4_a2.mul q4_R |>.scaleQ 8 3)).add q4_a3
def q4_C2 : SPoly := (q4_a2.mul q4_R |>.scaleQ 4 3).sub q4_a3

def q4_D0 : SPoly := ((q4_R2.scale 6).sub (q4_aP.mul q4_R |>.scale 8)).add (q4_a2.scale 3)
def q4_D1 : SPoly := (q4_aP.mul q4_R |>.scaleQ 16 3).sub ((q4_R2.scale 2).add (q4_a2.scale 3))
def q4_D2 : SPoly := (q4_a2.scale 3).sub (q4_aP.mul q4_R |>.scaleQ 8 3)

def q4_H0 : SPoly := (q4_aP.scale 3).sub (q4_R.scale 4)
def q4_H1 : SPoly := (q4_R.scaleQ 8 3).sub (q4_aP.scale 3)
def q4_H2 : SPoly := (q4_aP.scale 3).sub (q4_R.scaleQ 4 3)

/-- Affine cut `xt_cut(a) = (x0 + x1 * a) / xden` and gap `d_cut(a) = 1 - xt_cut(a)`. -/
def q4_xtPoly (x0 x1 xden : ℤ) : SPoly := ⟨[x0, x1], xden⟩
def q4_dPoly (x0 x1 xden : ℤ) : SPoly := ⟨[xden - x0, -x1], xden⟩

/-- Degree-4 Polar secant margin polynomial:
`12 R^3 (1 - a^3) - (18 a^2 R^2 (1 - a^2) xt + 12 a R (1 - a^2)^2 (xt + (2/3)(1 - xt)^2) + 3 (1 - a^2)^3)`. -/
def q4_polarSecantMargin (x0 x1 xden : ℤ) : SPoly :=
  let xtP := q4_xtPoly x0 x1 xden
  let dP := q4_dPoly x0 x1 xden
  let om2_2 := q4_oneMA2.pow 2
  let om2_3 := q4_oneMA2.pow 3
  let lhs := (q4_R3.mul (q4_one.sub q4_a3)).scale 12
  let t1 := ((q4_a2.mul q4_R2).mul (q4_oneMA2.mul xtP)).scale 18
  let facD := xtP.add (dP.sq.scaleQ 2 3)
  let t2 := ((q4_aP.mul q4_R).mul (om2_2.mul facD)).scale 12
  let t3 := om2_3.scale 3
  lhs.sub (t1.add (t2.add t3))

/-- Pure-kernel check for Polar secant margin on `[a0/1000, a1/1000]` (with `(1-a)^2` div if `a1 = 1000`). -/
def checkPolarSecantQ4 (a0 a1 x0 x1 xden : ℤ) : Bool :=
  let margin := q4_polarSecantMargin x0 x1 xden
  let xtLoOk := (-xden * 1000 ≤ x0 * 1000 + x1 * a0) && (x0 * 1000 + x1 * a0 ≤ xden * 1000)
  let xtHiOk := (-xden * 1000 ≤ x0 * 1000 + x1 * a1) && (x0 * 1000 + x1 * a1 ≤ xden * 1000)
  (xden > 0) && xtLoOk && xtHiOk &&
    (if a1 == 1000 then margin.div1mXPosOn 2 a0 a1 1000 else margin.posOn a0 a1 1000)

/-- Origin channel polynomials at `n = 4`, `c = 31 / 100`. -/
def q4_A : SPoly := ⟨[1, 0, 3], 1⟩
def q4_BR : SPoly := q4_aP.mul ((q4_R2.scale 4).sub (SPoly.ofInt 3))
def q4_Dp : SPoly := (q4_A.mul q4_R).sub q4_BR
def q4_cJMargin : SPoly := (q4_Dp.scale 3).sub ((q4_aP.mul q4_R).scale 8)

def q4_originMargin (x0 x1 xden : ℤ) : SPoly :=
  let xtP := q4_xtPoly x0 x1 xden
  let dP := q4_dPoly x0 x1 xden
  let KR_num := q4_Dp.sq.add (((q4_A.mul q4_BR).mul q4_R).mul dP)
  let RI_orig := (((q4_R2.mul q4_a2).scale 6).sub (((q4_R.mul q4_a3).mul xtP).scale 8)).add
    ((q4_aP.pow 4).scale 3)
  let lhs := (q4_Dp.mul (q4_R.pow 4)).scale 4
  let rhs := KR_num.add (q4_Dp.mul RI_orig)
  lhs.sub rhs

/-- Pure-kernel check for a `polar_origin` piece `[a0/1000, a1/1000]`. -/
def checkPolarOriginPiece (a0 a1 x0 x1 xden : ℤ) : Bool :=
  checkPolarSecantQ4 a0 a1 x0 x1 xden &&
  q4_BR.nonnegOn a0 a1 1000 &&
  q4_Dp.posOn a0 a1 1000 &&
  q4_cJMargin.posOn a0 a1 1000 &&
  (q4_originMargin x0 x1 xden).posOn a0 a1 1000

/-! ### Golden-Quartic Case 2 & Case 1 Pure-Kernel Polynomial Checkers -/

abbrev SLin := SPoly × SPoly
abbrev SQuad := SPoly × SPoly × SPoly

def sLinMul (la lb : SLin) : SQuad :=
  (la.1.mul lb.1, (la.1.mul lb.2).add (la.2.mul lb.1), la.2.mul lb.2)

def sQuadAdd (qa qb : SQuad) : SQuad :=
  (qa.1.add qb.1, qa.2.1.add qb.2.1, qa.2.2.add qb.2.2)

def sQuadSub (qa qb : SQuad) : SQuad :=
  (qa.1.sub qb.1, qa.2.1.sub qb.2.1, qa.2.2.sub qb.2.2)

/-- Case 2 quadratic polynomial `tot_q(λ) = q0 + q1*λ + q2*λ^2` for endpoint `rv_l` on a Golden piece. -/
def q4_case2TotQuad (dP : SPoly) (m6n m2n : ℤ) (rv_l : SLin) : SQuad :=
  let zP := SPoly.ofInt 0
  let u3P := dP.scaleQ (2 * m2n) 1000
  let ytCap := q4_oneMA.scaleQ 3 10
  let imV2 := ((dP.mul ytCap).scale 9).add (dP.scaleQ (3 * m6n) 1000)
  let imPiL : SLin := (ytCap.scale 3, imV2.add u3P)
  let u3L : SLin := (zP, u3P)
  let p0L : SLin := (q4_one.add rv_l.1, rv_l.2.sub (dP.scale 3))
  let j0L : SLin := (q4_C0.add (q4_C2.mul rv_l.1), ((q4_C1.mul dP).scale 3).add (q4_C2.mul rv_l.2))
  let jmL : SLin := (j0L.1, j0L.2.sub (q4_a3.mul u3P))
  let e2L : SLin := (q4_D0.add (q4_D2.mul rv_l.1), ((q4_D1.mul dP).scale 3).add (q4_D2.mul rv_l.2))
  let ceL : SLin := (q4_H0.add (q4_H2.mul rv_l.1), ((q4_H1.mul dP).scale 3).add (q4_H2.mul rv_l.2))
  let negCeL : SLin := (ceL.1.scale (-1), ceL.2.scale (-1))
  let p0U3 : SLin := (p0L.1, p0L.2.add u3P)
  let rhsReQ := sQuadSub (sLinMul p0U3 p0U3) (sLinMul jmL jmL)
  let rhsImQ := sLinMul imPiL imPiL
  let reMainQ := sQuadAdd (sLinMul p0L e2L) (sLinMul ceL j0L)
  let af0 := (e2L.1.add ((q4_a2.mul p0L.1).scale 3)).add
    (((q4_aP.mul j0L.1).scale 3).add (q4_a3.mul negCeL.1))
  let af1 := (e2L.2.add ((q4_a2.mul p0L.2).scale 3)).add
    (((q4_aP.mul j0L.2).scale 3).add (q4_a3.mul negCeL.2))
  let afPlus : SLin := (af0, af1.add (u3P.scale 6))
  let reU3Q := sLinMul u3L afPlus
  let imE2L : SLin := ((q4_D1.mul ytCap).scale 3, (q4_D2.mul imV2).add ((q4_a2.mul u3P).scale 3))
  let imCeL : SLin := (((q4_H1.scale (-1)).mul ytCap).scale 3,
    (q4_H2.mul imV2).add ((q4_aP.mul u3P).scale 3))
  let imJL : SLin := ((q4_C1.mul ytCap).scale 3, (q4_C2.mul imV2).add (q4_a3.mul u3P))
  let imErrQ := sQuadAdd (sLinMul imPiL imE2L) (sLinMul imCeL imJL)
  sQuadAdd (sQuadAdd rhsReQ rhsImQ) (sQuadAdd reMainQ (sQuadAdd reU3Q imErrQ))

/-- Check Case 2 auxiliary endpoint signs for `p0, jm, e2, -ce` at `λ = 0` and `λ = 1`. -/
def checkCase2Signs (a0 a1 : ℤ) (dP : SPoly) (m2n : ℤ) (rv_l : SLin) : Bool :=
  let u3P := dP.scaleQ (2 * m2n) 1000
  let p0L : SLin := (q4_one.add rv_l.1, rv_l.2.sub (dP.scale 3))
  let j0L : SLin := (q4_C0.add (q4_C2.mul rv_l.1), ((q4_C1.mul dP).scale 3).add (q4_C2.mul rv_l.2))
  let jmL : SLin := (j0L.1, j0L.2.sub (q4_a3.mul u3P))
  let e2L : SLin := (q4_D0.add (q4_D2.mul rv_l.1), ((q4_D1.mul dP).scale 3).add (q4_D2.mul rv_l.2))
  let ceL : SLin := (q4_H0.add (q4_H2.mul rv_l.1), ((q4_H1.mul dP).scale 3).add (q4_H2.mul rv_l.2))
  let negCeL : SLin := (ceL.1.scale (-1), ceL.2.scale (-1))
  [p0L, jmL, e2L, negCeL].all fun lf =>
    lf.1.posOn a0 a1 1000 && (lf.1.add lf.2).posOn a0 a1 1000

/-- Check Case 2 negativity across all `λ ∈ [0, 1]` via the three degree-2 Bernstein polynomials. -/
def checkCase2Endpoint (a0 a1 : ℤ) (dP : SPoly) (m6n m2n : ℤ) (rv_l : SLin) : Bool :=
  let totQ := q4_case2TotQuad dP m6n m2n rv_l
  let b0 := totQ.1.scale (-1)
  let b1 := (totQ.1.add (totQ.2.1.scaleQ 1 2)).scale (-1)
  let b2 := (totQ.1.add (totQ.2.1.add totQ.2.2)).scale (-1)
  checkCase2Signs a0 a1 dP m2n rv_l &&
  [b0, b1, b2].all fun bp =>
    if a1 == 1000 then bp.div1mXPosOn 1 a0 a1 1000 else bp.posOn a0 a1 1000

/-- Case 1 quadratic coefficients `(P0, P1, P2)` in `u = |yt|` on a Golden piece. -/
def q4_case1Triple (dP : SPoly) (m6n m2n : ℤ) : SPoly × SPoly × SPoly :=
  let u3P := dP.scaleQ (2 * m2n) 1000
  let iv0 := dP.scaleQ (3 * m6n) 1000
  let d3 := (dP.scale 3).add (dP.sq.scale 3)
  let prL : SLin := (q4_one, dP.scale (-3))
  let puL : SLin := (SPoly.ofInt 3, dP.scale (-9))
  let prHi := prL.1
  let puHi := puL.1
  let dpr0 := d3.add u3P
  let dpr2 := SPoly.ofInt 3
  let dpi0 := iv0.add u3P
  let erL : SLin := (q4_D0, (q4_D1.mul dP).scale 3)
  let euL : SLin := (q4_D1.scale 3, (q4_D2.mul dP).scale 9)
  let erHi := erL.1.add erL.2
  let euHi := euL.1.add euL.2
  let der0 := (q4_D2.mul d3).add ((q4_a2.mul u3P).scale 3)
  let der2 := q4_D2.scale 3
  let dei0 := (q4_D2.mul iv0).add ((q4_a2.mul u3P).scale 3)
  let hrL : SLin := (q4_H0, (q4_H1.mul dP).scale 3)
  let huL : SLin := (q4_H1.scale (-3), (q4_H2.mul dP).scale (-9))
  let hrLo := hrL.1.add hrL.2
  let negHrHi := hrLo.scale (-1)
  let huAbs := (q4_H1.scale (-3)).add ((q4_H2.mul dP).scale 9)
  let dhr0 := (q4_H2.mul d3).add ((q4_aP.mul u3P).scale 3)
  let dhr2 := q4_H2.scale 3
  let dhi0 := (q4_H2.mul iv0).add ((q4_aP.mul u3P).scale 3)
  let jrL : SLin := (q4_C0, (q4_C1.mul dP).scale 3)
  let juL : SLin := (q4_C1.scale 3, (q4_C2.mul dP).scale 9)
  let jrHi := jrL.1.add jrL.2
  let juHi := juL.1.add juL.2
  let djr0 := (q4_C2.mul d3).add (q4_a3.mul u3P)
  let djr2 := q4_C2.scale 3
  let dji0 := (q4_C2.mul iv0).add (q4_a3.mul u3P)
  let slopeQ := sQuadAdd (sQuadAdd (sLinMul prL euL) (sLinMul puL erL))
    (sQuadAdd (sLinMul hrL juL) (sLinMul huL jrL))
  let slopeU := slopeQ.1.add (slopeQ.2.1.add slopeQ.2.2)
  let Q0 := ((prHi.mul dei0).add ((dpi0.mul erHi).add ((dpr0.mul dei0).add (dpi0.mul der0)))).add
    ((negHrHi.mul dji0).add ((dhi0.mul jrHi).add ((dhr0.mul dji0).add (dhi0.mul djr0))))
  let Q1 := ((dpr0.mul euHi).add (puHi.mul der0)).add ((dhr0.mul juHi).add (huAbs.mul djr0))
  let u3Coeff := ((dpr2.mul euHi).add (puHi.mul der2)).add ((dhr2.mul juHi).add (huAbs.mul djr2))
  let Q2 := ((dpr2.mul dei0).add (dpi0.mul der2)).add
    (((dhr2.mul dji0).add (dhi0.mul djr2)).add (u3Coeff.scaleQ m2n 1000))
  let R0c1 := q4_one.sub q4_C0.sq
  let R2c1 := (q4_C0.mul q4_C2).scale 6
  (R0c1.add Q0, slopeU.sub Q1, R2c1.add Q2)

/-- Pure-kernel check for a `polar_golden` piece `[a0/1000, a1/1000]` with caps `m6n/1000, m2n/1000`. -/
def checkPolarGoldenPiece (a0 a1 x0 x1 xden m6n m2n : ℤ) : Bool :=
  let dP := q4_dPoly x0 x1 xden
  let ytCap := q4_oneMA.scaleQ 3 10
  let sCap := ytCap.sq
  let zP := SPoly.ofInt 0
  let rvLoL : SLin := (sCap.scale (-3), zP)
  let rvHiL : SLin := (zP, ((SPoly.ofInt 3).add (dP.scale 3)).mul dP)
  let rvQuad := (q4_one.sub q4_C2.sq).add (q4_D2.add (q4_H2.mul q4_C2))
  let c1SlopeD := (q4_C1.scale 3).sub (q4_a3.scaleQ (2 * m2n) 1000)
  let jBasePos := q4_C0.sub (q4_C2.scaleQ (3 * m2n * m2n) 1000000)
  let prLo := q4_one.sub (dP.scale 3)
  let puLo := (SPoly.ofInt 3).sub (dP.scale 9)
  let hrLo := q4_H0.add ((q4_H1.mul dP).scale 3)
  let huAbs := (q4_H1.scale (-3)).add ((q4_H2.mul dP).scale 9)
  let prL : SLin := (q4_one, dP.scale (-3))
  let puL : SLin := (SPoly.ofInt 3, dP.scale (-9))
  let erL : SLin := (q4_D0, (q4_D1.mul dP).scale 3)
  let euL : SLin := (q4_D1.scale 3, (q4_D2.mul dP).scale 9)
  let hrL : SLin := (q4_H0, (q4_H1.mul dP).scale 3)
  let huL : SLin := (q4_H1.scale (-3), (q4_H2.mul dP).scale (-9))
  let jrL : SLin := (q4_C0, (q4_C1.mul dP).scale 3)
  let juL : SLin := (q4_C1.scale 3, (q4_C2.mul dP).scale 9)
  let slopeQ := sQuadAdd (sQuadAdd (sLinMul prL euL) (sLinMul puL erL))
    (sQuadAdd (sLinMul hrL juL) (sLinMul huL jrL))
  let (P0, P1, P2) := q4_case1Triple dP m6n m2n
  let negM0 := (P1.mul ytCap).sub (P0.add (P2.mul ytCap.sq))
  let uMaxP := SPoly.ofRat m2n 1000
  let negM1 := (P1.mul uMaxP).sub (P0.add (P2.mul uMaxP.sq))
  -- Check all conditions:
  (m6n > 0) && (m2n > 0) &&
  checkPolarSecantQ4 a0 a1 x0 x1 xden &&
  ((SPoly.ofRat (m6n * m6n) 1000000).sub (dP.scale 6)).nonnegOn a0 a1 1000 &&
  ((SPoly.ofRat (m2n * m2n) 1000000).sub (dP.scale 2)).nonnegOn a0 a1 1000 &&
  [q4_C0, q4_C1, q4_C2, q4_D0, q4_D1, q4_D2,
    q4_H0.scale (-1), q4_H1.scale (-1), q4_H2].all (·.posOn a0 a1 1000) &&
  rvQuad.posOn a0 a1 1000 &&
  checkCase2Endpoint a0 a1 dP m6n m2n rvLoL &&
  checkCase2Endpoint a0 a1 dP m6n m2n rvHiL &&
  c1SlopeD.posOn a0 a1 1000 &&
  jBasePos.posOn a0 a1 1000 &&
  prLo.posOn a0 a1 1000 &&
  puLo.posOn a0 a1 1000 &&
  (hrLo.scale (-1)).posOn a0 a1 1000 &&
  huAbs.posOn a0 a1 1000 &&
  (slopeQ.2.1.scale (-1)).nonnegOn a0 a1 1000 &&
  (slopeQ.2.2.scale (-1)).nonnegOn a0 a1 1000 &&
  P2.posOn a0 a1 1000 &&
  (if a1 == 1000 then negM0.div1mXPosOn 1 a0 a1 1000 else negM0.posOn a0 a1 1000) &&
  negM1.posOn a0 a1 1000

/-! ## Pure-Kernel Verification of All `12` Exact Pieces (`QUARTIC_31_100_PIECES`) -/

/-- Piece 1 (`[0, 147/200]`, `polar_only`). -/
theorem q4_cert_piece1 : checkPolarSecantQ4 0 735 1 0 1 = true := by decide

/-- Piece 2 (`[147/200, 39/50]`, `polar_origin`): `xt = 110829/100000 - (221/1500) a`. -/
theorem q4_cert_piece2 : checkPolarOriginPiece 735 780 332487 (-44200) 300000 = true := by decide

/-- Piece 3 (`[39/50, 41/50]`, `polar_origin`): `xt = 106681/100000 - (189/2000) a`. -/
theorem q4_cert_piece3 : checkPolarOriginPiece 780 820 106681 (-9450) 100000 = true := by decide

/-- Piece 4 (`[41/50, 43/50]`, `polar_origin`): `xt = 12657/12500 - (283/10000) a`. -/
theorem q4_cert_piece4 : checkPolarOriginPiece 820 860 50628 (-1415) 50000 = true := by decide

/-- Piece 5 (`[43/50, 89/100]`, `polar_golden`): `m6 = 131/500 = 262/1000`, `m2 = 19/125 = 152/1000`. -/
theorem q4_cert_piece5 : checkPolarGoldenPiece 860 890 485593 10155 500000 262 152 = true := by decide

/-- Piece 6 (`[89/100, 23/25]`, `polar_golden`): `m6 = 51/200 = 255/1000`, `m2 = 37/250 = 148/1000`. -/
theorem q4_cert_piece6 : checkPolarGoldenPiece 890 920 469597 28135 500000 255 148 = true := by decide

/-- Piece 7 (`[23/25, 189/200]`, `polar_golden`): `m6 = 117/500 = 234/1000`, `m2 = 17/125 = 136/1000`. -/
theorem q4_cert_piece7 : checkPolarGoldenPiece 920 945 456293 42620 500000 234 136 = true := by decide

/-- Piece 8 (`[189/200, 193/200]`, `polar_golden`): `m6 = 51/250 = 204/1000`, `m2 = 59/500 = 118/1000`. -/
theorem q4_cert_piece8 : checkPolarGoldenPiece 945 965 55784 6655 62500 204 118 = true := by decide

/-- Piece 9 (`[193/200, 487/500]`, `polar_golden`): `m6 = 169/1000`, `m2 = 49/500 = 98/1000`. -/
theorem q4_cert_piece9 : checkPolarGoldenPiece 965 974 880383 119120 1000000 169 98 = true := by decide

/-- Piece 10 (`[487/500, 491/500]`, `polar_golden`): `m6 = 37/250 = 148/1000`, `m2 = 43/500 = 86/1000`. -/
theorem q4_cert_piece10 : checkPolarGoldenPiece 974 982 218377 31545 250000 148 86 = true := by decide

/-- Piece 11 (`[491/500, 993/1000]`, `polar_golden`): `m6 = 63/500 = 126/1000`, `m2 = 73/1000`. -/
theorem q4_cert_piece11 : checkPolarGoldenPiece 982 993 866049 133770 1000000 126 73 = true := by decide

/-- Piece 12 (`[993/1000, 1]`, `polar_golden`): `m6 = 81/1000`, `m2 = 47/1000`. -/
theorem q4_cert_piece12 : checkPolarGoldenPiece 993 1000 17 3 20 81 47 = true := by decide

end SendovGap
