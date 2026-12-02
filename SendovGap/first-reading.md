# SendovGap · Blind first reading

Model `gpt-6.2-astra` · Family `openai` · Harness `codex`

Canonical packet SHA-256 `6d3de0a9c4f579463cefa394fa266edddb5a401c3baa09a2500e4aa04b8313c0`

26 definitions · 45 theorems · 77 kernel footgun entries

The sole input was `fidelity-packet.json`. The digest covers the complete parsed packet serialized as sorted-key, compact UTF-8 JSON. The numbered readings follow packet order.

## 1. Definitions

Throughout, ℕ includes zero, ℂ[X] denotes the complex polynomial ring, p′ is its formal derivative, and |·| on ℂ is the complex norm. Fin n indexes the naturals from 0 inclusive to n exclusive. Each heading names a declaration in the SendovGap namespace.

### 1. `SendovGap.HasUnitDiskRoots`

For p ∈ ℂ[X], n ∈ ℕ and a ∈ ℝ, p is monic, its natural degree is exactly n, n ≥ 2, 0 ≤ a ≤ 1, p vanishes at the complex embedding of a, and every complex zero z of p satisfies |z| ≤ 1. Repeated roots are allowed. Lean assigns natural degree 0 to the zero polynomial, which these hypotheses exclude.

### 2. `SendovGap.IsValidSendovGapConst`

For n ∈ ℕ and c ∈ ℝ, every p ∈ ℂ[X] and every real a satisfying HasUnitDiskRoots(p,n,a) satisfy SatisfiesSendovGap(p,a,1 − c a(1−a)). The critical point may depend on p and a. At either endpoint the radius is 1 for every c. For n < 2 the implication holds vacuously for every real c.

### 3. `SendovGap.SatisfiesSendovGap`

For p ∈ ℂ[X] and real a,R, there exists ζ ∈ ℂ with p′(ζ) = 0 and |ζ−a| ≤ R, embedding a in ℂ. Negative R makes this false. If p′ is the zero polynomial, every ζ is its root, and the condition holds exactly when R ≥ 0.

### 4. `SendovGap.borceaCapRoots`

For n ∈ ℕ and a ∈ ℝ this is a tuple Fin n → ℂ. Write j for the natural index, 0 ≤ j < n. For odd n the entries at 0,1,2 are a embedded in ℂ, borceaOddOmega(a), and its conjugate. Each remaining odd j gives +1 and each remaining even j gives −1. For even n the entries at 0,1,2,3 are a embedded in ℂ, −1, borceaEvenOmega(a), and its conjugate. Each remaining even j gives +1 and each remaining odd j gives −1. Only existing indices are used, so n = 0 gives the empty tuple. Parity uses natural remainder modulo 2.

### 5. `SendovGap.borceaEvenOmega`

For every real a the complex number has real part (1−a)/2 and imaginary part √(4−(1−a)²)/2. The real square root gives imaginary part zero when |1−a| > 2. There is no restriction on a in the definition.

### 6. `SendovGap.borceaOddOmega`

For every real a the complex number has real part −a/2 and imaginary part √(4−a²)/2. If |a| > 2 the real square root returns zero. The divisor is the nonzero real number 2.

### 7. `SendovGap.nearestCritDist`

For p ∈ ℂ[X] and a ∈ ℝ take the real infimum of all numbers |ζ−a| with ζ ∈ ℂ and p′(ζ) = 0, using the complex embedding of a. These distances are bounded below by zero. An empty set gives real infimum 0, e.g. for a polynomial with nonzero constant derivative. If p′ = 0 all complex points qualify and distance zero is attained.

### 8. `SendovGap.originA`

For n ∈ ℕ and a ∈ ℝ the value is N a² + 1, where N is the real cast of the natural difference n−1. Thus N = 0 at n = 0 as well as at n = 1.

### 9. `SendovGap.originB`

For n ∈ ℕ and real a,R the value is a((n as a real)R − N/R), where N is the real cast of the truncated natural difference n−1. In particular N = 0 at n = 0. Real division by zero gives 0, so originB(n,a,0) = 0.

### 10. `SendovGap.originQuad`

For all real a,R,x,t the value is 1 − 2(a/R)xt + (a/R)²t², where x denotes the argument named xt. The formula imposes no sign or interval conditions. At R = 0 the quotient is zero and the value is 1.

### 11. `SendovGap.polarQuad`

For all real a,R,x,t, writing s = (1−a²)/R and x for the argument xt, the value is a² + 2asxt + s²t². At R = 0 real division makes s = 0 and the value is a². The definition imposes no bound on x.

### 12. `SendovGap.polyRev`

For d ∈ ℕ and p ∈ ℂ[X], form the sum over k = 0,…,d of conjugate(coeff(p,d−k)) Xᵏ. The subtraction is natural and never underflows in this range. Coefficients of p above d are discarded and missing coefficients through d are zero. Thus d fixes the reversal length even when it differs from the degree. For d = 0 the result is the conjugated constant coefficient.

### 13. `SendovGap.quarticScalarPolarJ3`

For all real a,R the value is ((aR + (1−a²))⁴ − (aR)⁴)/(4R³(1−a²)). This is real division and gives zero whenever R = 0 or a = ±1, regardless of any limiting value.

### 14. `SendovGap.rootCentroid`

For every n ∈ ℕ and complex tuple z indexed by Fin n, multiply Σₖ zₖ by the complex embedding of the real reciprocal 1/(n as a real). For n = 0 both the empty sum and the totalized reciprocal are zero, giving complex centroid 0.

### 15. `SendovGap.rootTwoVarianceSq`

For every n ∈ ℕ and z : Fin n → ℂ, take the real reciprocal of the real cast of n times Σₖ |zₖ|², then subtract |rootCentroid(z)|². At n = 0 real division, the empty sum and the centroid give zero. The tuple carries no polynomial or disk hypothesis.

### 16. `SendovGap.sc2SingleClusterE1`

For n ∈ ℕ and real c,ε put a = 1−ε, R = 1−caε and α = R−a. Return the real number −a − (n as a real)α. The parameters c and ε are unrestricted.

### 17. `SendovGap.sc2SingleClusterMargin`

For n ∈ ℕ and real c,ε, evaluate Q = sc2SingleClusterQ0(n,c,ε), D = sc2SingleClusterQp0(n,c,ε) and E = sc2SingleClusterE1(n,c,ε). Return the real number 1 − Q² − |D + EQ|. The absolute value is real. At ε = 1 both quotients Q and D are zero, giving margin 1.

### 18. `SendovGap.sc2SingleClusterQ0`

For n ∈ ℕ and real c,ε set a = 1−ε, R = 1−caε and α = R−a. Return (Rⁿ−αⁿ)/a in ℝ with natural exponents. For a = 0 (ε = 1) division gives zero. For n = 0 both powers are 1, even with a zero base.

### 19. `SendovGap.sc2SingleClusterQp0`

For n ∈ ℕ and real c,ε set a = 1−ε, R = 1−caε and α = R−a. Return (sc2SingleClusterQ0(n,c,ε) − (n as a real) α^(n−1))/a in ℝ. The exponent is truncated natural subtraction, hence 0 at n = 0 or 1. The quotient gives zero at ε = 1.

### 20. `SendovGap.sendovGapConst`

For every n ∈ ℕ take the infimum in EReal of the values (1−sendovRadius(n,a))/(a(1−a)) for real 0 < a < 1. Each quotient is evaluated in ℝ with positive denominator, then embedded in EReal. The image is nonempty since a = 1/2 is allowed. Its infimum could by definition be −∞ if unbounded below. An empty EReal infimum would be +∞, a case excluded here.

### 21. `SendovGap.sendovRadius`

For n ∈ ℕ and a ∈ ℝ take the real supremum of nearestCritDist(p,a) over all p ∈ ℂ[X] satisfying HasUnitDiskRoots(p,n,a). Real sSup has value 0 on an empty set or a set unbounded above. The family is empty for n < 2 or a outside [0,1]. The definition itself supplies no maximizing p.

### 22. `SendovGap.singleClusterPoly`

For n ∈ ℕ and a,R ∈ ℝ return the complex polynomial (X + C(R−a))ⁿ − C(Rⁿ), with R−a and Rⁿ embedded from ℝ into ℂ as constant coefficients. The exponents are natural, so for n = 0 this is the zero polynomial. The function imposes no restrictions on its parameters.

### 23. `SendovGap.twoChannelBdryThreshold`

For n ∈ ℕ write u for its real cast. The real value is (u−2)(9u²−28u+27)/(6u(u³−4u²+6u−5)). All subtractions are real. A zero denominator gives zero, in particular at n = 0. The definition has no degree lower bound.

### 24. `SendovGap.xiOrig`

For n ∈ ℕ and c ∈ ℝ write u for the real cast of n. Return (2u−3−u²c)(u−1)(u−3)/(u(3u−5)). All subtraction is in ℝ. At n = 0 the denominator is zero and real division returns zero.

### 25. `SendovGap.xiPol`

For n ∈ ℕ and c ∈ ℝ the value is c + (u−5)/6, with u the real cast of n. The difference u−5 is negative for n < 5, and the division is by the nonzero real number 6.

### 26. `SendovGap.xtGL`

For every real a,R the value is (R²+a²−1)/(2aR) in ℝ. At a = 0 or R = 0 the totalized quotient is zero. Its type imposes no interval restriction on the result.

## 2. Theorem statements

“Valid in degree n” means IsValidSendovGapConst(n,c) for the constant c in question. In indexed polynomial factorizations, products include repetitions according to the tuple. All integrals below use the real interval integral with the usual volume measure.

### 1. `SendovGap.borcea_two_variance_cannot_exceed_inv_n`

For every natural n ≥ 3 and every real c > 1/n, there is a real a strictly between 0 and 1 for which 1 − ca(1−a) < √(rootTwoVarianceSq(borceaCapRoots(n,a))). The reciprocal uses the real cast of n and the square root is real. The comparison concerns a tuple statistic. It supplies no assertion about the distance to a derivative root.

### 2. `SendovGap.borcea_two_variance_implies_inv_n`

Fix any natural n ≥ 2. Assume the following property for this n. For every p ∈ ℂ[X] and a ∈ ℝ satisfying HasUnitDiskRoots(p,n,a), and every z : Fin n → ℂ such that p = ∏ₖ(X−C(zₖ)), there exists ζ ∈ ℂ with p′(ζ) = 0 and |ζ−a|² ≤ rootTwoVarianceSq(z), with a embedded in ℂ. Under that hypothesis, IsValidSendovGapConst(n,1/n) holds, with 1/n in ℝ. The universally quantified critical-point bound is an explicit premise of the implication.

### 3. `SendovGap.center_window_inv_n`

For every natural n ≥ 2, complex polynomial p and real a, if HasUnitDiskRoots(p,n,a) and a ≤ 1/n using the real cast of n, some complex zero ζ of p′ satisfies |ζ−a| ≤ 1 − (1/2)a(1−a), embedding a in ℂ. The upper endpoint a = 1/n is included.

### 4. `SendovGap.center_window_log`

For every pair of naturals n,k with n ≥ 6, k ≥ 1 and 2·3ᵏ ≤ n in ℕ, and every p ∈ ℂ[X] and a ∈ ℝ satisfying HasUnitDiskRoots(p,n,a) and a ≤ k/(2n), some complex zero ζ of p′ satisfies |ζ−a| ≤ 1 − (1/2)a(1−a). In the window both k and n are cast to ℝ. The distance embeds a in ℂ.

### 5. `SendovGap.center_window_nat_log`

For every natural n ≥ 6, p ∈ ℂ[X] and a ∈ ℝ satisfying HasUnitDiskRoots(p,n,a), if a ≤ L/(2n), some complex zero ζ of p′ satisfies |ζ−a| ≤ 1 − (1/2)a(1−a), with a embedded in ℂ. Here L = Nat.log 3 (n / 2). First take the natural quotient ⌊n/2⌋, then its floor logarithm to base 3. Cast L and n to ℝ for the final quotient.

### 6. `SendovGap.cohn_SC2_general`

For any natural m and tuple z : Fin m → ℂ with |zⱼ| ≤ 1 for every j, put P = ∏ⱼ zⱼ, S = Σⱼ zⱼ and T = Σⱼ(∏ over k ≠ j of zₖ), all over Fin m. Then |T − conjugate(S)P| ≤ 1 − |P|². At m = 0 the empty sums give T = S = 0 and the empty product gives P = 1. At m = 1 the omitted-index product is 1.

### 7. `SendovGap.cubic_sendov_gap_exact`

The real supremum of the set of real c satisfying IsValidSendovGapConst(3,c) equals the real number 1/3. This type specifies the supremum. The separate cubic validity statement supplies membership at 1/3.

### 8. `SendovGap.cubic_sendov_gap_le_one_third`

Every real c for which IsValidSendovGapConst(3,c) holds satisfies c ≤ 1/3 in ℝ. Equality is allowed and the implication alone supplies no valid c.

### 9. `SendovGap.cubic_sendov_gap_one_third`

The real constant 1/3 is valid in degree 3. For every p ∈ ℂ[X] and real a satisfying HasUnitDiskRoots(p,3,a), some complex derivative zero ζ satisfies |ζ−a| ≤ 1 − (1/3)a(1−a), embedding a in ℂ.

### 10. `SendovGap.gauss_lucas_unit_disk`

For every p ∈ ℂ[X], n ∈ ℕ and a ∈ ℝ such that HasUnitDiskRoots(p,n,a), every complex w with p′(w) = 0 satisfies |w| ≤ 1. The disk is closed and centered at the origin. The root and degree conditions in HasUnitDiskRoots are part of the premise.

### 11. `SendovGap.isValidSendovGapConst_iff_le_sendovGapConst`

For every natural n ≥ 2 let V be the set of real c satisfying IsValidSendovGapConst(n,c), and G = sendovGapConst(n) in EReal. Three assertions hold together. (1) For every real c, c ∈ V if and only if its EReal embedding is ≤ G. (2) For every real U, if every c ∈ V satisfies c ≤ U, then G ≤ the EReal embedding of U. (3) If V is nonempty, the EReal embedding of its real supremum equals G. Nonemptiness is a premise of clause (3). The type does not assert it.

### 12. `SendovGap.miller_nonconj_qi_n12`

There exists p ∈ ℂ[X] with all four properties below. HasUnitDiskRoots(p,12,789/800) holds. Some natural index k has Im(coeff(p,k)) ≠ 0. Every complex ζ with p′(ζ) = 0 satisfies 198969/200000 ≤ |ζ−a| with a the complex embedding of the real 789/800. Every real c valid in degree 12 satisfies c ≤ 16496/43395. The fractions specifying distances and bounds are real. The last clause is inside the existential conjunction and is independent of p.

### 13. `SendovGap.miller_upper_n11`

For every real c, if IsValidSendovGapConst(11,c) holds, then c ≤ 1056975/3253639 in ℝ. This is an inclusive upper bound on valid constants in degree 11. It does not assert that the bound is valid or attained.

### 14. `SendovGap.miller_upper_n12`

For every real c, if IsValidSendovGapConst(12,c) holds, then c ≤ 690425/2092479 in ℝ. This is an inclusive upper bound on valid constants in degree 12. It does not assert that the bound is valid or attained.

### 15. `SendovGap.miller_upper_n15`

For every real c, if IsValidSendovGapConst(15,c) holds, then c ≤ 7150/22899 in ℝ. This is an inclusive upper bound on valid constants in degree 15. It does not assert that the bound is valid or attained.

### 16. `SendovGap.miller_upper_n20`

For every real c, if IsValidSendovGapConst(20,c) holds, then c ≤ 835000/2749359 in ℝ. This is an inclusive upper bound on valid constants in degree 20. It does not assert that the bound is valid or attained.

### 17. `SendovGap.miller_upper_n25`

For every real c, if IsValidSendovGapConst(25,c) holds, then c ≤ 27086/92391 in ℝ. This is an inclusive upper bound on valid constants in degree 25. It does not assert that the bound is valid or attained.

### 18. `SendovGap.miller_upper_n30`

For every real c, if IsValidSendovGapConst(30,c) holds, then c ≤ 7600/26477 in ℝ. This is an inclusive upper bound on valid constants in degree 30. It does not assert that the bound is valid or attained.

### 19. `SendovGap.miller_upper_n4`

For every real c, if IsValidSendovGapConst(4,c) holds, then c ≤ 3077500/8630697 in ℝ. This is an inclusive upper bound on valid constants in degree 4. It does not assert that the bound is valid or attained.

### 20. `SendovGap.miller_upper_n5`

For every real c, if IsValidSendovGapConst(5,c) holds, then c ≤ 318000/999799 in ℝ. This is an inclusive upper bound on valid constants in degree 5. It does not assert that the bound is valid or attained.

### 21. `SendovGap.miller_upper_n6`

For every real c, if IsValidSendovGapConst(6,c) holds, then c ≤ 96250/262461 in ℝ. This is an inclusive upper bound on valid constants in degree 6. It does not assert that the bound is valid or attained.

### 22. `SendovGap.miller_upper_n8`

For every real c, if IsValidSendovGapConst(8,c) holds, then c ≤ 213125/621072 in ℝ. This is an inclusive upper bound on valid constants in degree 8. It does not assert that the bound is valid or attained.

### 23. `SendovGap.origin_channel_exact`

Take any $p\in\mathbb C[X]$, natural $m\ge2$, real $0<a<R\le1$, and complex tuples $z,w$ indexed by $\mathrm{Fin}\,m$. Assume the two polynomial identities

$$
p=(X-C(a))\prod_k(X-C(z_k)),\qquad p'=C(m+1)\prod_j(X-C(w_j)),
$$

and assume $|z_k|\le1$ for every $k$ and $R\le|w_j-a|$ for every $j$. Define $q_j=R/(a-w_j)$, $\mu=(1/m)\sum_jq_j$, $x=\operatorname{Re}\mu$, $J=(\prod_jq_j)(\prod_kz_k)$, and $W=\mathrm{originA}(m+1,a)-\mathrm{originB}(m+1,a,R)\mu$. Then

$$
(m+1)R^m\le |J|\,|W|+\frac{a(m+1)}m(1-|J|^2)
 +(m+1)mR^m(a/R)^2\int_0^1 t\,\mathrm{originQuad}(a,R,x,t)^{(m-1)/2}\,dt.
$$

Here $C$ makes constant complex polynomials. In complex expressions $a,R$ and the origin coefficients are embedded from the reals, $m+1$ in the derivative factor is cast to complex, and $1/m$ in the mean is computed in the reals before embedding. In the inequality $m,m+1$ multiplying terms are real casts. The power on $R$ has natural exponent. The half-exponent uses the real cast of the natural difference $m-1$.

### 24. `SendovGap.origin_channel_tangent_elim`

For all reals A,B,x,y,P,cJ with x²+y² ≤ 1, 0 ≤ P ≤ 1, A ≥ 0, B ≥ 0, A−B > 0, cJ ≥ 0 and 2cJ ≤ A−B, one has P√((A−Bx)²+(By)²) + cJ(1−P²) ≤ A−B + AB(1−x)/(A−B). Here x,y denote xt,yt. The real square root has nonnegative argument and the real divisor is strictly positive.

### 25. `SendovGap.polar_channel_P_R`

For every p ∈ ℂ[X], m ∈ ℕ, a,R ∈ ℝ and z,w : Fin m → ℂ assume m ≥ 1, 0 < a < 1, R > 0, p = (X−C(a))∏ₖ(X−C(zₖ)), p′ = C(m+1)∏ⱼ(X−C(wⱼ)), |zₖ| ≤ 1 for every k and R ≤ |wⱼ−a| for every j. Here C embeds scalars as constant complex polynomials and m+1 is cast to ℂ. Put qⱼ = R/(a−wⱼ) in ℂ, embedding a,R, and x = (1/m)Σⱼ Re(qⱼ) in ℝ. Then 1 ≤ ∫₀¹ polarQuad(a,R,x,t)^(m/2) dt. Both 1/m and m/2 use the real cast of m. The assumptions allow any positive R compatible with the distance inequalities.

### 26. `SendovGap.polar_strictly_implies_gt_xtGL`

For every natural m ≥ 1 and reals a,R,x with 0 < a < 1 and R > 0, assume −1 ≤ xtGL(a,R), −1 ≤ x and 1 ≤ ∫₀¹ polarQuad(a,R,x,t)^(m/2) dt, casting m to ℝ before division. Then xtGL(a,R) < x, strictly. The only explicit bound on x is its lower bound, and the integral premise allows equality.

### 27. `SendovGap.quarter_window_third_inv_n`

For every natural n ≥ 3 and every real a with 0 ≤ a ≤ 1/(2n), both sendovRadius(n,a) ≤ 1 − 1/(3n) and sendovRadius(n,a) < 1 − 1/(4n) hold. Every displayed reciprocal uses the real cast of n. Both window endpoints are included. Only the second radius inequality is strict.

### 28. `SendovGap.quartic_golden_identity`

For every complex polynomial $p$, real $a,R$ with $R>0$, and complex triples $z,w$, assume $p=(X-C(a))\prod_k(X-C(z_k))$, $p'=C(4)\prod_j(X-C(w_j))$, all $|z_k|\le1$, and all $R\le|w_j-a|$. Here $C$ forms a constant complex polynomial, and $a,R$ are embedded in the complex numbers where needed. Put $q_j=R/(a-w_j)$ and form the complex quantities

$$
\begin{aligned}
u&=(q_0+q_1+q_2)/3,&v&=(q_0q_1+q_1q_2+q_2q_0)/3,& H&=q_0q_1q_2,\\
J&=4R^3-6aR^2u+4a^2Rv-a^3H,\\
E&=6R^2u-8aRv+3a^2H,\\
F&=3a\overline H-4R\overline v .
\end{aligned}
$$

Then $\big|\overline H E+FJ\big|\le |H|^2-|J|^2$. The bar denotes complex conjugation. Despite the declaration name, the output is a non-strict inequality. There is no separate interval restriction on $a$.

### 29. `SendovGap.quartic_polar_secant_majorant`

For all reals a,R,x with 0 < a < 1, R > 0 and −1 ≤ x ≤ 1, assume 1 ≤ ∫₀¹ polarQuad(a,R,x,t)^(3/2) dt, with real exponent 3/2. Then 12R³(1−a³) ≤ 18a²R²(1−a²)x + 12aR(1−a²)²(x + (2/3)(1−x)²) + 3(1−a²)³. Both the integral threshold and the resulting bound are non-strict.

### 30. `SendovGap.quartic_scalar_polar_sharp_one_sixth`

For every real c > 1/6 there exists a real a₀ < 1 such that every real a with a₀ < a < 1 satisfies 1 < quarticScalarPolarJ3(a,1−ca(1−a)). No lower bound on a₀ is stated. Both endpoints are excluded. The assertion concerns the scalar function and makes no claim of an extremal polynomial or of invalidity of c.

### 31. `SendovGap.quartic_sendov_gap_31_100`

The real constant 31/100 is valid in degree 4. For every p ∈ ℂ[X] and real a satisfying HasUnitDiskRoots(p,4,a), there exists a complex zero ζ of p′ with |ζ−a| ≤ 1 − (31/100)a(1−a), embedding a in ℂ.

### 32. `SendovGap.quartic_sendov_gap_one_sixth`

The real constant 1/6 is valid in degree 4. For every p ∈ ℂ[X] and real a satisfying HasUnitDiskRoots(p,4,a), there exists a complex zero ζ of p′ with |ζ−a| ≤ 1 − (1/6)a(1−a), embedding a in ℂ.

### 33. `SendovGap.quartic_two_channel_defeat_witness`

The rational inequalities $1/4<59/228<3/10<31/100$ hold. For each $c$ in the **two-element rational list** $[3/10,31/100]$, take $a=99999/100000$, $x=999999/1000000$ and form

$$
\begin{aligned}
R&=1-ca(1-a), & s&=(1-a^2)/R, & L&=((a+sx)^4-a^4)/(4sx),\\
A&=3a^2+1, & B&=a(4R-3/R), & W&=A^2-2ABx+B^2,\\
h&=a/R, & I&=12Ra^2(1/2-(2/3)hx+(1/4)h^2), & D&=4R^3-I .
\end{aligned}
$$

The two assertions are $1<L$ and $(D\le0\ \lor\ D^2<W)$. The universal list-membership quantifier gives two cases. The quantity $I$ is defined by rational arithmetic.

### 34. `SendovGap.quartic_two_sided_sandwich`

The constant 31/100 is a valid real gap constant in degree 4, and every real c valid in degree 4 satisfies c ≤ 3077500/8630697. The first clause asserts validity at its stated value. The second allows equality and supplies no assertion of validity at its upper bound.

### 35. `SendovGap.refute_miller_2004_three_tenths`

It is false that every natural n ≥ 2 has IsValidSendovGapConst(n,3/10), where 3/10 is real. Equivalently there is a degree in that range at which this constant fails. This type does not specify the degree.

### 36. `SendovGap.refute_universal_one_third`

It is false that every natural n ≥ 3 has IsValidSendovGapConst(n,1/3), where 1/3 is real. Equivalently at least one degree n ≥ 3 fails that validity condition. No failing degree is named here.

### 37. `SendovGap.satisfiesSendovGap_one`

For every p ∈ ℂ[X] and n ∈ ℕ satisfying HasUnitDiskRoots(p,n,1), there exists ζ ∈ ℂ with p′(ζ) = 0 and |ζ−1| ≤ 1. Here the distinguished real root equals 1, embedded in ℂ for the distance.

### 38. `SendovGap.satisfiesSendovGap_zero`

For every p ∈ ℂ[X] and n ∈ ℕ satisfying HasUnitDiskRoots(p,n,0), there exists ζ ∈ ℂ with p′(ζ) = 0 and |ζ−0| ≤ 1. The distinguished root is 0 and the distance is the complex norm of ζ.

### 39. `SendovGap.sc2SingleClusterMargin_tendsto_slope`

For every natural n ≥ 4 and every real c < 1/2, the real function ε ↦ sc2SingleClusterMargin(n,c,ε)/ε tends to (3c−1)(n as a real) as ε tends to 0 through strictly positive real values. The source filter is the neighborhood filter within (0,∞) at 0. The quotient's value at ε = 0 plays no role. This is a one-sided limit of a ratio.

### 40. `SendovGap.sc2_single_cluster_eliminates_below_one_third`

For every natural n ≥ 4 and real c < 1/3 there exists a real ε₀ > 0 such that for every real 0 < ε < ε₀, putting a = 1−ε and R = 1−c(1−ε)ε, HasUnitDiskRoots(singleClusterPoly(n,a,R),n,a) is false. The negation applies to that entire conjunction for this polynomial family. There is no asserted failure mechanism or assertion of invalidity of the gap constant.

### 41. `SendovGap.schurCohn_step_open_disk`

For every natural d ≥ 1 and p,q ∈ ℂ[X], assume p.natDegree ≤ d, |p₀| < |p_d| and Xq = C(conjugate(p_d))p − C(p₀)polyRev(d,p), where pₖ denotes coeff(p,k) and C embeds a coefficient as a constant polynomial. If every complex zero of q has norm strictly less than 1, then every complex zero of p has norm strictly less than 1. The coefficient inequality forces p_d ≠ 0, excluding the junk natural degree of the zero polynomial and forcing degree d under the degree bound.

### 42. `SendovGap.twoChannelBdryThreshold_lt_three_over_two_n`

For every natural n ≥ 3 the real number twoChannelBdryThreshold(n) is strictly less than 3/(2n), where n in the denominator is cast to ℝ.

### 43. `SendovGap.two_channel_boundary_feasible`

For each natural $n\ge4$ and real $\mathrm{twoChannelBdryThreshold}(n)<c\le1$, put $\xi=(\max(0,\mathrm{xiOrig}(n,c))+\mathrm{xiPol}(n,c))/2$. There exists a real $\varepsilon_0>0$ such that every $0<\varepsilon<\varepsilon_0$ satisfies both inequalities below. Set $a=1-\varepsilon$, $R=1-ca\varepsilon$, $x=1-\xi\varepsilon$, $m=n-1$, $A=\mathrm{originA}(n,a)$ and $B=\mathrm{originB}(n,a,R)$.

$$
\begin{aligned}
1&\le\int_0^1\mathrm{polarQuad}(a,R,x,t)^{m/2}\,dt,\\
nR^m&\le\sqrt{(A-Bx)^2+B^2(1-x^2)}
  +nmR^m(a/R)^2\int_0^1t\,\mathrm{originQuad}(a,R,x,t)^{(m-1)/2}\,dt.
\end{aligned}
$$

Both subtractions defining $m$ and $m-1$ are natural. In half-exponents the natural numerator is cast to real before division, and the factors $n,m$ outside powers are real casts. The exponent on $R$ is natural and the square root is real. These are simultaneous scalar inequalities without a polynomial witness.

### 44. `SendovGap.unconditional_separation_c30_lt_3_10_lt_31_100_le_c4`

All of the following hold together. Every real c valid in degree 30 satisfies c ≤ 7600/26477. Every real c valid in degree 25 satisfies c ≤ 27086/92391. In ℝ, 7600/26477 < 27086/92391 < 3/10 < 31/100. Finally 31/100 is valid in degree 4. The strict comparison between the first two fractions compares the stated upper bounds.

### 45. `SendovGap.xiOrig_lt_xiPol_iff`

For every natural n ≥ 3 and every real c, xiOrig(n,c) < xiPol(n,c) if and only if twoChannelBdryThreshold(n) < c. Both inequalities are strict, and the equivalence has no upper bound on c.

## 3. What Phase 2 should compare

- **Scope of the variance argument.** The critical-point estimate in theorem 2 is quantified over every admissible polynomial, marked root and indexed factorization for a fixed degree. It is a premise. Theorem 1 gives an obstruction to improving a bound on the square root of the tuple variance. Neither statement supplies a counterexample polynomial to validity at a larger constant.
- **Two rational witnesses.** In theorem 33, `∀ c ∈ [3 / 10, 31 / 100]` is membership in a Lean list. It tests exactly 3/10 and 31/100. The further inequalities between four rationals do not expand that quantifier. Its last condition is a disjunction with distinct weak and strict branches. Theorem 43 has different quantifiers. It covers a real range of c and one sufficiently small positive ε range for both scalar inequalities. No polynomial or root tuples occur in its output.
- **Three meanings of a bound.** The quartic scalar obstruction at c > 1/6, quartic validity at 31/100, and the quartic upper bound 3077500/8630697 concern different assertions. Only the cubic statements give a matching exact value and membership at that value. The degree-specific upper bounds are implications about all valid real c. The strict chain in theorem 44 compares the two numerical upper bounds for degrees 30 and 25 and cannot by itself order those two optimal constants. The two negated universal statements do not identify a failing degree in their own types.
- **Infima, suprema and endpoints.** The nearest distance and the radius use real conditionally complete orders. On an empty family the returned value is 0, which carries no witness. The gap constant uses an extended-real infimum after a real quotient. Its index range excludes 0 and 1, whereas validity includes both marked endpoints and asks for distance at most 1 there. In theorem 11 only the third clause assumes nonemptiness of the set of valid real constants. Preserve its order of operations. Take the real supremum, then embed it in EReal.
- **Marked roots and factorization data.** Validity quantifies over a real marked root in the closed unit interval. Other roots are complex and can repeat. The channel estimates instead take two explicit polynomial identities and indexed complex tuples. The restrictions on a,R,m differ between the origin, polar and quartic assertions. In particular the quartic inequality in theorem 28 assumes R > 0 and the listed norm bounds, with no separate bound on a. Keeping the conjugations on the specified terms matters.
- **Strictness and windows.** The integer logarithm uses natural division by 2 before taking the base-3 floor logarithm and casting. The hypothesis n ≥ 6 makes its integer input at least 3. The center windows include their upper endpoints. Theorem 27 pairs a weak radius bound with a distinct strict one. In theorem 26 an integral at least 1 suffices for a strict comparison of x, and x has no stated upper bound. The Schur–Cohn step uses open disks.
- **Total operations.** Real, rational and complex division take value 0 at divisor 0. Positive degree protects the theorem-level reciprocals of n or m. In the channel factorizations, R > 0 and |wⱼ−a| ≥ R protect each complex reciprocal. Standalone definitions have wider domains. Real square root is 0 on negative inputs. An interval integral here is Lean’s real interval integral from 0 to 1, totalized to 0 on failure of interval integrability. An inequality containing the integral carries no separate integrability assertion. The exponents m/2 and (m−1)/2 on quadratics are real powers, distinct from the natural exponent in Rᵐ.
- **Order of casts, reversal and limiting claims.** In originA, originB, sc2SingleClusterQp0 and the indicated half-exponents, natural subtraction truncates before any cast. The polynomial reversal ranges over 0 through d inclusive. In xiOrig, xiPol and the threshold, subtraction takes place after the real cast. The single-cluster limit approaches zero from positive ε and has the strict hypothesis c < 1/2. The exclusion theorem has the stricter c < 1/3 and negates the complete root predicate for a particular family.
