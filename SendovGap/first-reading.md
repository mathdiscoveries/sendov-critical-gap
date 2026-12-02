# SendovGap — blind first reading

Model gpt-6.2-astra · Family openai · Harness codex

Canonical packet SHA-256 `70cfec6ea723c71dcdd3dd63e3d060953d7d04d3aed6eac45e796de9328b6d6a`

Packet contents: 26 definitions, 46 theorems, 78 footgun entries.

Throughout, a constant “valid at degree n” satisfies IsValidSendovGapConst(n,c) as defined below. A prime denotes the formal derivative. In polynomial factors and complex distances, a real scalar denotes its complex embedding. Indexed families can have repeated values.

## 1. Definitions

1. `SendovGap.HasUnitDiskRoots` — For a complex polynomial p, a natural number n and a real number a, this means that p is monic, its natural degree is n, n ≥ 2, 0 ≤ a ≤ 1, p(a) = 0 with a embedded in ℂ, and every complex zero z of p satisfies |z| ≤ 1. The natural degree of the zero polynomial is 0, so it is excluded.

2. `SendovGap.IsValidSendovGapConst` — For a natural number n and a real number c, c is valid at degree n if for every complex polynomial p and real a satisfying HasUnitDiskRoots(p,n,a), some complex zero ζ of p′ satisfies |ζ−a| ≤ 1−ca(1−a), with a embedded in ℂ in the distance. Every c is vacuously valid for n = 0 or 1. At a = 0 and a = 1 the radius is 1 for every c.

3. `SendovGap.SatisfiesSendovGap` — For a complex polynomial p and real a,R, there exists a complex zero ζ of the formal derivative p′ with |ζ−a| ≤ R, where a is embedded in ℂ. A negative R makes this false. If p′ is the zero polynomial, every complex number is a zero and the condition is equivalent to R ≥ 0.

4. `SendovGap.borceaCapRoots` — For natural n and real a, this gives an indexed family of complex numbers with indices k = 0,…,n−1. For odd n, the first three entries are a, borceaOddOmega(a), and its complex conjugate. At each later index the entry is +1 for odd k and −1 for even k. For even n, the first four entries are a, −1, borceaEvenOmega(a), and its conjugate. Later entries are +1 for even k and −1 for odd k. Only indices less than n occur, including in the initial entries, and the family is empty at n = 0. The entry a uses the real-to-complex embedding.

5. `SendovGap.borceaEvenOmega` — For every real a, this is the complex number with real part (1−a)/2 and imaginary part √(4−(1−a)²)/2. The square root is real and the imaginary part is 0 if |1−a| > 2.

6. `SendovGap.borceaOddOmega` — For every real a, this is the complex number with real part −a/2 and imaginary part √(4−a²)/2. The square root is real and the imaginary part is 0 if |a| > 2.

7. `SendovGap.nearestCritDist` — For a complex polynomial p and real a, take the infimum in ℝ of the distances |ζ−a| over all complex zeros ζ of p′, embedding a in ℂ. This set is bounded below by 0. The empty set gives 0, for example when p′ is a nonzero constant. If p′ is identically zero, distance 0 is attained.

8. `SendovGap.originA` — For natural n and real a, this is 1 + h a², where h is the real cast of the natural difference n−1. Thus h = 0 when n = 0.

9. `SendovGap.originB` — For natural n and real a,R, this is a(NR−h/R), where N is n cast to ℝ and h is n−1 computed in ℕ and then cast to ℝ. Thus h = 0 at n = 0. At R = 0 the expression is 0 by totalized real division.

10. `SendovGap.originQuad` — For real a,R,x,t, set u = a/R. The value is 1−2uxt+u²t². At R = 0, u = 0 and the value is 1.

11. `SendovGap.polarQuad` — For real a,R,x,t, set s = (1−a²)/R. The value is a²+2asxt+s²t². At R = 0, s = 0 and the value is a².

12. `SendovGap.polyRev` — For natural d and a complex polynomial p with coefficients pⱼ, form the polynomial whose coefficient of Xᵏ is conj(pⱼ) with j = d−k for 0 ≤ k ≤ d, and zero for higher k. The index d−k is natural subtraction, which cannot underflow in this sum. The reversal length is specified by d regardless of the degree of p.

13. `SendovGap.quarticScalarPolarJ3` — For all real a,R, this is ((aR+1−a²)⁴−(aR)⁴)/(4R³(1−a²)). It evaluates to 0 if R = 0 or a = ±1, by division by zero in ℝ.

14. `SendovGap.rootCentroid` — For a natural n and a family of n complex numbers zₖ, multiply their sum by the complex embedding of the real reciprocal 1/n, computed after casting n to ℝ. At n = 0 the empty sum and the multiplier are both zero.

15. `SendovGap.rootTwoVarianceSq` — For a natural n and a family of n complex numbers zₖ, this is (1/n)∑ₖ|zₖ|² − |rootCentroid(z)|² in ℝ, with n cast to ℝ before division. Its value for the empty family is 0.

16. `SendovGap.sc2SingleClusterE1` — For natural n and real c,ε, set a = 1−ε, R = 1−caε and α = R−a. The value is −a−Nα, where N is n cast to ℝ.

17. `SendovGap.sc2SingleClusterMargin` — For natural n and real c,ε, let Q, D and E be sc2SingleClusterQ0, sc2SingleClusterQp0 and sc2SingleClusterE1, respectively, all evaluated at (n,c,ε). The value is 1−Q²−|D+EQ|, with real absolute value.

18. `SendovGap.sc2SingleClusterQ0` — For natural n and real c,ε, set a = 1−ε, R = 1−caε and α = R−a. The value is (Rⁿ−αⁿ)/a in ℝ. At ε = 1 the quotient is 0. At n = 0 both powers equal 1, even for a zero base.

19. `SendovGap.sc2SingleClusterQp0` — For natural n and real c,ε, set a = 1−ε, R = 1−caε and α = R−a. Write Q = sc2SingleClusterQ0(n,c,ε), N for n cast to ℝ and h for the natural difference n−1. The value is (Q−Nαʰ)/a. At n = 0 the exponent is 0 and N = 0. At ε = 1 division by zero gives 0.

20. `SendovGap.sendovGapConst` — For natural n, form (1−sendovRadius(n,a))/(a(1−a)) in ℝ for each real a strictly between 0 and 1. Embed each quotient into the extended reals and take the infimum there. The denominator is positive and the set contains the value at a = 1/2. An unbounded-below set has infimum −∞ in this codomain.

21. `SendovGap.sendovRadius` — For natural n and real a, take the supremum in ℝ of nearestCritDist(p,a) over all complex polynomials p satisfying HasUnitDiskRoots(p,n,a). The real supremum defaults to 0 for an empty or unbounded-above set. The set is empty if n < 2 or a lies outside [0,1].

22. `SendovGap.singleClusterPoly` — For natural n and real a,R, form the complex polynomial (X+(R−a))ⁿ−Rⁿ. The difference R−a and power Rⁿ are computed in ℝ and inserted as complex constants. At n = 0 this gives the zero polynomial.

23. `SendovGap.twoChannelBdryThreshold` — For natural n, write N for its real cast. The value is (N−2)(9N²−28N+27)/(6N(N³−4N²+6N−5)). All subtractions and the division are real. A zero denominator gives 0, in particular at n = 0.

24. `SendovGap.xiOrig` — For natural n and real c, with N the real cast of n, the value is (2N−3−N²c)(N−1)(N−3)/(N(3N−5)). All subtractions are real, and the quotient is 0 at n = 0.

25. `SendovGap.xiPol` — For natural n and real c, cast n to a real N and return c+(N−5)/6. Thus N−5 is negative when n < 5.

26. `SendovGap.xtGL` — For all real a,R, the value is (R²+a²−1)/(2aR) in ℝ. It is 0 if a = 0 or R = 0.

## 2. Theorem statements

1. `SendovGap.borcea_two_variance_cannot_exceed_inv_n` — For every natural n ≥ 3 and every real c > 1/N, where N is n cast to ℝ, there exists a real a with 0 < a < 1 such that 1−ca(1−a) < √(rootTwoVarianceSq(borceaCapRoots(n,a))). The square root is the real square root.

2. `SendovGap.borcea_two_variance_implies_inv_n` — For every natural n ≥ 2, assume the following for every complex polynomial p and real a satisfying HasUnitDiskRoots(p,n,a). For every indexed complex family z₀,…,zₙ₋₁ with p = ∏ₖ(X−zₖ), there exists a complex zero ζ of p′ with |ζ−a|² ≤ rootTwoVarianceSq(z), embedding a in ℂ. Under that assumption the real reciprocal 1/(n cast to ℝ) is valid at degree n.

3. `SendovGap.center_window_inv_n` — For every natural n ≥ 2, complex polynomial p and real a satisfying HasUnitDiskRoots(p,n,a), if a ≤ 1/N with N the real cast of n, then some complex zero ζ of p′ satisfies |ζ−a| ≤ 1−a(1−a)/2.

4. `SendovGap.center_window_log` — For all natural n,k with n ≥ 6, k ≥ 1 and 2·3ᵏ ≤ n in ℕ, and for every complex polynomial p and real a satisfying HasUnitDiskRoots(p,n,a), if a ≤ K/(2N), where K and N are the real casts of k and n, then some complex zero ζ of p′ satisfies |ζ−a| ≤ 1−a(1−a)/2.

5. `SendovGap.center_window_nat_log` — For every natural n ≥ 6, first form h = ⌊n/2⌋ by natural division and let L = ⌊log₃ h⌋, the largest natural exponent with 3ᴸ ≤ h (here h ≥ 3). For every complex polynomial p and real a satisfying HasUnitDiskRoots(p,n,a), if a ≤ (L cast to ℝ)/(2·(n cast to ℝ)), then some complex zero ζ of p′ satisfies |ζ−a| ≤ 1−a(1−a)/2.

6. `SendovGap.cohn_SC2_general` — For every natural m and every indexed complex family z₀,…,zₘ₋₁ with |zⱼ| ≤ 1 for every j, put P = ∏ⱼ zⱼ, S = ∑ⱼ zⱼ and T = ∑ⱼ(∏ₖ≠ⱼ zₖ), omitting only the indexed factor j from each inner product. Then |T−conj(S)P| ≤ 1−|P|². At m = 0 the hypothesis is vacuous and the empty sums and product give 0 ≤ 0.

7. `SendovGap.companion_two_channel_bounds_4_to_20` — The real number 11/50 is valid at degree 4, and for every natural n with 5 ≤ n ≤ 20 the real reciprocal of n is valid at degree n.

8. `SendovGap.cubic_sendov_gap_exact` — The supremum in ℝ of the set of real constants valid at degree 3 equals 1/3.

9. `SendovGap.cubic_sendov_gap_le_one_third` — Every real c valid at degree 3 satisfies c ≤ 1/3.

10. `SendovGap.cubic_sendov_gap_one_third` — The real number 1/3 is valid at degree 3.

11. `SendovGap.gauss_lucas_unit_disk` — For every complex polynomial p, natural n and real a satisfying HasUnitDiskRoots(p,n,a), every complex zero w of p′ satisfies |w| ≤ 1.

12. `SendovGap.isValidSendovGapConst_iff_le_sendovGapConst` — For every natural n ≥ 2, let V be the set of real constants valid at degree n and let G = sendovGapConst(n). Three assertions hold. For every real c, c belongs to V if and only if its extended-real embedding is ≤ G. For every real U, if every c in V satisfies c ≤ U, then G ≤ the extended-real embedding of U. If V is nonempty, its supremum taken in ℝ and then embedded into the extended reals equals G. Only the third clause assumes nonemptiness.

13. `SendovGap.miller_nonconj_qi_n12` — There exists a complex polynomial p satisfying HasUnitDiskRoots(p,12,789/800) for which some coefficient of natural index k has nonzero imaginary part, every complex zero ζ of p′ satisfies |ζ−a| ≥ 198969/200000 with a the complex embedding of the real 789/800, and every real c valid at degree 12 satisfies c ≤ 16496/43395. The last conjunct is inside the existential and is independent of p.

14. `SendovGap.miller_upper_n11` — Every real c valid at degree 11 satisfies c ≤ 1056975/3253639, with the quotient taken in ℝ.

15. `SendovGap.miller_upper_n12` — Every real c valid at degree 12 satisfies c ≤ 690425/2092479, with the quotient taken in ℝ.

16. `SendovGap.miller_upper_n15` — Every real c valid at degree 15 satisfies c ≤ 7150/22899, with the quotient taken in ℝ.

17. `SendovGap.miller_upper_n20` — Every real c valid at degree 20 satisfies c ≤ 835000/2749359, with the quotient taken in ℝ.

18. `SendovGap.miller_upper_n25` — Every real c valid at degree 25 satisfies c ≤ 27086/92391, with the quotient taken in ℝ.

19. `SendovGap.miller_upper_n30` — Every real c valid at degree 30 satisfies c ≤ 7600/26477, with the quotient taken in ℝ.

20. `SendovGap.miller_upper_n4` — Every real c valid at degree 4 satisfies c ≤ 3077500/8630697, with the quotient taken in ℝ.

21. `SendovGap.miller_upper_n5` — Every real c valid at degree 5 satisfies c ≤ 318000/999799, with the quotient taken in ℝ.

22. `SendovGap.miller_upper_n6` — Every real c valid at degree 6 satisfies c ≤ 96250/262461, with the quotient taken in ℝ.

23. `SendovGap.miller_upper_n8` — Every real c valid at degree 8 satisfies c ≤ 213125/621072, with the quotient taken in ℝ.

24. `SendovGap.origin_channel_exact` — For every complex polynomial p, natural m ≥ 2, real 0 < a < R ≤ 1 and two m-entry complex families z,w, assume p = (X−a)∏ₖ(X−zₖ), p′ = (m+1)∏ⱼ(X−wⱼ), |zₖ| ≤ 1 for every k, and |wⱼ−a| ≥ R for every j. Write M for m cast to ℝ and N for m+1 formed in ℕ then cast to ℝ. Set qⱼ = R/(a−wⱼ) in ℂ, μ = (1/M)∑ⱼ qⱼ with the real reciprocal embedded in ℂ, x = Re(μ), J = (∏ⱼ qⱼ)(∏ₖ zₖ), and W = originA(m+1,a)−originB(m+1,a,R)μ in ℂ. Then N Rᵐ ≤ |J||W| + (aN/M)(1−|J|²) + NM Rᵐ(a/R)² ∫₀¹ t·originQuad(a,R,x,t)^h dt, where h is the real cast of the natural difference m−1 divided by 2 in ℝ. In the factorizations, a and the natural number m+1 are embedded as complex constants.

25. `SendovGap.origin_channel_tangent_elim` — For all real A,B,x,y,P,c with x²+y² ≤ 1, 0 ≤ P ≤ 1, A ≥ 0, B ≥ 0, A−B > 0, c ≥ 0 and 2c ≤ A−B, one has P√((A−Bx)²+(By)²)+c(1−P²) ≤ A−B+AB(1−x)/(A−B).

26. `SendovGap.polar_channel_P_R` — For every complex polynomial p, natural m ≥ 1, real a,R with 0 < a < 1 and R > 0, and two m-entry complex families z,w, suppose p = (X−a)∏ₖ(X−zₖ), p′ = (m+1)∏ⱼ(X−wⱼ), |zₖ| ≤ 1 for every k, and |wⱼ−a| ≥ R for every j. Here a and the natural number m+1 are embedded as complex constants. Set qⱼ = R/(a−wⱼ) in ℂ, M = m cast to ℝ and x = (1/M)∑ⱼ Re(qⱼ). Then 1 ≤ ∫₀¹ polarQuad(a,R,x,t)^(M/2) dt, with real exponent M/2.

27. `SendovGap.polar_strictly_implies_gt_xtGL` — For every natural m ≥ 1 and all real a,R,x with 0 < a < 1 and R > 0, suppose xtGL(a,R) ≥ −1 and x ≥ −1. If 1 ≤ ∫₀¹ polarQuad(a,R,x,t)^(M/2) dt, where M is m cast to ℝ, then xtGL(a,R) < x. There is no upper bound on x among the hypotheses.

28. `SendovGap.quarter_window_third_inv_n` — For every natural n ≥ 3 and real a with 0 ≤ a ≤ 1/(2N), where N is n cast to ℝ, both sendovRadius(n,a) ≤ 1−1/(3N) and sendovRadius(n,a) < 1−1/(4N) hold.

29. `SendovGap.quartic_golden_identity` — For every complex polynomial p, real a,R with R > 0, and complex triples z,w indexed by 0,1,2, suppose p = (X−a)∏ₖ(X−zₖ), p′ = 4∏ⱼ(X−wⱼ), |zₖ| ≤ 1 for every k, and |wⱼ−a| ≥ R for every j. Form the following quantities in ℂ, embedding a and R. Put qⱼ = R/(a−wⱼ), u = (q₀+q₁+q₂)/3, v = (q₀q₁+q₁q₂+q₂q₀)/3 and P = q₀q₁q₂. Set J = 4R³−6aR²u+4a²Rv−a³P, E = 6R²u−8aRv+3a²P and H = 3a·conj(P)−4R·conj(v). Then |conj(P)E+HJ| ≤ |P|²−|J|². The hypotheses impose no separate interval restriction on a.

30. `SendovGap.quartic_polar_secant_majorant` — For all real a,R,x with 0 < a < 1, R > 0 and −1 ≤ x ≤ 1, suppose 1 ≤ ∫₀¹ polarQuad(a,R,x,t)^(3/2) dt, using a real exponent. Then 12R³(1−a³) ≤ 18a²R²(1−a²)x + 12aR(1−a²)²(x+(2/3)(1−x)²) + 3(1−a²)³.

31. `SendovGap.quartic_scalar_polar_sharp_one_sixth` — For every real c > 1/6 there exists a real a₀ < 1 such that for every real a strictly between a₀ and 1, quarticScalarPolarJ3(a,1−ca(1−a)) > 1. The witness a₀ may depend on c and has no specified lower bound.

32. `SendovGap.quartic_sendov_gap_31_100` — The real number 31/100 is valid at degree 4.

33. `SendovGap.quartic_sendov_gap_one_sixth` — The real number 1/6 is valid at degree 4.

34. `SendovGap.quartic_two_channel_defeat_witness` — In ℚ one has 1/4 < 59/228 < 3/10 < 31/100. For each of the two rational values c in the list [3/10, 31/100], set a = 99999/100000, x = 999999/1000000, R = 1−ca(1−a), s = (1−a²)/R and L = ((a+sx)⁴−a⁴)/(4sx). Put A = 3a²+1, B = a(4R−3/R), W = A²−2ABx+B², u = a/R, I = 12Ra²(1/2−(2/3)ux+u²/4), and D = 4R³−I. Then L > 1 and at least one of D ≤ 0 or D² < W holds. List membership tests the two specified values only.

35. `SendovGap.quartic_two_sided_sandwich` — The real number 31/100 is valid at degree 4, and every real c valid at degree 4 satisfies c ≤ 3077500/8630697.

36. `SendovGap.refute_miller_2004_three_tenths` — There exists a natural n ≥ 2 at which the real number 3/10 fails to be valid. Equivalently, in some such degree there are a complex polynomial p and real a satisfying HasUnitDiskRoots(p,n,a) for which every complex zero ζ of p′ has |ζ−a| > 1−(3/10)a(1−a).

37. `SendovGap.refute_universal_one_third` — There exists a natural n ≥ 3 at which the real number 1/3 fails to be valid. Equivalently, in some such degree there are a complex polynomial p and real a satisfying HasUnitDiskRoots(p,n,a) for which every complex zero ζ of p′ has |ζ−a| > 1−a(1−a)/3.

38. `SendovGap.satisfiesSendovGap_one` — For every complex polynomial p and natural n satisfying HasUnitDiskRoots(p,n,1), some complex zero ζ of p′ satisfies |ζ−1| ≤ 1.

39. `SendovGap.satisfiesSendovGap_zero` — For every complex polynomial p and natural n satisfying HasUnitDiskRoots(p,n,0), some complex zero ζ of p′ satisfies |ζ| ≤ 1.

40. `SendovGap.sc2SingleClusterMargin_tendsto_slope` — For every natural n ≥ 4 and every real c < 1/2, the real quotient sc2SingleClusterMargin(n,c,ε)/ε tends to (3c−1)N as the real variable ε tends to 0 through strictly positive values, where N is n cast to ℝ. The right-hand limit omits ε = 0.

41. `SendovGap.sc2_single_cluster_eliminates_below_one_third` — For every natural n ≥ 4 and every real c < 1/3 there exists ε₀ > 0 such that for every real ε with 0 < ε < ε₀, putting a = 1−ε and R = 1−caε, the predicate HasUnitDiskRoots(singleClusterPoly(n,a,R),n,a) is false. The negation applies to the whole predicate.

42. `SendovGap.schurCohn_step_open_disk` — For every natural d ≥ 1 and all complex polynomials p,q, write pⱼ for the coefficient of Xʲ in p. Suppose the natural degree of p is at most d, |p₀| < |p[d]|, and Xq = conj(p[d])p − p₀·polyRev(d,p) as polynomials, using constant polynomials for the scalar factors. If every complex zero z of q has |z| < 1, then every complex zero z of p has |z| < 1. The strict coefficient inequality forces p[d] ≠ 0.

43. `SendovGap.twoChannelBdryThreshold_lt_three_over_two_n` — For every natural n ≥ 3, twoChannelBdryThreshold(n) < 3/(2N), where N is n cast to ℝ.

44. `SendovGap.two_channel_boundary_feasible` — For every natural n ≥ 4 and real c with twoChannelBdryThreshold(n) < c ≤ 1, put ξ = (max(0,xiOrig(n,c))+xiPol(n,c))/2. There exists ε₀ > 0 such that for every real ε with 0 < ε < ε₀, both inequalities below hold for the same ε. Put a = 1−ε, R = 1−caε, x = 1−ξε and m = n−1 in ℕ. Let N,M be the real casts of n,m, let h be the real cast of the natural difference m−1 divided by 2, and write A = originA(n,a), B = originB(n,a,R). The inequalities are 1 ≤ ∫₀¹ polarQuad(a,R,x,t)^(M/2) dt and N Rᵐ ≤ √((A−Bx)²+B²(1−x²)) + NM Rᵐ(a/R)² ∫₀¹ t·originQuad(a,R,x,t)^h dt. Both half-exponents use real division.

45. `SendovGap.unconditional_separation_c30_lt_3_10_lt_31_100_le_c4` — Every real c valid at degree 30 satisfies c ≤ 7600/26477, and every real c valid at degree 25 satisfies c ≤ 27086/92391. In addition, 7600/26477 < 27086/92391 < 3/10 < 31/100 in ℝ, and 31/100 is valid at degree 4.

46. `SendovGap.xiOrig_lt_xiPol_iff` — For every natural n ≥ 3 and every real c, xiOrig(n,c) < xiPol(n,c) if and only if twoChannelBdryThreshold(n) < c.

## 3. Kernel footgun observations

The 78 entries comprise 54 division records, 6 natural-subtraction records, 1 remainder record and 17 records for total APIs with boundary behavior. Each record refers to a declaration and can identify more than one operation.

- **Division (54 entries).** Real, complex and rational division return 0 at a zero denominator. This matters on the unrestricted domains of originB, originQuad, polarQuad, quarticScalarPolarJ3, xtGL and the single-cluster quotients. The centroid and variance also admit empty families. By contrast, the channel factorizations use |wⱼ−a| ≥ R > 0, so their complex quotients have nonzero denominators. The right-hand limit uses only ε > 0, and the infimum defining sendovGapConst uses only 0 < a < 1. The quartic two-value witness uses rational arithmetic. In center_window_nat_log, division of n by 2 takes place in ℕ before the logarithm and cast, whereas the final quotient is real.

- **Natural subtraction (6 entries).** In originA and originB, n−1 is truncated at 0 before the real cast. In sc2SingleClusterQp0 the truncated difference is a natural exponent. For polyRev the range 0 ≤ k ≤ d prevents d−k from underflowing. In origin_channel_exact and two_channel_boundary_feasible, the degree hypotheses make the displayed natural decrements ordinary differences. The half-exponents cast those differences before dividing. In xiOrig, xiPol and twoChannelBdryThreshold the degree is cast before subtraction, which permits negative differences.

- **Natural remainder (1 entry).** borceaCapRoots tests the parity of the natural degree and the underlying natural index modulo 2. The divisor is the fixed nonzero number 2. Fin n restricts which branches are reachable.

- **Extrema (5 of the 17 API entries).** nearestCritDist takes a real infimum, and sendovRadius, cubic_sendov_gap_exact and the last clause of isValidSendovGapConst_iff_le_sendovGapConst use real suprema. In ℝ the empty-set value is 0, as is the value of an infimum unbounded below or a supremum unbounded above. Distances are bounded below by 0. The cubic supremum also has separate membership and upper-bound statements in this packet. In sendovGapConst the quotients are first computed in ℝ and then embedded in the extended reals before taking the infimum. There the empty infimum is +∞ and an unbounded-below infimum is −∞. The actual indexing interval contains 1/2.

- **Square roots and integrals.** Real.sqrt returns 0 on a negative input. The two unrestricted omega definitions can reach this case. The variance comparison also uses the real square root. The tangent inequality has a sum of squares under the radical. The boundary-feasibility radical contains B²(1−x²), and that statement supplies x by a formula depending on ε. All five flagged interval integrals run from 0 to 1 with real-valued integrands. Lean's integral returns 0 for a nonintegrable integrand. Integrability is not a separate hypothesis in these statements. A premise or assertion of 1 ≤ the integral therefore excludes a default value of 0 for that integral. Boundary feasibility has both a square-root flag and an integral flag in one entry.

- **Natural degree and logarithm.** Polynomial.natDegree gives 0 for the zero polynomial. HasUnitDiskRoots requires n ≥ 2 and monicity, and the strict coefficient comparison in schurCohn_step_open_disk excludes the zero polynomial. Nat.log is integer-valued and total even on degenerate inputs. Its sole flagged use has base 3 and argument ⌊n/2⌋ ≥ 3, so the ordinary floor logarithm applies.
