# Blind first reading: `SendovGap` (module `Challenge`)

Read strictly from `fidelity-packet.json`; no other source was consulted.

## 1. Packet identity

- Canonical JSON SHA-256 (sorted keys, compact separators, UTF-8): `6d3de0a9c4f579463cefa394fa266edddb5a401c3baa09a2500e4aa04b8313c0`, recomputed and matching. Raw-file SHA-256: `761ec40847d41701aa057b677862e3bbe3281c6dfdb4ddfe43b2e4233f28168f`, matching.
- `kind = ourotrix-fidelity-packet`, `schema_version = 1`, `spec_module = Challenge`.
- Counts: **26** definitions, **45** theorems, **77** kernel footguns (53 `division_operator`, 17 `junk_value_api`, 6 `nat_truncating_sub`, 1 `modulo_operator`).
- All 26 definitions and 45 theorems are rendered one-to-one in `backtranslation.json`.

## 2. Definitions (26)

**Root/gap predicates and extremal quantities.**
- `HasUnitDiskRoots p n a`: `p : ℂ[X]` monic, `natDegree p = n`, `2 ≤ n`, `0 ≤ a ≤ 1`, `p(a) = 0`, every root in the **closed** unit disk. False for `n ∈ {0,1}` or `a ∉ [0,1]`; endpoints `a = 0, 1` allowed.
- `SatisfiesSendovGap p a R`: some root ζ of `p′` with `‖ζ − a‖ ≤ R` (closed). If `p′ = 0` this holds iff `R ≥ 0`; if `p′` is a nonzero constant it is false.
- `IsValidSendovGapConst n c`: every admissible `(p, a)` satisfies the gap with `R = 1 − c·a(1 − a)`. Vacuously true for `n < 2`. At `a = 0, 1` the radius is 1 regardless of `c`. If it holds for `c` it holds for every smaller `c` (down-closed). The `c = 0` case is the closed radius-1 statement.
- `nearestCritDist p a = sInf {‖ζ − a‖ : p′(ζ) = 0}` in ℝ. Junk 0 when `p′` has no roots (empty set) or `p′ = 0`. For monic `p` of degree ≥ 2 it is the actual minimum.
- `sendovRadius n a = sSup {nearestCritDist p a : HasUnitDiskRoots p n a}` in ℝ. Junk 0 for `n < 2` or `a ∉ [0,1]` (empty set). For `n ≥ 2`, `a ∈ [0,1]` the set is nonempty (`(X − a)ⁿ`) and bounded by `1 + a` (critical points lie in the closed disk), so the value is genuine.
- `sendovGapConst n : EReal = sInf` over `a ∈ (0,1)` of `((1 − sendovRadius n a)/(a(1 − a)) : ℝ)` cast to EReal. Complete lattice, so no `sInf` junk. The value can be `⊥` if unbounded below but never `⊤` (nonempty set of reals). For `n < 2` it is 4, via the junk `sendovRadius = 0`.

**Polar/origin channel quadratics and coefficients (all ℝ).**
- `polarQuad a R xt t = a² + 2a·s·xt·t + s²t²` with `s = (1 − a²)/R`. It is ≥ 0 whenever `xt ≥ −1` and `a, s, t ≥ 0`.
- `originQuad a R xt t = 1 − 2(a/R)·xt·t + (a/R)²t²`, ≥ 0 when `|xt| ≤ 1`. If `R = 0`, the division by zero gives 1.
- `originA n a = ↑(n − 1)·a² + 1` (**ℕ subtraction**: `n = 0` gives 1).
- `originB n a R = a(nR − ↑(n − 1)/R)` (**ℕ subtraction**; `R = 0` gives `a·n·0 = 0`).
- `xtGL a R = (R² + a² − 1)/(2aR)` (junk 0 at `a = 0` or `R = 0`).
- `quarticScalarPolarJ3 a R = ((aR + 1 − a²)⁴ − (aR)⁴)/(4R³(1 − a²))`. This equals `∫₀¹ (a + st)³ dt`, i.e. polarQuad at `xt = 1`, `m = 3`. Junk 0 at `R = 0` or `a² = 1`.

**Two-channel boundary threshold and slopes (ℝ, real subtraction).**
- `twoChannelBdryThreshold n = (n − 2)(9n² − 28n + 27)/(6n(n³ − 4n² + 6n − 5))`. Values: 1/3 at n = 3, 59/228 at n = 4, 28/125 at n = 5. The denominator is 0 only at `n = 0` (junk 0). The cubic is negative at n = 1, 2 and positive for n ≥ 3.
- `xiOrig n c = (2n − 3 − n²c)(n − 1)(n − 3)/(n(3n − 5))`. It is identically 0 at n = 1 and n = 3, and the junk value 0 at n = 0.
- `xiPol n c = c + (n − 5)/6`.

**Conjugate reversal, centroid and variance.**
- `polyRev d p = Σ_{k≤d} conj(coeff p (d − k))·X^k`. The ℕ subtraction is harmless (`k ≤ d`). **Truncation:** if `d < natDegree p`, the higher coefficients are dropped.
- `rootCentroid z = (1/n : ℝ)·Σ z_k` (n = 0 gives 0).
- `rootTwoVarianceSq z = (1/n)Σ‖z_k‖² − ‖centroid‖²`, the mean squared deviation (≥ 0), *not* its square root. n = 0 gives 0.

**Single-cluster polynomial and the SC2 margin.**
- `singleClusterPoly n a R = (X + (R − a))ⁿ − Rⁿ`. Its roots are `a − R + Rω` over the n-th roots of unity ω (ω = 1 gives a). Its only critical point is `a − R`, at distance `|R|` from a. For n = 0 it is the zero polynomial.
- With `a = 1 − ε`, `R = 1 − c·a·ε`, `α = R − a`:
  - `Q0 = (Rⁿ − αⁿ)/a`
  - `Qp0 = (Q0 − n·α^(n−1))/a` (**ℕ subtraction in the exponent**)
  - `E1 = −a − nα`
  - `Margin = 1 − Q0² − |Qp0 + E1·Q0|`

  Division by `a` gives junk only at ε = 1.

**Borcea-named cap configuration.**
- `borceaOddOmega a = −a/2 + i√(4 − a²)/2` and `borceaEvenOmega a = (1 − a)/2 + i√(4 − (1 − a)²)/2`. Each has modulus 1 when its `Real.sqrt` argument is ≥ 0, which includes all `a ∈ [0,1]`. Otherwise the junk `√ = 0`.
- `borceaCapRoots n a : Fin n → ℂ` is defined by a **parity split on `n % 2`**:
  - odd n: `(a, ω, ω̄, 1, −1, 1, −1, …)`, so index j ≥ 3 gives 1 if j is odd and −1 if j is even;
  - even n: `(a, −1, ω′, ω̄′, 1, −1, …)`, so index j ≥ 4 gives 1 if j is even and −1 if j is odd.

  For n ≥ 3 the tuple sums to 0 in both branches, so its `rootTwoVarianceSq` is `(a² + n − 1)/n`.

## 3. Theorems (45)

**Disk and endpoint facts.**
- `gauss_lucas_unit_disk`: every root of `p′` lies in the closed unit disk.
- `satisfiesSendovGap_zero` and `satisfiesSendovGap_one`: at `a = 0` and `a = 1`, radius 1 suffices.

**Exact cubic and quartic lower bounds.**
- `cubic_sendov_gap_one_third`: valid constant 1/3 at n = 3.
- `cubic_sendov_gap_le_one_third`: every valid c at n = 3 is ≤ 1/3.
- `cubic_sendov_gap_exact`: the ℝ `sSup` of the valid set at n = 3 is 1/3. This is not junk, since junk would be 0 ≠ 1/3.
- `quartic_sendov_gap_one_sixth`: valid constant 1/6 at n = 4.
- `quartic_sendov_gap_31_100`: valid constant 31/100 at n = 4, which implies the 1/6 result by down-closure.
- `quartic_two_sided_sandwich`: `31/100 ≤ c₄* ≤ 3077500/8630697 ≈ 0.356576`.

**Finite-degree upper bounds** (`∀ c, valid n c → c ≤ bound`):

| n | bound | ≈ |
|---|---|---|
| 4 | 3077500/8630697 | 0.356576 |
| 5 | 318000/999799 | 0.318064 |
| 6 | 96250/262461 | 0.366721 |
| 8 | 213125/621072 | 0.343157 |
| 11 | 1056975/3253639 | 0.324859 |
| 12 | 690425/2092479 | 0.329956 |
| 15 | 7150/22899 | 0.312241 |
| 20 | 835000/2749359 | 0.303707 |
| 25 | 27086/92391 | 0.293167 |
| 30 | 7600/26477 | 0.287042 |

That is 10 `miller_upper_n*` theorems plus `miller_nonconj_qi_n12`, 11 finite-degree witnesses in all. The bounds are not monotone in n: the n = 6 bound exceeds the n = 5 and n = 8 bounds.
- `miller_nonconj_qi_n12` has four parts:
  - It exhibits a degree-12 p with a **closed**-disk root condition, root at `a = 789/800`, at least one coefficient with nonzero imaginary part, and every critical point at distance ≥ 198969/200000 from a.
  - It concludes `c ≤ 16496/43395 ≈ 0.380136`.
  - I checked with exact rationals that `16496/43395 = (1 − 198969/200000)/(a(1 − a))`, so the bound follows from the witness.
  - It is weaker than `miller_upper_n12`.
- **Refutations, separation, and the defeat witness:**
  - `refute_universal_one_third`: ¬∀ n ≥ 3, 1/3 is valid (witnessed, for example, by n = 5).
  - `refute_miller_2004_three_tenths`: ¬∀ n ≥ 2, 3/10 is valid (for example n = 25 or 30).
  - `unconditional_separation_…`: the bounds at n = 30 and n = 25 are < 3/10 < 31/100, and 31/100 is valid at n = 4.
  - `quartic_two_channel_defeat_witness` is **pure ℚ arithmetic** with **`List ℚ` membership**. `∀ c ∈ [3/10, 31/100]` checks only the two endpoints, not the interval. I verified both points in exact rationals: `pol_lb − 1 ≈ 1e−11` (very tight margin), and `rem ≈ 3 > 0` with `rem² < w_sq ≈ 9`. Its constant 59/228 equals `twoChannelBdryThreshold 4`.

**Center windows (local gap constant 1/2).**
- `center_window_inv_n`: covers `a ≤ 1/n` for n ≥ 2.
- `center_window_log`: covers `a ≤ k/(2n)` when `6 ≤ n`, `1 ≤ k` and `2·3^k ≤ n`.
- `center_window_nat_log`: covers `a ≤ Nat.log 3 (n / 2)/(2n)` for n ≥ 6, with **ℕ floor division** `n / 2` and floor log₃. For 6 ≤ n ≤ 17 the window is 1/(2n), smaller than the inv_n window. For 18 ≤ n ≤ 53 it equals 1/n. It is wider only for n ≥ 54. It is the instance `k = Nat.log 3 (n/2)` of the log version.
- `quarter_window_third_inv_n`: for n ≥ 3 and `0 ≤ a ≤ 1/(2n)`, `sendovRadius ≤ 1 − 1/(3n)` and `< 1 − 1/(4n)`. The second conjunct is redundant, and `a = 0` is included.

**Structural barriers.**
- `borcea_two_variance_implies_inv_n` is **conditional on the explicit higher-order hypothesis `hBorcea`**: for every admissible p and every root tuple, some critical point satisfies `‖ζ − a‖² ≤ rootTwoVarianceSq`. Under that hypothesis, 1/n is valid. The hypothesis itself is not proved.
- `borcea_two_variance_cannot_exceed_inv_n`: for n ≥ 3 and c > 1/n, some `a ∈ (0,1)` has `1 − c·a(1 − a) < √var(cap tuple)`. This is a numeric comparison only. It does not assert that the cap tuple is admissible or say anything about its critical points.
- `sc2_single_cluster_eliminates_below_one_third`: for n ≥ 4, c < 1/3 and small ε, the single-cluster polynomial with `a = 1 − ε` and `R = 1 − c·a·ε` fails `HasUnitDiskRoots`. Only the closed-disk conjunct can fail.
- `sc2SingleClusterMargin_tendsto_slope`: for n ≥ 4 and c < 1/2, `Margin/ε → (3c − 1)n` as ε → 0⁺. The filter is `nhdsWithin 0 (Ioi 0)`.
- `two_channel_boundary_feasible`: for n ≥ 4 and threshold < c ≤ 1, with `xt = 1 − ξε`, both channel inequalities hold for all small ε. This is a feasibility statement about real inequalities. No polynomial is constructed. `m = n − 1` and `m − 1` are ℕ subtractions and do not truncate.
- `xiOrig_lt_xiPol_iff` (n ≥ 3): `xiOrig < xiPol ↔ threshold < c`.
- `twoChannelBdryThreshold_lt_three_over_two_n` (n ≥ 3): `threshold < 3/(2n)`.

**Supporting channel, Cohn, quartic, Schur–Cohn and extremal-constant propositions.**
- `polar_channel_P_R` (m ≥ 1, 0 < a < 1, R > 0, critical points at distance ≥ R): `1 ≤ ∫₀¹ polarQuad^(m/2)`. This uses a real exponent (rpow). Neither `R ≤ 1` nor `a < R` is assumed.
- `polar_strictly_implies_gt_xtGL`: polar integral ≥ 1 and the side conditions imply `xtGL < xt`.
- `origin_channel_exact` (m ≥ 2, 0 < a < R ≤ 1): gives the stated bound on `(m + 1)R^m`. The bound uses complex `qt_j = R/(a − w_j)`, `mu` with `(1/m : ℝ)` cast to ℂ, and the exponent `↑(m − 1)/2` (ℕ subtraction cast to ℝ, then rpow).
- `origin_channel_tangent_elim`: a pure real inequality.
- `cohn_SC2_general`: `‖e_{m−1} − conj(e₁)e_m‖ ≤ 1 − |e_m|²` for points in the closed disk. At m = 0 it holds with equality, 0 ≤ 0.
- `quartic_golden_identity` is an **inequality** despite its name. No range condition on a is assumed.
- `quartic_polar_secant_majorant`: the polar integral with exponent 3/2 (real) is ≥ 1, which implies a cubic-polynomial inequality. The left side uses `(1 − a³)`. At `xt = 1` this matches `quarticScalarPolarJ3 ≥ 1` exactly.
- `quartic_scalar_polar_sharp_one_sixth`: for c > 1/6, near a = 1, `J3(a, 1 − c·a(1 − a)) > 1`.
- `schurCohn_step_open_disk`: from roots of q in the **open** disk, it concludes that roots of p are in the **open** disk. The hypothesis `|p₀| < |p_d|` forces `natDegree p = d`, so `polyRev` does not truncate. Contrast this with the **closed** disk in `HasUnitDiskRoots`, which the `miller_nonconj_qi_n12` witness uses.
- `isValidSendovGapConst_iff_le_sendovGapConst` (n ≥ 2) has three conjuncts:
  - (i) `valid c ↔ ↑c ≤ sendovGapConst n` in **EReal**;
  - (ii) any real upper bound U of the valid set gives `sendovGapConst n ≤ ↑U`;
  - (iii) if the valid set is nonempty, then `↑(sSup_ℝ valid) = sendovGapConst n`.

  Taken together, (i) and (iii) rule out the junk case of an unbounded valid set: an unbounded set would force `⊤ = ↑0`. So a nonempty valid set has a real maximum equal to the EReal constant.

## 4. Independent check of the 77 kernel footguns

I re-scanned every flagged declaration against its Lean expression. None produces junk-truth in a stated conclusion.

- **`division_operator` (53).** Real, complex, ℕ or ℚ division.
  - Every theorem-level division has a provably nonzero denominator: numeric literals, `n ≥ 2`, `a ∈ (0,1)`, `R > 0`, or `‖w_j − a‖ ≥ R > 0` for `R/(a − w_j)`.
  - Definition-level zero denominators occur only at parameters excluded wherever the definitions are used. The cases are `n = 0` in `rootCentroid`, `xiOrig` and the threshold, `a = 0` in `xtGL` and `Q0`/`Qp0`, `R = 0` in `polarQuad`/`originQuad`/`originB`/`J3`, and `a² = 1` in `J3`.
  - The one ℕ division (`n / 2` in `center_window_nat_log`) is deliberate floor division and only narrows the window, as noted above.
  - The ℚ divisions in the defeat witness are exact.
- **`junk_value_api` (17).**
  - `natDegree` is fine: monic in `HasUnitDiskRoots`, and forced exact in `schurCohn` by `|p₀| < |p_d|`.
  - `Real.sqrt` arguments are nonnegative wherever used (`a ∈ (0,1)`, sums of squares, variance ≥ 0).
  - `sInf`/`sSup` in `nearestCritDist`/`sendovRadius` are genuine for `n ≥ 2`, `a ∈ [0,1]` and junk 0 otherwise. `sendovGapConst` uses only `a ∈ (0,1)`. `cubic_sendov_gap_exact` and part (iii) of the iff theorem are immune, as argued above.
  - `Nat.log` behaves as floor log₃.
  - `intervalIntegral`: every integrand is continuous on [0,1], because the quadratic is ≥ 0 and the exponent is > 0. Junk 0 would make each conclusion harder or each hypothesis false, never vacuously true.
- **`nat_truncating_sub` (6).** In `originA`, `originB` and `Qp0`, `n − 1` truncates only at `n = 0`. Every theorem instantiates these at `m + 1` or `n ≥ 4`. In `polyRev`, `d − k` has `k ≤ d`. `origin_channel_exact` has `m − 1` with m ≥ 2. `two_channel_boundary_feasible` has `n − 1` and `m − 1` with n ≥ 4. No truncation is reachable.
- **`modulo_operator` (1).** `n % 2` and `j % 2` in `borceaCapRoots` are the intended parity split. The two branches use opposite parity conventions for `j`, which is consistent with their index offsets.

**Not flagged by the packet but visible in the expressions:**
- Real exponents `^(m/2)`, `^(3/2)` and `^(↑(m − 1)/2)` are `Real.rpow`. Their bases are nonnegative under the stated hypotheses, so the negative-base convention does not arise.
- `∀ c ∈ [3/10, 31/100]` is list membership, not an interval.
- `quarter_window_third_inv_n`'s second conjunct and `miller_nonconj_qi_n12`'s final conjunct are implied by the other conjuncts.
- The `c = 0` content (radius 1) is not asserted for general n by any theorem in the packet. Only the endpoint facts, the center windows and the n = 3, 4 validity results bear on it.
