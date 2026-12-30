/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap.Defs
public import SendovGap.Basic
public import SendovGap.QuarticCert
public import SendovGap.CubicAndQuartic
public import SendovGap.MillerCert
public import SendovGap.MillerRefutation
public import SendovGap.BoundaryAndWindows
public import SendovGap.Supporting
public import SendovGap.PackedHorner
public import SendovGap.CompanionAnalytic
public import SendovGap.CompanionCertA
public import SendovGap.CompanionCertB
public import SendovGap.CompanionCertC
public import SendovGap.CompanionCertD
public import SendovGap.CompanionTwoChannel

/-!
# SendovGap

Pure-kernel Lean 4 (`v4.35.0`) formalization of quantitative Sendov critical-gap constants `c_n`.
The library proves 28 of the paper's 30 numbered claims in full (10 of 10 main and 18 of 20 supporting).
Supporting claim `C28` is conditional on Borcea's 2-variance inequality (`hBorcea`), and `C30` (`c_4 ≤ 1/3`) is cited from Miller (2005).
For the 46 theorems selected in `comparator.json` for Palomar comparison, completed local verification
is recorded in `SendovGap/receipt.json` while independent Palomar Comparator replay is pending submission.
`Solution.lean` and the audited `SendovGap` library declarations use only the standard 3 axioms, with
`0 sorry` and `0 native_decide`. The 46 intentional placeholders are in `Challenge.lean`.

- `SendovGap.Basic`: Unit-disk polynomial framework (`HasUnitDiskRoots`,
  `SatisfiesSendovGap`, `IsValidSendovGapConst`), Gauss–Lucas, universal Cohn `SC2`
  inequality (`cohn_SC2_general`), `R`-scaled Polar and Origin channels, Borcea
  2-variance deduction of `c_n ≥ 1 / n` (explicit hypothesis, zero custom axioms),
  and zero-GCD integer Bernstein positivity engine.
- `SendovGap.QuarticCert`: Zero-GCD scaled-integer polynomial engine (`SPoly`) and
  all `12` pure-kernel `decide` certificates (`384` Bernstein checks) for `c_4 ≥ 31 / 100`.
- `SendovGap.CubicAndQuartic`: Self-contained complex cubic exact theorem `c_3 = 1 / 3`
  with rational sharpness family (Theorem 1.1), computer-free complex quartic SOS
  `c_4 ≥ 1 / 6` (Theorem 1.2), division-free `Golden-Quartic` Schur–Cohn inequality
  (`quartic_golden_identity`), and unconditional complex quartic lower bound `c_4 ≥ 31 / 100` (Theorem 1.3).
- `SendovGap.MillerCert`: Zero-GCD Bareiss-scaled real-integer (`List ℤ`) and
  Gaussian-integer (`List (ℤ × ℤ)`) Marden–Schur–Cohn witness checkers and pure-kernel
  `decide` certificates for all `11` exact `ℚ[i]` adversarial witnesses (Theorems 1.4–1.7).
- `SendovGap.MillerRefutation`: Pure-kernel Marden–Schur–Cohn open-unit-disk theorem
  (`schurCohn_step_open_disk`), soundness bridges, all `11` certified upper bounds
  (`n ∈ {4, 5, 6, 8, 11, 12, 15, 20, 25, 30}` plus non-conjugate nonreal `n = 12`),
  unconditional refutations of universal `c_n ≥ 1 / 3` and Miller's 2004 conjecture
  `c_n ≥ 3 / 10`, two-sided quartic sandwich `31 / 100 ≤ c_4 ≤ 3077500 / 8630697`, and
  combined separation `c_30 ≤ 7600 / 26477 < 3 / 10 < 31 / 100 ≤ c_4`.
- `SendovGap.BoundaryAndWindows`: Two-Channel boundary threshold `< 3 / (2n)` for `n ≥ 3`
  (Theorem 1.8 / `thm:twoch`) and strict first-order slope ordering `xiOrig_lt_xiPol_iff`
  for `n ≥ 3` (Proposition `prop:slopes` / `C25`), redundancy of scalar Gauss–Lucas behind
  Polar for `m ≥ 1` (`n = m + 1 ≥ 2`), `0 < a < 1`, `R > 0`, `-1 ≤ xt`, and `-1 ≤ xtGL a R`
  (Theorem 1.9), `SC2`
  single-cluster boundary limit `1 / 3` for `n ≥ 4` (Theorem 1.10 & Corollary 4.3), doubled
  `[0, 1 / n]` center window for `n ≥ 2` (Theorem 1.12), logarithmic
  `[0, ⌊log₃(n / 2)⌋ / (2n)]` center window for `n ≥ 6` (Theorem 1.13), and exact `1 / n`
  cap of Borcea 2-variance for `n ≥ 3` (Theorem 1.11).
- `SendovGap.Supporting`: Pure-kernel formalizations closing the remaining written
  supporting propositions (`C14` admissible-constant `EReal` characterization, `C22`
  degree-4 scalar polar sharpness at `1 / 6`, `C26` one-way constructive boundary feasibility
  of the scalar two-channel relaxation setting `|Jt| = |μ| = 1` for `n ≥ 4` and
  `twoChannelBdryThreshold n < c ≤ 1`, `C29` quarter-window bound `1 - 1 / (3 n)`, plus
  unconditional all-degree admissibility at `c = -2 n`).
- `SendovGap.PackedHorner`: Pure-kernel Kronecker polynomial-identity engine
  (`poly_eq_of_eval_big`, `polyNorm1` algebra) and balanced-base homogeneous Horner
  positivity engine (`goodBox`, `checkBoxesCover`, `checkBoxesCover_sound`).
- `SendovGap.CompanionAnalytic`: All-degree (`n ≥ 4`) Borcea-independent Two-Channel
  analytic reductions (even/odd Polar Cauchy–Schwarz, even/odd Origin `m_cap` secant
  majorant, cleared-integer LCM integration) and assembly theorem
  `isValidSendovGapConst_of_cuts`.
- `SendovGap.CompanionCertA` .. `SendovGap.CompanionCertD` & `SendovGap.CompanionTwoChannel`:
  Sharded pure-kernel `decide +kernel` Two-Channel Bernstein certificates (`110` merged cuts,
  `311` `goodBox` intervals across all `17` degrees `4 ≤ n ≤ 20`) proving `C24`
  (`companion_two_channel_bounds_4_to_20`: `c_4 ≥ 11 / 50` and `c_n ≥ 1 / n` for all
  `5 ≤ n ≤ 20`) unconditionally without invoking Borcea's 2-variance theorem.
-/
