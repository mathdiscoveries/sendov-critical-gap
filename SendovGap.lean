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

/-!
# SendovGap

Pure-kernel Lean 4 (`v4.35.0`) formalization of quantitative Sendov critical-gap
constants `c_n` (`sendov-critical-gap`):

- `SendovGap.Basic`: Unit-disk polynomial framework (`HasUnitDiskRoots`,
  `SatisfiesSendovGap`, `IsValidSendovGapConst`), Gauss–Lucas, universal Cohn `SC2`
  identity (`cohn_SC2_general`), `R`-scaled Polar and Origin channels, Borcea
  2-variance deduction of `c_n ≥ 1 / n` (explicit hypothesis, zero custom axioms),
  and zero-GCD integer Bernstein positivity engine.
- `SendovGap.QuarticCert`: Zero-GCD scaled-integer polynomial engine (`SPoly`) and
  all `12` pure-kernel `decide` certificates (`384` Bernstein checks) for `c_4 ≥ 31 / 100`.
- `SendovGap.CubicAndQuartic`: Self-contained complex cubic exact theorem `c_3 = 1 / 3`
  with rational sharpness family (Theorem 1.1), computer-free complex quartic SOS
  `c_4 ≥ 1 / 6` (Theorem 1.2), division-free `Golden-Quartic` Schur–Cohn identity,
  and unconditional complex quartic lower bound `c_4 ≥ 31 / 100` (Theorem 1.3).
- `SendovGap.MillerCert`: Zero-GCD Bareiss-scaled real-integer (`List ℤ`) and
  Gaussian-integer (`List (ℤ × ℤ)`) Marden–Schur–Cohn witness checkers and pure-kernel
  `decide` certificates for all `11` exact `ℚ[i]` adversarial witnesses (Theorems 1.4–1.7).
- `SendovGap.MillerRefutation`: Pure-kernel Marden–Schur–Cohn open-unit-disk theorem
  (`schurCohn_step_open_disk`), soundness bridges, all `11` certified upper bounds
  (`n ∈ {4, 5, 6, 8, 11, 12, 15, 20, 25, 30}` plus non-conjugate nonreal `n = 12`),
  unconditional refutations of universal `c_n ≥ 1 / 3` and Miller's 2004 conjecture
  `c_n ≥ 3 / 10`, two-sided quartic sandwich `31 / 100 ≤ c_4 ≤ 3077500 / 8630697`, and
  combined separation `c_30 ≤ 7600 / 26477 < 3 / 10 < 31 / 100 ≤ c_4`.
- `SendovGap.BoundaryAndWindows`: All-`n` Two-Channel boundary ceiling `< 3 / (2n)`
  (Theorem 1.8), universal redundancy of scalar Gauss–Lucas behind Polar (Theorem 1.9),
  universal `SC2` single-cluster boundary limit `1 / 3` (Theorem 1.10 & Corollary 4.3), all-`n`
  doubled `[0, 1 / n]` and logarithmic `[0, ⌊log₃(n / 2)⌋ / (2n)]` center windows
  (Theorems 1.12–1.13), and exact `1 / n` cap of Borcea 2-variance (Theorem 1.11).
- `SendovGap.Supporting`: Pure-kernel formalizations closing the remaining written
  supporting propositions (`C14` admissible-constant `EReal` characterization, `C22`
  degree-4 scalar polar sharpness at `1 / 6`, `C26` all-degree two-channel boundary
  feasibility, `C29` quarter-window bound `1 - 1 / (3 n)`, plus unconditional
  all-degree admissibility at `c = -2 n`).
-/
