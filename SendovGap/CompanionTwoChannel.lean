/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap.CompanionCertA
public import SendovGap.CompanionCertB
public import SendovGap.CompanionCertC
public import SendovGap.CompanionCertD

public import Mathlib.Tactic.IntervalCases

/-!
# SendovGap.CompanionTwoChannel

Top-level assembly of the Borcea-independent multi-degree Two-Channel theorem
(`C24` / Proposition 3.2):
- `IsValidSendovGapConst 4 (11 / 50)` for degree `4`, and
- `IsValidSendovGapConst n (1 / (n : ℝ))` for every degree `5 ≤ n ≤ 20`,

proved unconditionally inside the pure Lean 4 kernel (`0 sorry`, `0 native_decide`,
standard 3 axioms only) by dispatching across the 4 parallel certificate shards
`CompanionCertA..D`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SendovGap

/-- Companion Borcea-independent multi-degree Two-Channel bound (`C24`):
`11 / 50` is admissible for degree `4`, and `1 / n` is admissible for every degree
`5 ≤ n ≤ 20`, proved unconditionally in the pure Lean 4 kernel without invoking
Borcea's 2-variance theorem. -/
theorem companion_two_channel_bounds_4_to_20 :
    IsValidSendovGapConst 4 (11 / 50) ∧
      ∀ n : ℕ, 5 ≤ n → n ≤ 20 → IsValidSendovGapConst n (1 / (n : ℝ)) := by
  refine ⟨companion_valid_n4, ?_⟩
  intro n h5 h20
  interval_cases n
  · simpa using companion_valid_n5
  · simpa using companion_valid_n6
  · simpa using companion_valid_n7
  · simpa using companion_valid_n8
  · simpa using companion_valid_n9
  · simpa using companion_valid_n10
  · simpa using companion_valid_n11
  · simpa using companion_valid_n12
  · simpa using companion_valid_n13
  · simpa using companion_valid_n14
  · simpa using companion_valid_n15
  · simpa using companion_valid_n16
  · simpa using companion_valid_n17
  · simpa using companion_valid_n18
  · simpa using companion_valid_n19
  · simpa using companion_valid_n20

end SendovGap
