import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Recurrence/Decision.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Filter

namespace Recurrence

variable {u : ℕ → ℤ} {L B M M' : ℕ}

def ZerosPeriodicFrom (u : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ n n', B < n → B < n' → n ≡ n' [MOD L] → (u n = 0 ↔ u n' = 0)

theorem ZerosPeriodicFrom.eq_zero_iff (h : ZerosPeriodicFrom u L B) (hL : 0 < L) (n : ℕ) :
    u n = 0 ↔ (n ≤ B + L ∧ u n = 0) ∨ ∃ j ≤ B + L, B < j ∧ u j = 0 ∧ j ≤ n ∧ n ≡ j [MOD L] := by
  refine ⟨fun zero => (le_or_gt n (B + L)).imp (⟨·, zero⟩) fun lt_n => ?_, ?_⟩
  ·
    obtain ⟨j, ⟨lt_j, j_lt⟩, congruent⟩ : ∃ j, (B < j ∧ j < B + 1 + L) ∧ j % L = n % L := by
      simpa only [Finset.mem_image, Finset.mem_Ico] using!
        (Nat.image_Ico_mod (B + 1) L).superset (Finset.mem_range.2 (n.mod_lt hL))
    exact ⟨j, by omega, lt_j, (h j n lt_j (by omega) congruent).2 zero, by omega, congruent.symm⟩
  · rintro (⟨-, zero⟩ | ⟨j, -, lt_j, zero, j_le, congruent⟩)
    · exact zero
    · exact (h n j (lt_j.trans_le j_le) lt_j congruent).2 zero

end Recurrence
