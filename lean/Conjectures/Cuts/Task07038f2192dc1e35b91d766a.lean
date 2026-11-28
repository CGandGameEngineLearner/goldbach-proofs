import Mathlib

theorem Conjectures.Cuts.Task07038f2192dc1e35b91d766a : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (8 : ℕ) → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card) := by
  refine ⟨2, ?_⟩
  intro n hn h8
  apply Finset.card_pos.mpr
  interval_cases n
  · exact ⟨19, Finset.mem_filter.mpr ⟨by decide, by norm_num1, by norm_num1⟩⟩
  · exact ⟨5, Finset.mem_filter.mpr ⟨by decide, by norm_num1, by norm_num1⟩⟩
  · exact ⟨13, Finset.mem_filter.mpr ⟨by decide, by norm_num1, by norm_num1⟩⟩
  · exact ⟨3, Finset.mem_filter.mpr ⟨by decide, by norm_num1, by norm_num1⟩⟩
  · exact ⟨5, Finset.mem_filter.mpr ⟨by decide, by norm_num1, by norm_num1⟩⟩
  · exact ⟨67, Finset.mem_filter.mpr ⟨by decide, by norm_num1, by norm_num1⟩⟩
  · exact ⟨19, Finset.mem_filter.mpr ⟨by decide, by norm_num1, by norm_num1⟩⟩
