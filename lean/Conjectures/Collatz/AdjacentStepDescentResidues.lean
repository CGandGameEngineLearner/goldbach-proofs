import Mathlib

theorem Conjectures.Collatz.AdjacentStepDescentResidues : (∀ n : ℕ, 1 < n → (Even n ∨ n % 4 = 1) → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ (2 * m = n ∨ 4 * m = 3 * n + 1)) := by
  intro n hn h
  rcases h with ⟨k, hk⟩ | hmod
  · exact ⟨k, by omega, by omega, Or.inl (by omega)⟩
  · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    exact ⟨3 * k + 1, by omega, by omega, Or.inr (by omega)⟩
