import Mathlib

theorem Conjectures.Cuts.Task4424f8e89a8a766c0e5833ab :
    ∀ (x1 : ℕ), Even x1 → (0 : ℕ) < {x3 : Fin (12 : ℕ) → ℕ | ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ x1 = x4 + x5 + ∑ x6 : Fin (12 : ℕ), (2 : ℕ) ^ (x3 x6 + (1 : ℕ))}.ncard → ∃ (x4 : ℕ) (x5 : ℕ), Nat.Prime x4 ∧ Nat.Prime x5 ∧ ∃ (x6 : Fin (12 : ℕ) → ℕ), x1 = x4 + x5 + ∑ x7 : Fin (12 : ℕ), (2 : ℕ) ^ (x6 x7 + (1 : ℕ)) := by
  intro x1 _ h
  obtain ⟨x3, hx3⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  obtain ⟨x4, x5, hp4, hp5, heq⟩ := hx3
  exact ⟨x4, x5, hp4, hp5, x3, heq⟩
