import Mathlib

theorem Conjectures.Cuts.Refute0a8870449b4845d1dbce40b0 : ¬ (∀ (x1 : ℕ), Even x1 → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ ∃ (x5 : Fin (6 : ℕ) → ℕ), x1 = x3 + x4 + ∑ x6 : Fin (6 : ℕ), (2 : ℕ) ^ (x5 x6 + (1 : ℕ))) := by
  intro h
  obtain ⟨p, q, hp, _, exponents, hzero⟩ := h 0 ⟨0, rfl⟩
  have hp_pos : 0 < p := hp.pos
  omega
