import Mathlib

theorem Conjectures.Cuts.Task739c243a0683fcedb34d9bae :
    ∀ x1 ≤ (20 : ℕ), ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ x3 < x4 ∧ x4 ≤ x3 + (4 : ℕ) ∧ Nat.Prime x3 ∧ Nat.Prime x4 := by
  intro x1 hx1
  refine ⟨29, 31, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · decide
  · decide
