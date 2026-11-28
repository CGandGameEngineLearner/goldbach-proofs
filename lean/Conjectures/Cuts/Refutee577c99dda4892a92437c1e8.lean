import Mathlib

theorem Conjectures.Cuts.Refutee577c99dda4892a92437c1e8 : ¬ (∀ (x1 : ℕ), Even x1 → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ ∃ (x5 : Fin (5 : ℕ) → ℕ), x1 = x3 + x4 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5 x6 + (1 : ℕ))) := by
  intro h
  obtain ⟨p, q, hp, hq, e, he⟩ := h 0 ⟨0, by simp⟩
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  omega
