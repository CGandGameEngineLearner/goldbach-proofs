import Mathlib

theorem Conjectures.Cuts.Task18e1257e2e2d6413c6f218e9 : (∀ (N : ℕ),
    (∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧
      ∃ (a : Fin 5 → ℕ), N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1)) →
    (∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ q ≤ p ∧
      ∃ (a : Fin 5 → ℕ), N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1))) := by
  intro N h
  obtain ⟨p, q, hp, hq, hpq, a, ha⟩ := h
  refine ⟨q, p, hq, hp, hpq, a, ?_⟩
  rw [add_comm p q] at ha
  exact ha
