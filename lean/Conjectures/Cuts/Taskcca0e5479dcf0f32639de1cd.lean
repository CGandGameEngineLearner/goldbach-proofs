import Mathlib

theorem Conjectures.Cuts.Taskcca0e5479dcf0f32639de1cd : (∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ Nat.Prime x2) := by
  intro n
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, by omega, hpp⟩
