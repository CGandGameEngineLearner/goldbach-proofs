import Mathlib

theorem Conjectures.Cuts.Refute5307944498e526af733dbc45 : ¬ (∀ (x1 : ℕ), ∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = (2 : ℕ) * x1 ^ (6 : ℕ)) := by
  intro h
  obtain ⟨p, q, hp, _, he⟩ := h 0
  have hpos : 0 < p + q := Nat.add_pos_left hp.pos q
  exact (Nat.ne_of_gt hpos) (by simpa using he)
