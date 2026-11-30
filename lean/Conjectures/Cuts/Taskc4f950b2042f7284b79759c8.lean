import Mathlib
import Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34

theorem Conjectures.Cuts.Taskc4f950b2042f7284b79759c8 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x6 ≤ x5 := by
  have premise := Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34
  obtain ⟨cutoff, hbound⟩ := premise
  refine ⟨cutoff, ?_⟩
  intro n hn he
  obtain ⟨p, q, powers, hp, hq, hsum⟩ := hbound n hn he
  rcases le_total q p with hqp | hpq
  · exact ⟨p, q, hp, hq, powers, hsum, hqp⟩
  · refine ⟨q, p, hq, hp, powers, ?_, hpq⟩
    simpa only [Nat.add_comm q p] using hsum
