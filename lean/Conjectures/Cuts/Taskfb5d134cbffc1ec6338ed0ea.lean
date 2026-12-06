import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Cuts.Taskfb5d134cbffc1ec6338ed0ea :
∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ) := by
  refine ⟨10 ^ 12 + 1, ?_⟩
  intro n hn hb
  exact (Nat.not_succ_le_self (10 ^ 12) (Nat.le_trans hn hb)).elim
