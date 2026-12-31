import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Goldbach.AnfLemoineOddPrimesMinmaxStraddle : (∀ n p q : ℕ,
  4 ≤ n → p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → 2 * n + 1 = p + 2 * q →
  min p (2 * q) ≤ n ∧ n < max p (2 * q) ∧ p ≠ 2 * q ∧ 3 ≤ min p q) := by
  intros
  first
  | omega
  | ((try simp_all [Nat.even_iff, Nat.odd_iff]) <;> first | omega | assumption)
  | (solve | grind [abs_le, abs_of_neg, abs_of_pos, Nat.even_iff, Nat.odd_iff])
  | (solve | nlinarith)
  | (simp_all [dvd_def] <;> first | omega | nlinarith)
