import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.AnfLinearPPlus3qParityBounds : (∀ n p q : ℕ,
  p.Prime → q.Prime → 7 ≤ n → 2 * n = p + 3 * q →
  p % 2 = q % 2 ∧ q < n ∧ p < 2 * n ∧ 3 * q < 2 * n) := by
  intro n p q
  intros
  have := (show Nat.Prime p by assumption).two_le
  have := (show Nat.Prime q by assumption).two_le
  repeat' apply And.intro
  all_goals first | assumption | omega | exact Nat.dvd_mul_right _ _ | exact Nat.dvd_mul_left _ _ | (apply Nat.mul_lt_mul_of_pos_left <;> omega) | (apply Nat.mul_lt_mul_of_pos_right <;> omega) | grind
