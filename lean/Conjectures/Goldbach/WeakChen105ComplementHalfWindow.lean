import Mathlib

theorem Conjectures.Goldbach.WeakChen105ComplementHalfWindow : (∀ N p r q : ℕ, N = p + r * q → N < 2 * (r * q) → p < r * q ∧ p < N ∧ N < 2 * (N - p)) := by
  intros; omega
