import Mathlib

theorem Conjectures.Goldbach.LiouvilleSquareFactorOne : (by
  classical
  exact ∀ n : ℕ, n ≠ 0 → ArithmeticFunction.liouville (n ^ 2) = 1) := by
  intro n hn
  rw [sq, ArithmeticFunction.liouville_apply_mul, ← sq, ArithmeticFunction.liouville_apply hn]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num
