import Mathlib

theorem Conjectures.Goldbach.LiouvilleFourthPowerFactorDrop : (by
  classical
  exact ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ArithmeticFunction.liouville (m ^ 4 * n) = ArithmeticFunction.liouville n) := by
  intro m n hm hn
  have hsq : ArithmeticFunction.liouville (m * m) = 1 := by
    rw [ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hm, ← mul_pow]
    norm_num
  have h4 : m ^ 4 * n = (m * m) * ((m * m) * n) := by ring
  have e1 : ArithmeticFunction.liouville ((m * m) * ((m * m) * n)) =
      ArithmeticFunction.liouville (m * m) * ArithmeticFunction.liouville ((m * m) * n) :=
    ArithmeticFunction.liouville_apply_mul (m * m) ((m * m) * n)
  have e2 : ArithmeticFunction.liouville ((m * m) * n) =
      ArithmeticFunction.liouville (m * m) * ArithmeticFunction.liouville n :=
    ArithmeticFunction.liouville_apply_mul (m * m) n
  rw [h4, e1, e2, hsq]
  norm_num
