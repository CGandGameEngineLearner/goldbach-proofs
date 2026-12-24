import Mathlib

theorem Conjectures.Goldbach.LiouvilleEighthPowerEvenSign : (by
  classical
  exact ∀ m : ℕ, m ≠ 0 → ArithmeticFunction.liouville (m ^ 8) = 1) := by
  intro m hm
  have hsq : ArithmeticFunction.liouville (m * m) = 1 := by
    rw [ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hm, ← mul_pow]
    norm_num
  have h8 : m ^ 8 = (m * m) * ((m * m) * ((m * m) * (m * m))) := by ring
  have e1 : ArithmeticFunction.liouville ((m * m) * ((m * m) * ((m * m) * (m * m)))) =
      ArithmeticFunction.liouville (m * m) * ArithmeticFunction.liouville ((m * m) * ((m * m) * (m * m))) :=
    ArithmeticFunction.liouville_apply_mul (m * m) ((m * m) * ((m * m) * (m * m)))
  have e2 : ArithmeticFunction.liouville ((m * m) * ((m * m) * (m * m))) =
      ArithmeticFunction.liouville (m * m) * ArithmeticFunction.liouville ((m * m) * (m * m)) :=
    ArithmeticFunction.liouville_apply_mul (m * m) ((m * m) * (m * m))
  have e3 : ArithmeticFunction.liouville ((m * m) * (m * m)) =
      ArithmeticFunction.liouville (m * m) * ArithmeticFunction.liouville (m * m) :=
    ArithmeticFunction.liouville_apply_mul (m * m) (m * m)
  rw [h8, e1, e2, e3, hsq]
  norm_num
