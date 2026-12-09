import Mathlib

theorem fixedOrderOneKernelAdapter :
    ∀ z : EuclideanSpace ℝ (Fin 3),
      (if z = 0 then 0 else
        Real.Gamma ((3 - (1 : ℝ)) / 2) /
          (Real.pi ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) * Real.Gamma (1 / 2)) *
          ‖z‖ ^ ((1 : ℝ) - 3)) =
      (2 * Real.pi ^ 2 * ‖z‖ ^ 2)⁻¹ := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  · rw [ite_eq_right hz]
    norm_num only [sub_div, show ((3 - 1 : ℝ) / 2) = 1 by norm_num,
      show (1 : ℝ) - 3 = -(2 : ℝ) by norm_num, Real.Gamma_one, Real.rpow_one]
    rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, Real.rpow_neg (norm_nonneg z), Real.rpow_two]
    rw [mul_right_comm (Real.pi ^ ((3 : ℝ) / 2)) 2 (Real.pi ^ (1 / 2 : ℝ)),
      ← Real.rpow_add Real.pi_pos, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]
    simp only [one_div, mul_inv_rev, mul_comm]

#print axioms fixedOrderOneKernelAdapter
