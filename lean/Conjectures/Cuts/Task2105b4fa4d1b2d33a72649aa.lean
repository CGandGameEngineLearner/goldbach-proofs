import Mathlib

theorem Conjectures.Cuts.Task2105b4fa4d1b2d33a72649aa :
    (∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) →
      |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) := by
  intro x1 hx2 hlog hx9
  exfalso
  have hx1pos : (0 : ℝ) < x1 := by linarith
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ (9 : ℕ) := by positivity
  have hle : Real.log x1 ≤ Real.log ((10 : ℝ) ^ (9 : ℕ)) :=
    (Real.log_le_log_iff hx1pos h10pos).mpr hx9
  have hpow : Real.log ((10 : ℝ) ^ (9 : ℕ)) = (9 : ℝ) * Real.log (10 : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have h10 : Real.log (10 : ℝ) ≤ (9 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [hpow] at hle
  nlinarith
