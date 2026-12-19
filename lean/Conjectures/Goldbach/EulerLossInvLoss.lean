import Mathlib

theorem Conjectures.Goldbach.EulerLossInvLoss :
    ∀ (z : ℂ) (r : ℝ), ‖z‖≤r → r<1 → ‖(1-z)⁻¹-1‖≤r/(1-r) := by
  intro z r hz hr
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hr
  have hne : (1:ℂ) - z ≠ 0 := by
    intro h
    have hz' : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz'] at hz1
    norm_num at hz1
  have hdiff : (1-z)⁻¹ - 1 = (1-z)⁻¹ * z := by
    field_simp [hne]
    ring
  have hnorm : (1:ℝ) - ‖z‖ ≤ ‖(1:ℂ) - z‖ := by
    calc (1:ℝ) - ‖z‖ = ‖(1:ℂ)‖ - ‖z‖ := by norm_num
    _ ≤ ‖(1:ℂ) - z‖ := norm_sub_norm_le (1:ℂ) z
  have hrpos : 0 < 1 - r := by linarith
  have hinv : ‖(1:ℂ) - z‖⁻¹ ≤ (1-r)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hrpos (by linarith)
  calc ‖(1-z)⁻¹ - 1‖ = ‖(1-z)⁻¹ * z‖ := by rw [hdiff]
  _ = ‖(1-z)⁻¹‖ * ‖z‖ := norm_mul _ _
  _ = ‖(1:ℂ) - z‖⁻¹ * ‖z‖ := by rw [norm_inv]
  _ ≤ (1-r)⁻¹ * r := by
      exact mul_le_mul hinv hz (norm_nonneg z) (by positivity)
  _ = r/(1-r) := by rw [div_eq_mul_inv]; ring
