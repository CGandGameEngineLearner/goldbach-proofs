import Mathlib

theorem Conjectures.MolsTen.SvmDualMarginCertificate : (∀ (n : ℕ) (alpha y s xi : Fin n → ℝ), (∀ i, 0 ≤ alpha i) → (∀ i, 1 - xi i ≤ y i * s i) → ∑ i, alpha i ≤ ∑ i, alpha i * (y i * s i) + ∑ i, alpha i * xi i) := by
  intro n a y s x ha h
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  exact le_mul_of_one_le_right (ha i) (by linarith [h i])
