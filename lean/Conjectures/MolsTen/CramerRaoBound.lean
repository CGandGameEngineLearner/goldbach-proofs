import Mathlib

theorem Conjectures.MolsTen.CramerRaoBound : (∀ (n : ℕ) (s t : Fin n → ℝ) (theta : ℝ), ∑ i, s i * (t i - theta) = 1 → 1 ≤ (∑ i, s i ^ 2) * (∑ i, (t i - theta) ^ 2)) := by
  intro n s t theta h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) s (fun i => t i - theta)
  rw [h, one_pow] at hcs
  exact hcs
