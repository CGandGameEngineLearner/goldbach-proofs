import Mathlib

theorem Conjectures.MolsTen.KmeansVarianceDecomposition : ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ) (c m : Fin d → ℝ), (∀ j, ∑ i, x i j = n * m j) → ∑ i, ∑ j, (x i j - c j) ^ 2 = (∑ i, ∑ j, (x i j - m j) ^ 2) + n * ∑ j, (m j - c j) ^ 2 := by
  intro n d x c m hcent
  have hmid : ∑ i, ∑ j, 2 * (m j - c j) * (x i j - m j) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hinner : ∑ i, (x i j - m j) = 0 := by
      rw [Finset.sum_sub_distrib, hcent j]
      simp
    calc ∑ i, 2 * (m j - c j) * (x i j - m j)
        = 2 * (m j - c j) * ∑ i, (x i j - m j) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hinner, mul_zero]
  have hlast : ∑ i : Fin n, ∑ j, (m j - c j) ^ 2 = n * ∑ j, (m j - c j) ^ 2 := by
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]
  calc ∑ i, ∑ j, (x i j - c j) ^ 2
      = ∑ i, ∑ j, ((x i j - m j) ^ 2 + 2 * (m j - c j) * (x i j - m j)
          + (m j - c j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = (∑ i, ∑ j, (x i j - m j) ^ 2)
        + (∑ i, ∑ j, 2 * (m j - c j) * (x i j - m j))
        + ∑ i, ∑ j, (m j - c j) ^ 2 := by
        simp only [Finset.sum_add_distrib]
        ring
    _ = (∑ i, ∑ j, (x i j - m j) ^ 2) + n * ∑ j, (m j - c j) ^ 2 := by
        rw [hmid, hlast, add_zero]
