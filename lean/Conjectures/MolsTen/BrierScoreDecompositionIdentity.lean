import Mathlib

theorem Conjectures.MolsTen.BrierScoreDecompositionIdentity : ∀ (n : ℕ) (f ybar : ℝ) (y : Fin n → ℝ), (n : ℝ) * ybar = ∑ i, y i → ∑ i, (f - y i) ^ 2 = (n : ℝ) * (f - ybar) ^ 2 + ∑ i, (y i - ybar) ^ 2 := by
  intro n f ybar y hmean
  have hcross : ∑ i, (y i - ybar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hmean, sub_self]
  calc ∑ i, (f - y i) ^ 2
      = ∑ i, (((f - ybar) ^ 2 + (y i - ybar) ^ 2)
          - (2 * (f - ybar)) * (y i - ybar)) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ((∑ _i : Fin n, (f - ybar) ^ 2) + ∑ i, (y i - ybar) ^ 2)
          - (2 * (f - ybar)) * ∑ i, (y i - ybar) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
    _ = (n : ℝ) * (f - ybar) ^ 2 + ∑ i, (y i - ybar) ^ 2 := by
        rw [hcross, mul_zero, sub_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
