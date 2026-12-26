import Mathlib

theorem Conjectures.MolsTen.NewtonDecrementQuadraticBound : ∀ (n : ℕ) (d g : Fin n → ℝ) (D : ℝ), (∀ i, 0 ≤ d i) → (∀ i, d i ≤ D) → 0 ≤ ∑ i, d i * (g i) ^ 2 ∧ ∑ i, d i * (g i) ^ 2 ≤ D * ∑ i, (g i) ^ 2 := by
  intro n d g D hd hdD
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _), ?_⟩
  calc ∑ i, d i * (g i) ^ 2 ≤ ∑ i, D * (g i) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hdD i) (sq_nonneg _)
    _ = D * ∑ i, (g i) ^ 2 := by rw [← Finset.mul_sum]
