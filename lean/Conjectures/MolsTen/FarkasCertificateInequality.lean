import Mathlib

theorem Conjectures.MolsTen.FarkasCertificateInequality : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ), (∀ j, 0 ≤ x j) → (∀ i, ∑ j, A i j * x j = b i) → (∀ j, 0 ≤ ∑ i, y i * A i j) → 0 ≤ ∑ i, y i * b i := by
  intro m n A b x y hx hAx hyA
  have heq : ∑ i, y i * b i = ∑ j, x j * (∑ i, y i * A i j) := by
    calc ∑ i, y i * b i = ∑ i, ∑ j, y i * (A i j * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← hAx i, Finset.mul_sum]
      _ = ∑ j, x j * (∑ i, y i * A i j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
  rw [heq]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (hyA j)
