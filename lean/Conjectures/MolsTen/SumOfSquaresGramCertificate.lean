import Mathlib

theorem Conjectures.MolsTen.SumOfSquaresGramCertificate : ∀ (n m : ℕ) (L : Fin n → Fin m → ℝ) (x : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, (∑ k, L i k * L j k) * x i * x j := by
  intro n m L x
  have heq : ∑ i, ∑ j, (∑ k, L i k * L j k) * x i * x j
      = ∑ k, (∑ i, L i k * x i) ^ 2 := by
    calc ∑ i, ∑ j, (∑ k, L i k * L j k) * x i * x j
        = ∑ i, ∑ j, ∑ k, (L i k * x i) * (L j k * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = ∑ i, ∑ k, ∑ j, (L i k * x i) * (L j k * x j) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (L i k * x i) * (L j k * x j) := Finset.sum_comm
      _ = ∑ k, (∑ i, L i k * x i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [sq, Finset.sum_mul_sum]
  rw [heq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _
