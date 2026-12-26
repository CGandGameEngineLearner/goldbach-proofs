import Mathlib

theorem Conjectures.MolsTen.MarkovKernelTvContraction : ∀ (m n : ℕ) (p q : Fin m → ℝ) (K : Fin m → Fin n → ℝ), (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) → ∑ j, |∑ i, (p i - q i) * K i j| ≤ ∑ i, |p i - q i| := by
  intro m n p q K hK hrow
  calc ∑ j, |∑ i, (p i - q i) * K i j|
      ≤ ∑ j, ∑ i, |p i - q i| * K i j := by
        apply Finset.sum_le_sum
        intro j _
        calc |∑ i, (p i - q i) * K i j| ≤ ∑ i, |(p i - q i) * K i j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |p i - q i| * K i j := by
              apply Finset.sum_congr rfl
              intro i _
              rw [abs_mul, abs_of_nonneg (hK i j)]
    _ = ∑ i, |p i - q i| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, hrow i, mul_one]
