import Mathlib

theorem Conjectures.MolsTen.SecureAggregationMaskCancellation : ∀ (n : ℕ) (x : Fin n → ℝ) (m : Fin n → Fin n → ℝ), (∀ i j, m i j = -m j i) → ∑ i, (x i + ∑ j, m i j) = ∑ i, x i := by
  intro n x m hm
  have hmask : ∑ i, ∑ j, m i j = 0 := by
    have hneg : ∑ i, ∑ j, m i j = -(∑ i, ∑ j, m i j) := by
      calc ∑ i, ∑ j, m i j = ∑ j, ∑ i, m i j := Finset.sum_comm
        _ = ∑ i, ∑ j, -m i j := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hm j i
        _ = -(∑ i, ∑ j, m i j) := by
            simp [Finset.sum_neg_distrib]
    linarith
  rw [Finset.sum_add_distrib, hmask, add_zero]
