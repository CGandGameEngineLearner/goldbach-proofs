import Mathlib

theorem Conjectures.MolsTen.RandomWalkHarmonicInvariance : ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (h : Fin n → ℝ) (p : ℕ → Fin n → ℝ), (∀ i, h i = ∑ j, P i j * h j) → (∀ k j, p (k + 1) j = ∑ i, p k i * P i j) → ∀ k, ∑ j, p k j * h j = ∑ j, p 0 j * h j := by
  intro n P h p hharm hevol k
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : ∑ j, p (k + 1) j * h j = ∑ j, p k j * h j := by
      calc ∑ j, p (k + 1) j * h j
          = ∑ j, ∑ i, p k i * P i j * h j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hevol k j, Finset.sum_mul]
        _ = ∑ i, p k i * h i := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [hharm i, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
    rw [step, ih]
