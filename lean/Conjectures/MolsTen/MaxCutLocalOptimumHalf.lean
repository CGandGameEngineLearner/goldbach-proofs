import Mathlib

theorem Conjectures.MolsTen.MaxCutLocalOptimumHalf : (∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (s : Fin n → ℝ), (∀ i j, 0 ≤ w i j) → (∀ i, s i ^ 2 = 1) → (∀ i, s i * (∑ j, w i j * s j) ≤ 0) → ∑ i, ∑ j, w i j ≤ ∑ i, ∑ j, w i j * (1 - s i * s j)) := by
  intro n w s _ _ h
  apply Finset.sum_le_sum
  intro i _
  have hh := h i
  rw [Finset.mul_sum] at hh
  simp_rw [show ∀ j, w i j * (1 - s i * s j) = w i j - s i * (w i j * s j) from fun j => by ring, Finset.sum_sub_distrib]
  linarith
