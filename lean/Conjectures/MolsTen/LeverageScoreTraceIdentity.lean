import Mathlib

theorem Conjectures.MolsTen.LeverageScoreTraceIdentity : ∀ (n : ℕ) (P : Fin n → Fin n → ℝ), (∀ i j, P i j = P j i) → (∀ i j, ∑ k, P i k * P k j = P i j) → ∑ i, P i i = ∑ i, ∑ j, (P i j) ^ 2 := by
  intro n P hsym hidem
  apply Finset.sum_congr rfl
  intro i _
  rw [← hidem i i]
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym j i]
  ring
