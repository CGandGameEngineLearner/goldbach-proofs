import Mathlib

theorem Conjectures.MolsTen.AucRankPairCountingBound : ∀ (m n : ℕ) (c d t : Fin m → Fin n → ℝ), (∀ i j, c i j + d i j + t i j = 1) → (∀ i j, c i j ≤ 1) → ∑ i, ∑ j, c i j + ∑ i, ∑ j, d i j + ∑ i, ∑ j, t i j = (m : ℝ) * (n : ℝ) ∧ ∑ i, ∑ j, c i j ≤ (m : ℝ) * (n : ℝ) := by
  intro m n c d t hsum hc
  have heq : ∑ i, ∑ j, c i j + ∑ i, ∑ j, d i j + ∑ i, ∑ j, t i j
      = (m : ℝ) * (n : ℝ) := by
    have h : ∑ i, ∑ j, (c i j + d i j + t i j) = (m : ℝ) * (n : ℝ) := by
      simp [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_comm]
    simpa [Finset.sum_add_distrib] using h
  refine ⟨heq, ?_⟩
  calc ∑ i, ∑ j, c i j ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact hc i j
    _ = (m : ℝ) * (n : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
