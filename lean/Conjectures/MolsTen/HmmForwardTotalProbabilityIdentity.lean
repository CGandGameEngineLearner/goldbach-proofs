import Mathlib

theorem Conjectures.MolsTen.HmmForwardTotalProbabilityIdentity : ∀ (m n : ℕ) (alpha : Fin m → ℝ) (T : Fin m → Fin n → ℝ) (e : Fin n → ℝ), (∀ i, 0 ≤ alpha i) → (∀ i j, 0 ≤ T i j) → (∀ i, ∑ j, T i j = 1) → (∀ j, 0 ≤ e j) → (∀ j, e j ≤ 1) → ∑ j, ∑ i, alpha i * T i j = ∑ i, alpha i ∧ ∑ j, e j * (∑ i, alpha i * T i j) ≤ ∑ i, alpha i := by
  intro m n alpha T e halpha hT hrow he0 he1
  have heq : ∑ j, ∑ i, alpha i * T i j = ∑ i, alpha i := by
    calc ∑ j, ∑ i, alpha i * T i j = ∑ i, ∑ j, alpha i * T i j :=
          Finset.sum_comm
      _ = ∑ i, alpha i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum, hrow i, mul_one]
  refine ⟨heq, ?_⟩
  calc ∑ j, e j * (∑ i, alpha i * T i j)
      ≤ ∑ j, ∑ i, alpha i * T i j := by
        apply Finset.sum_le_sum
        intro j _
        have hS : 0 ≤ ∑ i, alpha i * T i j :=
          Finset.sum_nonneg fun i _ => mul_nonneg (halpha i) (hT i j)
        calc e j * (∑ i, alpha i * T i j)
            ≤ 1 * (∑ i, alpha i * T i j) :=
              mul_le_mul_of_nonneg_right (he1 j) hS
          _ = ∑ i, alpha i * T i j := one_mul _
    _ = ∑ i, alpha i := heq
