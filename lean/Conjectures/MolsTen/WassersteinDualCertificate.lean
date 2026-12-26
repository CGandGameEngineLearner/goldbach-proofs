import Mathlib

theorem Conjectures.MolsTen.WassersteinDualCertificate : ∀ (m n : ℕ) (pi : Fin m → Fin n → ℝ) (mu alpha : Fin m → ℝ) (nu beta : Fin n → ℝ) (c : Fin m → Fin n → ℝ), (∀ i j, 0 ≤ pi i j) → (∀ i, ∑ j, pi i j = mu i) → (∀ j, ∑ i, pi i j = nu j) → (∀ i j, alpha i + beta j ≤ c i j) → (∑ i, alpha i * mu i) + ∑ j, beta j * nu j ≤ ∑ i, ∑ j, pi i j * c i j := by
  intro m n pi mu alpha nu beta c hpi hrow hcol hdual
  have hexpand : (∑ i, alpha i * mu i) + ∑ j, beta j * nu j
      = ∑ i, ∑ j, pi i j * (alpha i + beta j) := by
    have h1 : ∑ i, alpha i * mu i = ∑ i, ∑ j, pi i j * alpha i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hrow i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 : ∑ j, beta j * nu j = ∑ i, ∑ j, pi i j * beta j := by
      calc ∑ j, beta j * nu j
          = ∑ j, ∑ i, pi i j * beta j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← hcol j, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = ∑ i, ∑ j, pi i j * beta j := Finset.sum_comm
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexpand]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hdual i j) (hpi i j)
