import Mathlib

theorem Conjectures.MolsTen.NashWelfareKktCertificate : ∀ (m n : ℕ) (v x x' : Fin m → Fin n → ℝ) (lam : Fin n → ℝ), (∀ i j, 0 ≤ x' i j) → (∀ j, ∑ i, x' i j = 1) → (∀ i, 0 < ∑ j, v i j * x i j) → (∀ i, 0 < ∑ j, v i j * x' i j) → (∀ i j, v i j ≤ lam j * ∑ k, v i k * x i k) → ∑ j, lam j = m → ∑ i, Real.log (∑ j, v i j * x' i j) ≤ ∑ i, Real.log (∑ j, v i j * x i j) := by
  intro m n v x x' lam hx' hcol hu hu' hkkt hlam
  set u : Fin m → ℝ := fun i => ∑ j, v i j * x i j with hu_def
  set u' : Fin m → ℝ := fun i => ∑ j, v i j * x' i j with hu'_def
  have hratio : ∀ i, u' i / u i ≤ ∑ j, lam j * x' i j := by
    intro i
    rw [div_le_iff₀ (hu i)]
    calc u' i
        = ∑ j, v i j * x' i j := rfl
      _ ≤ ∑ j, (lam j * u i) * x' i j := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hkkt i j) (hx' i j)
      _ = (∑ j, lam j * x' i j) * u i := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hsum_ratio : ∑ i, u' i / u i ≤ m := by
    calc ∑ i, u' i / u i
        ≤ ∑ i, ∑ j, lam j * x' i j := by
          apply Finset.sum_le_sum
          intro i _
          exact hratio i
      _ = ∑ j, lam j * ∑ i, x' i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ = m := by
          rw [← hlam]
          apply Finset.sum_congr rfl
          intro j _
          rw [hcol j, mul_one]
  have hpoint : ∀ i, Real.log (u' i) ≤ Real.log (u i) + (u' i / u i - 1) := by
    intro i
    have hlog : Real.log (u' i / u i) ≤ u' i / u i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hu' i) (hu i))
    rw [Real.log_div (hu' i).ne' (hu i).ne'] at hlog
    linarith
  calc ∑ i, Real.log (u' i)
      ≤ ∑ i, (Real.log (u i) + (u' i / u i - 1)) := by
        apply Finset.sum_le_sum
        intro i _
        exact hpoint i
    _ = (∑ i, Real.log (u i)) + (∑ i, u' i / u i) - m := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        ring
    _ ≤ ∑ i, Real.log (u i) := by linarith [hsum_ratio]
