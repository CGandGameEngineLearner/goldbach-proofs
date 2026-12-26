import Mathlib

theorem Conjectures.MolsTen.LayernormNormalizationIdentity : ∀ (n : ℕ) (x : Fin n → ℝ) (mu sg : ℝ), sg ≠ 0 → mu = (∑ i, x i) / (n : ℝ) → sg ^ 2 = (∑ i, (x i - mu) ^ 2) / (n : ℝ) → ∑ i, (x i - mu) / sg = 0 ∧ ∑ i, ((x i - mu) / sg) ^ 2 = (n : ℝ) := by
  intro n x mu sg hsg hmu hvar
  have hn : (n : ℝ) ≠ 0 := by
    rintro h
    have hn0 : n = 0 := by exact_mod_cast h
    subst hn0
    simp at hvar
    exact hsg (by simpa using hvar)
  have hsumx : ∑ i, (x i - mu) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hmu, mul_div_cancel₀ _ hn, sub_self]
  have h1 : ∑ i, (x i - mu) / sg = 0 := by
    rw [← Finset.sum_div, hsumx, zero_div]
  have hvarsum : ∑ i, (x i - mu) ^ 2 = sg ^ 2 * (n : ℝ) := by
    rw [hvar, div_mul_cancel₀ _ hn]
  have h2 : ∑ i, ((x i - mu) / sg) ^ 2 = (n : ℝ) := by
    calc ∑ i, ((x i - mu) / sg) ^ 2
        = (∑ i, (x i - mu) ^ 2) / sg ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          rw [div_pow]
      _ = (n : ℝ) := by
          rw [hvarsum, mul_div_cancel_left₀ _ (pow_ne_zero 2 hsg)]
  exact ⟨h1, h2⟩
