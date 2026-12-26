import Mathlib

theorem Conjectures.MolsTen.PopoviciuVarianceBound : ∀ (n : ℕ) (x : Fin n → ℝ) (m M : ℝ), 0 < n → (∀ i, m ≤ x i) → (∀ i, x i ≤ M) → (∑ i, (x i - (∑ j, x j) / n) ^ 2) / n ≤ (M - m) ^ 2 / 4 := by
  intro n x m M hn hm hM
  set mu : ℝ := (∑ j, x j) / n with hmu_def
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmu : (n : ℝ) * mu = ∑ j, x j := by
    rw [hmu_def]; field_simp
  have hexp : ∑ i, (x i - mu) ^ 2 = (∑ i, x i ^ 2) - 2 * mu * (∑ i, x i) + (n : ℝ) * mu ^ 2 := by
    have hterm : ∀ i : Fin n, (x i - mu) ^ 2 = x i ^ 2 + (-(2 * mu)) * x i + mu ^ 2 :=
      fun i => by ring
    calc ∑ i, (x i - mu) ^ 2 = ∑ i, (x i ^ 2 + (-(2 * mu)) * x i + mu ^ 2) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i, x i ^ 2) - 2 * mu * (∑ i, x i) + (n : ℝ) * mu ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
  have hsum_le : (∑ i, x i ^ 2) ≤ (m + M) * (∑ i, x i) - (n : ℝ) * (m * M) := by
    have hpoint : ∀ i : Fin n, x i ^ 2 ≤ (m + M) * x i - m * M := by
      intro i
      nlinarith [mul_nonneg (sub_nonneg.mpr (hm i)) (sub_nonneg.mpr (hM i))]
    calc (∑ i, x i ^ 2) ≤ ∑ i, ((m + M) * x i - m * M) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ = (m + M) * (∑ i, x i) - (n : ℝ) * (m * M) := by
          simp [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
  have h2 : (m + M) * (∑ i, x i) = (m + M) * ((n : ℝ) * mu) := by rw [hmu]
  have h3 : mu * (∑ i, x i) = (n : ℝ) * mu ^ 2 := by rw [← hmu]; ring
  rw [div_le_iff₀ hn']
  nlinarith [hexp, hsum_le, h2, h3, sq_nonneg (mu - (m + M) / 2), hn',
    mul_nonneg hn'.le (sq_nonneg (mu - (m + M) / 2))]
