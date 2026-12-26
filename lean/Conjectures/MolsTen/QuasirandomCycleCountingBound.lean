import Mathlib

theorem Conjectures.MolsTen.QuasirandomCycleCountingBound : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ A i j) → (∀ i j, A i j = A j i) → (∑ i, ∑ j, A i j) ^ 4 ≤ (n : ℝ) ^ 4 * ∑ i, ∑ j, ∑ k, ∑ l, A i j * A j k * A k l * A l i := by
  intro n A hA hsym
  set B : Fin n → Fin n → ℝ := fun i k => ∑ j, A i j * A k j with hB
  have hB_nonneg : ∀ i k, 0 ≤ B i k := by
    intro i k
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hA i j) (hA k j)
  have hT_nonneg : 0 ≤ ∑ i, ∑ j, A i j := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact hA i j
  have hCS1 : (∑ i, ∑ j, A i j) ^ 2 ≤ (n : ℝ) * ∑ i, ∑ k, B i k := by
    have hBsum : ∑ i, ∑ k, B i k = ∑ j, (∑ i, A i j) ^ 2 := by
      calc ∑ i, ∑ k, B i k
          = ∑ i, ∑ k, ∑ j, A i j * A k j := rfl
        _ = ∑ i, ∑ j, ∑ k, A i j * A k j := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ k, A i j * A k j := Finset.sum_comm
        _ = ∑ j, (∑ i, A i j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [sq, Finset.sum_mul_sum]
    have hcol : ∑ j, ∑ i, A i j = ∑ i, ∑ j, A i j := Finset.sum_comm
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun j => ∑ i, A i j)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    rw [hcol] at h
    rw [hBsum]
    linarith [h]
  have hCS2 : (∑ i, ∑ k, B i k) ^ 2
      ≤ (n : ℝ) ^ 2 * ∑ i, ∑ k, (B i k) ^ 2 := by
    have hrow : ∀ i, (∑ k, B i k) ^ 2 ≤ (n : ℝ) * ∑ k, (B i k) ^ 2 := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun k => B i k)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      linarith [h]
    have houter := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => ∑ k, B i k)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at houter
    have hsum_row : ∑ i, (∑ k, B i k) ^ 2
        ≤ (n : ℝ) * ∑ i, ∑ k, (B i k) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hrow i
    have hn_nonneg : (0 : ℝ) ≤ n := by positivity
    have hB2_nonneg : 0 ≤ ∑ i, ∑ k, (B i k) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith [houter, hsum_row, hn_nonneg, hB2_nonneg]
  have hC4 : ∑ i, ∑ k, (B i k) ^ 2
      = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A j k * A k l * A l i := by
    calc ∑ i, ∑ k, (B i k) ^ 2
        = ∑ i, ∑ k, ∑ j, ∑ l, (A i j * A k j) * (A i l * A k l) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro k _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k j) * (A i l * A k l) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A j k * A k l * A l i := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          rw [hsym k j, hsym i l]
          ring
  have hBsum_nonneg : 0 ≤ ∑ i, ∑ k, B i k := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    exact hB_nonneg i k
  have hn_nonneg : (0 : ℝ) ≤ n := by positivity
  have hstep : ((∑ i, ∑ j, A i j) ^ 2) ^ 2
      ≤ ((n : ℝ) * ∑ i, ∑ k, B i k) ^ 2 := by
    apply pow_le_pow_left₀ (sq_nonneg _) hCS1
  have hstep2 : ((n : ℝ) * ∑ i, ∑ k, B i k) ^ 2
      ≤ (n : ℝ) ^ 4 * ∑ i, ∑ j, ∑ k, ∑ l, A i j * A j k * A k l * A l i := by
    rw [mul_pow, ← hC4]
    have h := mul_le_mul_of_nonneg_left hCS2 (sq_nonneg (n : ℝ))
    nlinarith [h]
  have heq : (∑ i, ∑ j, A i j) ^ 4 = ((∑ i, ∑ j, A i j) ^ 2) ^ 2 := by ring
  rw [heq]
  exact le_trans hstep hstep2
