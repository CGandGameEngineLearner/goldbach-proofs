import Mathlib

theorem Conjectures.MolsTen.BhatiaDavisVarianceBound : ∀ (n : ℕ) (w x : Fin n → ℝ) (m M : ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, m ≤ x i) → (∀ i, x i ≤ M) → (∑ i, w i * x i ^ 2) - (∑ i, w i * x i) ^ 2 ≤ (M - ∑ i, w i * x i) * ((∑ i, w i * x i) - m) := by
  intro n w x m M hw hwsum hm hM
  set μ := ∑ i, w i * x i with hμ
  have hnonneg : 0 ≤ ∑ i, w i * ((M - x i) * (x i - m)) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    apply mul_nonneg (by linarith [hM i]) (by linarith [hm i])
  have hexp : (∑ i, w i * ((M - x i) * (x i - m)))
      = (M + m) * μ - M * m - ∑ i, w i * x i ^ 2 := by
    have hterm : ∀ i : Fin n, w i * ((M - x i) * (x i - m))
        = M * (w i * x i) + m * (w i * x i) - M * m * w i - w i * x i ^ 2 := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hwsum]
    ring
  have hrhs : (M - μ) * (μ - m) = (M + m) * μ - M * m - μ ^ 2 := by ring
  rw [hrhs]
  linarith [hnonneg, hexp]
