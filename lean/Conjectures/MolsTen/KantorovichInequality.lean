import Mathlib

theorem Conjectures.MolsTen.KantorovichInequality : ∀ (ι : Type) (s : Finset ι) (a : ι → ℝ) (m M : ℝ), 0 < m → m ≤ M → (∀ i ∈ s, m ≤ a i ∧ a i ≤ M) → (∑ i ∈ s, a i) * (∑ i ∈ s, 1 / a i) ≤ (M + m) ^ 2 * (s.card : ℝ) ^ 2 / (4 * M * m) := by
  intro ι s a m M hm hmM ha
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hpoint : ∀ i ∈ s, a i + m * M * (1 / a i) ≤ M + m := by
    intro i hi
    obtain ⟨hai1, hai2⟩ := ha i hi
    have hai_pos : 0 < a i := lt_of_lt_of_le hm hai1
    have hprod : (a i - m) * (a i - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hdiv : m * M * (1 / a i) ≤ M + m - a i := by
      rw [mul_one_div, div_le_iff₀ hai_pos]
      nlinarith [hprod]
    linarith
  have hsum : (∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i) ≤ (M + m) * (s.card : ℝ) := by
    calc (∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i)
        = ∑ i ∈ s, (a i + m * M * (1 / a i)) := by
          rw [Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ _i ∈ s, (M + m) := Finset.sum_le_sum hpoint
      _ = (M + m) * (s.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA : 0 ≤ ∑ i ∈ s, a i := by
    apply Finset.sum_nonneg
    intro i hi
    linarith [(ha i hi).1, hm.le]
  have hB : 0 ≤ ∑ i ∈ s, 1 / a i := by
    apply Finset.sum_nonneg
    intro i hi
    have : 0 < a i := lt_of_lt_of_le hm (ha i hi).1
    positivity
  have hsq : 4 * (m * M) * ((∑ i ∈ s, a i) * (∑ i ∈ s, 1 / a i))
      ≤ ((∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i)) ^ 2 := by
    have h := sq_nonneg ((∑ i ∈ s, a i) - m * M * (∑ i ∈ s, 1 / a i))
    nlinarith [h]
  have hbound : ((∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i)) ^ 2
      ≤ ((M + m) * (s.card : ℝ)) ^ 2 := by
    apply sq_le_sq' _ hsum
    have h1 : 0 ≤ (∑ i ∈ s, a i) + m * M * (∑ i ∈ s, 1 / a i) := by
      have : 0 ≤ m * M * (∑ i ∈ s, 1 / a i) := by positivity
      linarith
    have h2 : 0 ≤ (M + m) * (s.card : ℝ) := by positivity
    linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M * m)]
  nlinarith [hsq, hbound]
