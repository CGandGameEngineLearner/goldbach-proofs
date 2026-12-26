import Mathlib

theorem Conjectures.MolsTen.MedianAbsoluteDeviationOptimality : ∀ (n : ℕ) (p d : Fin n → ℝ) (q : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∑ i ∈ Finset.univ.filter (fun i => d i < q), p i ≤ 1 / 2 → ∑ i ∈ Finset.univ.filter (fun i => q < d i), p i ≤ 1 / 2 → ∀ q', ∑ i, p i * |d i - q| ≤ ∑ i, p i * |d i - q'| := by
  intro n p d q hp hsum hleft hright q'
  rcases le_total q q' with hqq | hqq
  · have hpoint : ∀ i, p i * |d i - q| + (q' - q) * p i
        - 2 * (if q < d i then p i * (q' - q) else 0)
        ≤ p i * |d i - q'| := by
      intro i
      by_cases hd : q < d i
      · rw [if_pos hd]
        have habs : |d i - q| - (q' - q) ≤ |d i - q'| := by
          rcases le_total q' (d i) with h1 | h1
          · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q')]
            linarith
          · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q),
              abs_of_nonpos (by linarith : d i - q' ≤ 0)]
            linarith
        have hmul := mul_le_mul_of_nonneg_left habs (hp i)
        nlinarith [hmul]
      · rw [if_neg hd]
        push_neg at hd
        have heq : |d i - q'| = |d i - q| + (q' - q) := by
          rw [abs_of_nonpos (by linarith : d i - q' ≤ 0),
            abs_of_nonpos (by linarith : d i - q ≤ 0)]
          ring
        rw [heq]
        nlinarith [hp i, hqq]
    have hsum_point : ∑ i, (p i * |d i - q| + (q' - q) * p i
        - 2 * (if q < d i then p i * (q' - q) else 0))
        ≤ ∑ i, p i * |d i - q'| :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    have hite : ∑ i, (if q < d i then p i * (q' - q) else 0)
        = (∑ i ∈ Finset.univ.filter (fun i => q < d i), p i) * (q' - q) := by
      rw [← Finset.sum_filter, Finset.sum_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_point
    simp only [← Finset.mul_sum] at hsum_point
    rw [hsum, hite] at hsum_point
    nlinarith [hsum_point, hright, hqq]
  · have hpoint : ∀ i, p i * |d i - q| + (q - q') * p i
        - 2 * (if d i < q then p i * (q - q') else 0)
        ≤ p i * |d i - q'| := by
      intro i
      by_cases hd : d i < q
      · rw [if_pos hd]
        have habs : |d i - q| - (q - q') ≤ |d i - q'| := by
          rcases le_total (d i) q' with h1 | h1
          · rw [abs_of_nonpos (by linarith : d i - q ≤ 0),
              abs_of_nonpos (by linarith : d i - q' ≤ 0)]
            linarith
          · rw [abs_of_nonpos (by linarith : d i - q ≤ 0),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q')]
            linarith
        have hmul := mul_le_mul_of_nonneg_left habs (hp i)
        nlinarith [hmul]
      · rw [if_neg hd]
        push_neg at hd
        have heq : |d i - q'| = |d i - q| + (q - q') := by
          rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q'),
            abs_of_nonneg (by linarith : (0:ℝ) ≤ d i - q)]
          ring
        rw [heq]
        nlinarith [hp i, hqq]
    have hsum_point : ∑ i, (p i * |d i - q| + (q - q') * p i
        - 2 * (if d i < q then p i * (q - q') else 0))
        ≤ ∑ i, p i * |d i - q'| :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    have hite : ∑ i, (if d i < q then p i * (q - q') else 0)
        = (∑ i ∈ Finset.univ.filter (fun i => d i < q), p i) * (q - q') := by
      rw [← Finset.sum_filter, Finset.sum_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_point
    simp only [← Finset.mul_sum] at hsum_point
    rw [hsum, hite] at hsum_point
    nlinarith [hsum_point, hleft, hqq]
