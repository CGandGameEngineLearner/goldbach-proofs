import Mathlib

theorem Conjectures.MolsTen.LeCamTwoPointBound : (∀ (n : ℕ) (p q φ : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → ∑ i, p i = 1 → ∑ i, q i = 1 → (∀ i, 0 ≤ φ i ∧ φ i ≤ 1) → 1 - (∑ i, |p i - q i|) / 2 ≤ ∑ i, (p i * φ i + q i * (1 - φ i))) := by
  intro n p q φ _ _ hp hq h
  have aux (i : Fin n) : p i + q i ≤ |p i - q i| + 2 * (p i * φ i + q i * (1 - φ i)) := by
    rcases le_total (p i) (q i) with hi | hi
    · rw [abs_of_nonpos (sub_nonpos.mpr hi)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (h i).2)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hi)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (h i).1]
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)
  rw [Finset.sum_add_distrib, hp, hq, Finset.sum_add_distrib, ← Finset.mul_sum] at ha
  linarith
