import Mathlib

theorem Conjectures.MolsTen.PeierlsContourGeometricSumBound : ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r < 1 → ∑ i ∈ Finset.range n, r ^ i = (1 - r ^ n) / (1 - r) ∧ ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  intro n r hr0 hr1
  have heq : ∑ i ∈ Finset.range n, r ^ i = (1 - r ^ n) / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
    have h2 : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - r),
    div_mul_cancel₀ 1 (sub_ne_zero.mpr (ne_of_gt hr1))]
  have h := pow_nonneg hr0 n
  linarith
