import Mathlib

theorem Conjectures.MolsTen.ConjugateGradientOrthogonalityCertificate : ∀ (n : ℕ) (r p : Fin n → ℝ) (beta : ℝ), ∑ i, r i * p i = 0 → ∑ i, r i * (r i + beta * p i) = ∑ i, (r i) ^ 2 ∧ ∑ i, (r i + beta * p i) ^ 2 = ∑ i, (r i) ^ 2 + beta ^ 2 * ∑ i, (p i) ^ 2 := by
  intro n r p beta horth
  constructor
  · calc ∑ i, r i * (r i + beta * p i)
        = ∑ i, ((r i) ^ 2 + beta * (r i * p i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (r i) ^ 2 + beta * ∑ i, r i * p i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i, (r i) ^ 2 := by rw [horth, mul_zero, add_zero]
  · calc ∑ i, (r i + beta * p i) ^ 2
        = ∑ i, (((r i) ^ 2 + beta ^ 2 * (p i) ^ 2)
            + (2 * beta) * (r i * p i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, (r i) ^ 2 + beta ^ 2 * ∑ i, (p i) ^ 2)
            + (2 * beta) * ∑ i, r i * p i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ i, (r i) ^ 2 + beta ^ 2 * ∑ i, (p i) ^ 2 := by
          rw [horth, mul_zero, add_zero]
