import Mathlib

theorem Conjectures.MolsTen.LanczosOrthogonalityCertificate : ∀ (n : ℕ) (u v : Fin n → ℝ) (a b : ℝ), ∑ i, u i * v i = 0 → ∑ i, (a * u i + b * v i) ^ 2 = a ^ 2 * ∑ i, (u i) ^ 2 + b ^ 2 * ∑ i, (v i) ^ 2 ∧ ∑ i, u i * (a * u i + b * v i) = a * ∑ i, (u i) ^ 2 := by
  intro n u v a b horth
  constructor
  · calc ∑ i, (a * u i + b * v i) ^ 2
        = ∑ i, ((a ^ 2 * (u i) ^ 2 + b ^ 2 * (v i) ^ 2)
            + (2 * a * b) * (u i * v i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = a ^ 2 * ∑ i, (u i) ^ 2 + b ^ 2 * ∑ i, (v i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, horth]
          ring
  · calc ∑ i, u i * (a * u i + b * v i)
        = ∑ i, (a * (u i) ^ 2 + b * (u i * v i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = a * ∑ i, (u i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, horth]
          ring
