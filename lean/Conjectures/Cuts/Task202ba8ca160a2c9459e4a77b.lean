import Mathlib

namespace Conjectures.Cuts

theorem Task202ba8ca160a2c9459e4a77b :
    ∀ (x1 : ℝ) (x2 : ℕ) (x3 : ℕ → ℝ), ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, (x1 * x3 x4) ^ (2 : ℕ) ≤ x1 * (x1 * ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, x3 x4 ^ (2 : ℕ)) := by
  intro x1 x2 x3
  have h : ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, (x1 * x3 x4) ^ (2 : ℕ) =
      x1 * (x1 * ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, x3 x4 ^ (2 : ℕ)) :=
    calc ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, (x1 * x3 x4) ^ (2 : ℕ)
        = ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, x1 * (x1 * x3 x4 ^ (2 : ℕ)) :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = x1 * (x1 * ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, x3 x4 ^ (2 : ℕ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
  exact le_of_eq h

end Conjectures.Cuts
