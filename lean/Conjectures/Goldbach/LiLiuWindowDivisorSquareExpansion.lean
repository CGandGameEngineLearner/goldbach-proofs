import Mathlib

theorem Conjectures.Goldbach.LiLiuWindowDivisorSquareExpansion : (∀ (N j : ℕ) (w : ℕ →₀ ℚ),
  (∑ p ∈ (Finset.range N).filter (fun p => Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N),
      (∑ d ∈ (N - p).divisors, w d) ^ 2) =
    ∑ p ∈ (Finset.range N).filter (fun p => Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N),
      ∑ d ∈ (N - p).divisors, ∑ e ∈ (N - p).divisors, w d * w e) := by
  intro N j w
  apply Finset.sum_congr rfl
  intro p _
  rw [sq, Finset.sum_mul_sum]
