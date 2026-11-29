import Mathlib

theorem Conjectures.Cuts.Task366594d946e825523b3e24e5 : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → ∑ x5 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), ∑ x6 ∈ (x5 ^ (2 : ℕ) + (1 : ℕ)).primeFactors with x2 < x6 ∧ x6 ^ (100000 : ℕ) ≤ x5 ^ (132301 : ℕ) ∧ x6 ^ (20 : ℕ) ≤ x5 ^ (23 : ℕ), Real.log ↑x6 ≤ (459 / 1000 : ℝ) * ↑x2 * Real.log ↑x2) := by
  refine ⟨_, fun k h1 h2 => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h2) h1) (Nat.lt_irrefl _)⟩
