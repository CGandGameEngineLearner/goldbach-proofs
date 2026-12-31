import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Goldbach.AlgfGringQuadraticIdealTwoSplitCrossOrdering : (∀ n p₁ q₁ p₂ q₂ : ℕ,
  Even n → 14 ≤ n → p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime → 3 ≤ p₁ → p₁ ≤ q₁ → 3 ≤ p₂ → p₂ ≤ q₂ → p₁ < p₂ → p₁ + q₁ = n → p₂ + q₂ = n →
  q₂ < q₁ ∧ p₁ + q₂ < n ∧ n < p₂ + q₁ ∧ p₁ ≠ p₂ ∧ q₁ ≠ q₂) := by
  classical
  intros
  first
  | omega
  | (solve | nlinarith)
  | (solve | grind)
  | (solve | grind [abs_le, abs_of_neg, abs_of_pos])
  | (solve | aesop (config := { maxRuleApplications := 120 }))
