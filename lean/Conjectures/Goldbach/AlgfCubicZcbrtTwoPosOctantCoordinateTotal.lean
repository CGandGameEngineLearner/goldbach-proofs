import Mathlib

theorem Conjectures.Goldbach.AlgfCubicZcbrtTwoPosOctantCoordinateTotal : (∀ a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
  4 ≤ a → 4 ≤ b → 4 ≤ c → 1 ≤ a₁ → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ a₂ → 1 ≤ b₂ → 1 ≤ c₂ → a₁ + a₂ = a → b₁ + b₂ = b → c₁ + c₂ = c →
  (a₁ + b₁ + c₁) + (a₂ + b₂ + c₂) = a + b + c ∧ a₁ + b₁ + c₁ < a + b + c ∧ a₂ + b₂ + c₂ < a + b + c ∧ ¬ a₁ = a ∧ ¬ b₂ = b ∧ ¬ c₁ = c) := by
  classical
  intros
  repeat' apply And.intro
  all_goals first
    | solve | assumption
    | solve | rfl
    | solve | positivity
    | solve | omega
    | solve | ring
