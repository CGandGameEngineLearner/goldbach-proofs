import Mathlib

theorem CheckerSuite.UnusedPremiseAccept (h₁ : (1 : ℕ) = 1) (h₂ : (2 : ℕ) = 2) :
    ((1 : ℕ) = 1) ∧ ((2 : ℕ) = 2) := ⟨h₁, h₂⟩
