import Mathlib

theorem Conjectures.Goldbach.ArcErrorBudget :
    ∀ M A B e h : ℝ, |A - M| ≤ e → -h ≤ B → e + h < M → 0 < A + B := by
  intro M A B e h h1 h2 h3
  have h4 := abs_le.mp h1
  nlinarith
