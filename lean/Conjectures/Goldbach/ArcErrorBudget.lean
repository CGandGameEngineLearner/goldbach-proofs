import Mathlib

theorem Conjectures.Goldbach.ArcErrorBudget :
    ∀ M A B e h : ℝ, |A-M|≤e → -h≤B → e+h<M → 0<A+B := by
  intro M A B e h hab hB hEM
  have h1 : M - e ≤ A := by
    have := (abs_le.mp hab).1
    linarith
  linarith
