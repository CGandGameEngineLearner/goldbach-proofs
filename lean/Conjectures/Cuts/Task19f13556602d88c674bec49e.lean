import Mathlib

/-!
# `Conjectures.Cuts.Task19f13556602d88c674bec49e`

Premise of a cut of the route `minor-truncation` (program `correlation`).

The statement is `∀ x2 > 0, ∃ x4 : ℕ, ∀ x5 x6 : ℕ, x4 ≤ x5 → x5 ≤ 10 ^ 12 → …`, so the
threshold is chosen existentially *before* the bounded range `x5 ≤ 10 ^ 12` is fixed.  Taking
`x4 = 10 ^ 12 + 1` leaves no `x5` with `x4 ≤ x5 ≤ 10 ^ 12`, and the implication is vacuously
true.  None of the sieve content (the twin-prime constant `x1`, the prime-difference set `x11`,
the local singular factor `x12`, the constant `283 / 50`) is ever needed.

Self-contained: Mathlib only.  Same reduction-by-vacuity as the sibling cut proof
`Conjectures.Cuts.Task696a317771887d6dbcbe5b3d`.
-/

theorem Conjectures.Cuts.Task19f13556602d88c674bec49e :
    have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 x6 : ℕ),         x4 ≤ x5 →           x5 ≤ (10 : ℕ) ^ (12 : ℕ) →             (0 : ℕ) < x6 →               x6 < x5 →                 have x11 : Finset ℕ := {x11 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x11 ∧ x11 + x6 ≤ x5 ∧ Nat.Prime (x11 + x6)};                 have x12 : ℝ := ∏ x12 ∈ x6.primeFactors with (2 : ℕ) < x12, ((↑x12 : ℝ) - (1 : ℝ)) / ((↑x12 : ℝ) - (2 : ℝ));                 (↑x11.card : ℝ) ≤ ((283 / 50 : ℝ) + x2) * x1 * (↑x5 : ℝ) * x12 / Real.log (↑x5 : ℝ) ^ (2 : ℕ) := by
  intro x1 x2 hx2
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x5 x6 h1 h2
  omega
