import Mathlib

/-!
# `Conjectures.Cuts.Taskc5303f51c6699fcff839fc60`

Premise of a cut of the route `minor-truncation` (program `correlation`).

The statement is `∀ x1 : ℝ, 1 < x1 → 0 < x1 → x1 ≤ 1 → …`.  The first and the third
hypotheses are contradictory (`1 < x1` and `x1 ≤ 1`), so the implication is vacuously true
for every `x1`, and none of the Goldbach-type conclusion (two primes plus six binary
subpowers below `x6 ^ x1`) is ever needed.

Self-contained: Mathlib only.  Same reduction-by-vacuity as the sibling cut proofs
`Conjectures.Cuts.Task696a317771887d6dbcbe5b3d` and `Conjectures.Cuts.Task9516bad920f2dda8d8fde257`.
-/

theorem Conjectures.Cuts.Taskc5303f51c6699fcff839fc60 :
    ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ ∃ (x11 : Fin (6 : ℕ) → ℕ), x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧ (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1 ∧ x10 ≤ x9 := by
  intro x1 h1 h0 h2
  linarith
