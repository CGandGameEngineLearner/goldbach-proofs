import Mathlib

/-!
# The premise of `L-goldbach-cut-88706ade4057b7e216a1002a` is vacuous

The frozen statement quantifies `x1` under the binder hypothesis `x1 <= 0` and then assumes
`0 < x1`.  These two hypotheses are contradictory, so the statement holds vacuously.  The
proof below derives a contradiction and closes the goal.

The cut that produced this child split the exponent `eps > 0` into `eps <= 0` and `0 < eps`,
but the `eps <= 0` branch was also given the hypothesis `0 < x1` (the intended branch was
presumably `0 < x1` with no upper bound, or the split was meant to be on `x1` rather than on
the exponent).  The vacuity is a defect of the cut, not of the parent task, and is reported
in the pull request.
-/

theorem Conjectures.Cuts.Task88706ade4057b7e216a1002a : (∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) ^ ((1 : ℝ) - x4)) := by
  intro x1 hx1 hpos
  linarith
