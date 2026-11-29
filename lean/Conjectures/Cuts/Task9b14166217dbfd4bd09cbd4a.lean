import Mathlib

/-!
Cut premise 2/2 of `L-goldbach-cut-79fe79e77dfbd0c56793ec98`:
for nonnegative reals `x1`, `x2`, the positive part of `x1 - x2` is at most `x1`.

Both arguments of the maximum are bounded separately: `x1 - x2 ≤ x1` since `x2 ≥ 0`,
and `0 ≤ x1` by hypothesis.
-/

theorem Conjectures.Cuts.Task9b14166217dbfd4bd09cbd4a :
    ∀ (x1 x2 : ℝ), (0 : ℝ) ≤ x1 → (0 : ℝ) ≤ x2 → Max.max (x1 - x2) (0 : ℝ) ≤ x1 := by
  intro x1 x2 hx1 hx2
  exact max_le (sub_le_self x1 hx2) hx1
