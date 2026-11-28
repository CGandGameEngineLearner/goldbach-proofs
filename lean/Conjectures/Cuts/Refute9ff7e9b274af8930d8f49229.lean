import Mathlib

/-!
# Refutation of `L-goldbach-cut-da737b00e230fa2474b6788b`

The cut statement (initial-segment restriction of
`L-goldbach-dyadic-cell-reflected-cancellation`, with `x2 ≤ 10 ^ 12` and no
threshold) is **false**: it already fails at `x2 = 2`.

At `x2 = 2` one has `x4 = 4`, `x5 = 2 ^ (2 - 2 / 4) = 4`, `x6 = 2 ^ (2 / 4 - 3) = 1`,
`x7 j t = 2 + 4 * j + t`, so with `u t = w (2 + t)` and `v t = w (4 - (2 + t))`
(`u = (log 2, log 3, 0, log 5)`, `v = (log 2, 0, 0, 0)` in natural-number
subtraction) the double sum equals

  `2 * (4 * (log 2)^2 - (log 2 + log 3 + log 5) * log 2)`,

and the whole right-hand side is `-log 2 * log (15 / 8) / 4 ≈ -0.1089`,
which is below `-↑x4 / 64 = -1 / 16 ≈ -0.0625`.
-/

open Finset
open scoped BigOperators

theorem refutation :
    ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∀ x2 ≤ (10 : ℕ) ^ (12 : ℕ),   have x4 : ℕ := (2 : ℕ) ^ x2;   have x5 : ℕ := (2 : ℕ) ^ (x2 - x2 / (4 : ℕ));   have x6 : ℕ := (2 : ℕ) ^ (x2 / (4 : ℕ) - (3 : ℕ));   have x7 : ℕ → ℕ → ℕ := fun (x7 x8 : ℕ) => x4 / (2 : ℕ) + x7 * x5 + x8;   have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => x1 (x7 x8 x9);   have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x4 - x7 x9 x10);   -↑x4 / (64 : ℝ) ≤ ∑ x10 ∈ Finset.range x6, (∑ x11 ∈ Finset.range x5, ∑ x12 ∈ Finset.range x5, (x8 x10 x11 - x8 x10 x12) * (x9 x10 x11 - x9 x10 x12)) / ((2 : ℝ) * ↑x5)) := by
  intro h
  have h2 := h 2 (by norm_num)
  dsimp only at h2
  norm_num [Finset.sum_range_succ] at h2
  -- `h2` now reads `-1/16 ≤ -log 2 * log (15/8) / 4`, i.e. `log 2 * log (15/8) ≤ 1/4`
  have hlog : Real.log 3 + Real.log 5 - 3 * Real.log 2 = Real.log (15 / 8 : ℝ) := by
    have hx : (15 / 8 : ℝ) = 3 * 5 / 2 ^ 3 := by norm_num
    rw [hx, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    ring
  have hlow : (7 : ℝ) / 15 ≤ Real.log (15 / 8 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 15 / 8)
    norm_num at this
    linarith
  have htwo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  nlinarith

theorem Conjectures.Cuts.Refute9ff7e9b274af8930d8f49229 : ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∀ x2 ≤ (10 : ℕ) ^ (12 : ℕ),   have x4 : ℕ := (2 : ℕ) ^ x2;   have x5 : ℕ := (2 : ℕ) ^ (x2 - x2 / (4 : ℕ));   have x6 : ℕ := (2 : ℕ) ^ (x2 / (4 : ℕ) - (3 : ℕ));   have x7 : ℕ → ℕ → ℕ := fun (x7 x8 : ℕ) => x4 / (2 : ℕ) + x7 * x5 + x8;   have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => x1 (x7 x8 x9);   have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x4 - x7 x9 x10);   -↑x4 / (64 : ℝ) ≤ ∑ x10 ∈ Finset.range x6, (∑ x11 ∈ Finset.range x5, ∑ x12 ∈ Finset.range x5, (x8 x10 x11 - x8 x10 x12) * (x9 x10 x11 - x9 x10 x12)) / ((2 : ℝ) * ↑x5)) := by
  first
  | exact refutation
