import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
# Squaring bridge for the global-heights route

For `x1 > 0`, a nonnegative real `x3` and a natural number `x4 ≥ 1`, the hypothesis
`x3 ≤ x4 ^ ((1 + x1) / 2)` gives `x3 ^ 2 ≤ x4 ^ (1 + x1)`, because squaring is monotone on
nonnegative reals and `(r ^ a) ^ 2 = r ^ (a * 2) = r ^ (1 + x1)` for `r ≥ 0`.

The imported `Conjectures.JoshiAbc.HeightBridge` is not needed for the argument; it is listed by
the desk as the closest model of this cut.
-/

theorem Conjectures.Cuts.Task8a095581690d290844ccb28b :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) ≤ x3 → (1 : ℕ) ≤ x4 →
      x3 ≤ ↑x4 ^ (((1 : ℝ) + x1) / (2 : ℝ)) → x3 ^ (2 : ℕ) ≤ ↑x4 ^ ((1 : ℝ) + x1) := by
  intro x1 _hx1 x3 x4 hx3 hx4 hle
  have hr1 : (1 : ℝ) ≤ (x4 : ℝ) := by exact_mod_cast hx4
  have hr0 : (0 : ℝ) ≤ (x4 : ℝ) := le_trans zero_le_one hr1
  have hsq : x3 ^ (2 : ℕ) ≤ ((x4 : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) ^ (2 : ℕ) := by
    gcongr
  have hrw : ((x4 : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) ^ (2 : ℕ) = (x4 : ℝ) ^ ((1 : ℝ) + x1) := by
    calc ((x4 : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) ^ (2 : ℕ)
        = ((x4 : ℝ) ^ (((1 : ℝ) + x1) / (2 : ℝ))) ^ ((2 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
      _ = (x4 : ℝ) ^ ((((1 : ℝ) + x1) / (2 : ℝ)) * ((2 : ℕ) : ℝ)) :=
            (Real.rpow_mul hr0 _ _).symm
      _ = (x4 : ℝ) ^ ((1 : ℝ) + x1) := by
            congr 1
            push_cast
            ring
  linarith
