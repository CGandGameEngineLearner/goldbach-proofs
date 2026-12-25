import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs

namespace Peres
/-- The two simultaneous constraints from §§5 and 8 control both coordinates. -/
theorem twoConstraints {h g b p m C δ M : ℝ} (hb : b ≤ 1/2) (hp : |p| ≤ b)
    (hm : |m| ≤ M) (cone : abs (h - b * |g|) ≤ C) (trans : |m - g + p*h| ≤ δ) :
    |h| + |g| ≤ 2 * (C + M + δ) := by
  have b0 := (abs_nonneg p).trans hp
  have hh : |h| ≤ C + 1/2 * |g| := by
    calc
      _ = abs ((h - b * |g|) + b * |g|) := by rw [sub_add_cancel]
      _ ≤ abs (h - b * |g|) + abs (b * |g|) := abs_add_le _ _
      _ ≤ C + 1/2 * |g| := by
        rw [abs_mul, abs_of_nonneg b0, abs_abs]
        exact add_le_add cone (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hg : |g| ≤ M + 1/2 * |h| + δ := by
    calc
      _ = |(m + p*h) - (m - g + p*h)| := by congr 1; ring
      _ ≤ |m + p*h| + |m - g + p*h| := abs_sub _ _
      _ ≤ |m| + |p*h| + δ := add_le_add (abs_add_le _ _) trans
      _ ≤ M + 1/2 * |h| + δ := by
        rw [abs_mul]
        exact add_le_add (add_le_add hm (mul_le_mul_of_nonneg_right (hp.trans hb) (abs_nonneg _))) le_rfl
  linarith
end Peres



