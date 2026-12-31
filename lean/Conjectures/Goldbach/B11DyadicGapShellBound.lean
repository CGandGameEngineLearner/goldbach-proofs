import Mathlib

theorem Conjectures.Goldbach.B11DyadicGapShellBound : (∀ j u v g : ℕ, 2 ^ j ≤ g → g < 2 ^ (j + 1) → (g = u - v ∨ g = v - u) → 1 ≤ 2 ^ j ∧ 2 ^ j ≤ g ∧ g < 2 * 2 ^ j ∧ u ≤ v + g ∧ v ≤ u + g ∧ u < v + 2 ^ (j + 1) ∧ v < u + 2 ^ (j + 1) ∧ g ≤ u + v) := by
  intros; omega
