import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-- Clearing a positive denominator: for reals `S`, `R`, `e`, `C` with `0 < R`,
`S / R ^ e ≤ Real.exp C` implies `S ≤ R ^ e * Real.exp C`. -/
theorem Conjectures.Cuts.Task82ccb431b896b68048d72afb :
    ∀ (x1 x2 x3 x4 : ℝ), (0 : ℝ) < x2 → x1 / x2 ^ x3 ≤ Real.exp x4 →
      x1 ≤ x2 ^ x3 * Real.exp x4 := by
  intro x1 x2 x3 x4 hx2 h
  have hp : 0 < x2 ^ x3 := Real.rpow_pos_of_pos hx2 x3
  have h' : x1 ≤ Real.exp x4 * x2 ^ x3 := (div_le_iff₀ hp).mp h
  rw [mul_comm] at h'
  exact h'
