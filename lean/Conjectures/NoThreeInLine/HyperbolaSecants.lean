import Mathlib

/-- Restores the registered lemma `L-no-three-in-line-hyperbola-secants`. -/

theorem Conjectures.NoThreeInLine.HyperbolaSecants :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (k x y z : ZMod p), k ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z → (y-x)*(k/z-k/x) ≠ (z-x)*(k/y-k/x) := by
  intro p hp k x y z hk hx hy hz hxy hxz hyz
  have hkey : (y - x) * (k / z - k / x) - (z - x) * (k / y - k / x)
      = k * (y - x) * (z - x) * (z - y) / (x * y * z) := by
    field_simp
    ring
  intro h
  have hzero : (y - x) * (k / z - k / x) - (z - x) * (k / y - k / x) = 0 := by rw [h, sub_self]
  rw [hkey] at hzero
  have hden : x * y * z ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hx hy) hz
  have hnum : k * (y - x) * (z - x) * (z - y) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr hxy.symm))
      (sub_ne_zero.mpr hxz.symm)) (sub_ne_zero.mpr hyz.symm)
  have : k * (y - x) * (z - x) * (z - y) = 0 := by
    rcases div_eq_zero_iff.mp hzero with h1 | h1
    · exact h1
    · exact absurd h1 hden
  exact hnum this
