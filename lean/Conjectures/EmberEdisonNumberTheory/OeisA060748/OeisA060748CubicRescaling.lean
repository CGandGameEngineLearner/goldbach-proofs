import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! Rescaling two coefficients of a diagonal ternary cubic by cubes. -/

namespace OEIS.A060748

variable {F : Type*} [Field F]

/-- The diagonal ternary cubic with first coefficient one has a nonzero point. -/
def lambdaCubicHasPoint (a b : F) : Prop :=
  ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    x ^ 3 + a * y ^ 3 + b * z ^ 3 = 0

theorem lambdaCubicHasPoint_cube_rescale (a b u v : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    lambdaCubicHasPoint (a * u ^ 3) (b * v ^ 3) ↔ lambdaCubicHasPoint a b := by
  constructor
  · rintro ⟨x, y, z, hnz, h⟩
    refine ⟨x, u * y, v * z, ?_, ?_⟩
    · rcases hnz with hx | hy | hz
      · exact Or.inl hx
      · exact Or.inr (Or.inl (mul_ne_zero hu hy))
      · exact Or.inr (Or.inr (mul_ne_zero hv hz))
    · calc
        x ^ 3 + a * (u * y) ^ 3 + b * (v * z) ^ 3 =
          x ^ 3 + (a * u ^ 3) * y ^ 3 + (b * v ^ 3) * z ^ 3 := by ring
        _ = 0 := h
  · rintro ⟨x, y, z, hnz, h⟩
    refine ⟨x, u⁻¹ * y, v⁻¹ * z, ?_, ?_⟩
    · rcases hnz with hx | hy | hz
      · exact Or.inl hx
      · exact Or.inr (Or.inl (mul_ne_zero (inv_ne_zero hu) hy))
      · exact Or.inr (Or.inr (mul_ne_zero (inv_ne_zero hv) hz))
    · calc
        x ^ 3 + (a * u ^ 3) * (u⁻¹ * y) ^ 3 + (b * v ^ 3) * (v⁻¹ * z) ^ 3 =
          x ^ 3 + a * ((u * u⁻¹) * y) ^ 3 + b * ((v * v⁻¹) * z) ^ 3 := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hu, mul_inv_cancel₀ hv, one_mul, one_mul, h]

end OEIS.A060748

#print axioms OEIS.A060748.lambdaCubicHasPoint_cube_rescale
