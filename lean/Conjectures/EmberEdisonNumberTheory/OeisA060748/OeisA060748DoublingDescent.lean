import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748TangentDescent

namespace OEIS.A060748

variable {F : Type*} [Field F] [CharZero F]

/-- On `y² = x³ + j²`, the square of the tangent value `y + j` differs
from the tangent value at the doubled point by a nonzero cube. The tangent
has slope `a` and intercept `b`, and the third abscissa is `x₃`. -/
theorem doubling_tangent_value_sq_eq_cube {a j x y : F}
    (hx : x ≠ 0) (_hy : y ≠ 0) (hCurve : y ^ 2 = x ^ 3 + j ^ 2)
    (hTan : 2 * a * y = 3 * x ^ 2) (h₃nz : a ^ 2 - 2 * x ≠ 0) :
    let b := y - a * x
    let x₃ := a ^ 2 - 2 * x
    ∃ t : F, t ≠ 0 ∧ (y + j) ^ 2 = (-(a * x₃ + b) + j) * t ^ 3 := by
  intro b x₃
  have hx₃ : x₃ ≠ 0 := h₃nz
  have hLine : a * x + b = y := by
    dsimp only [b]
    ring
  have hPoint : (a * x + b) ^ 2 = x ^ 3 + j ^ 2 := by
    rw [hLine]
    exact hCurve
  have hsum : x + x + x₃ = a ^ 2 := by
    dsimp only [x₃]
    ring
  have hpair : x * x + x * x₃ + x * x₃ = -2 * a * b := by
    dsimp only [b, x₃]
    linear_combination hTan
  have hprod : x * x * x₃ = b ^ 2 - j ^ 2 := by
    linear_combination x * hpair - hPoint - x ^ 2 * hsum
  have h₃ : (a * x₃ + b) ^ 2 = x₃ ^ 3 + j ^ 2 := by
    linear_combination -(x₃ ^ 2) * hsum + x₃ * hpair - hprod
  have hVieta : (y + j) ^ 2 * (a * x₃ + b + j) = (b + j) ^ 3 := by
    simpa only [hLine, pow_two] using product_tangent_values_eq_cube hsum hpair hprod
  have hOpposite : (a * x₃ + b + j) * (-(a * x₃ + b) + j) = (-x₃) ^ 3 := by
    linear_combination -h₃
  have hValue (u v : F) (hu : u ≠ 0) (h : v ^ 2 = u ^ 3 + j ^ 2) :
      v + j ≠ 0 := by
    intro hzero
    have hpow : u ^ 3 = 0 := by linear_combination (v - j) * hzero - h
    exact pow_ne_zero 3 hu hpow
  have hbase : b + j ≠ 0 := by
    intro hb
    rw [hb, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hVieta
    exact (mul_ne_zero (pow_ne_zero 2 (hValue _ _ hx hCurve))
      (hValue _ _ hx₃ h₃)) hVieta
  refine ⟨(b + j) / -x₃, div_ne_zero hbase (neg_ne_zero.mpr hx₃), ?_⟩
  have hm := congrArg (fun z : F => z * (-(a * x₃ + b) + j)) hVieta
  rw [mul_assoc ((y + j) ^ 2), hOpposite] at hm
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 3 (neg_ne_zero.mpr hx₃))]
  exact hm.trans (mul_comm _ _)

/-- At a point with ordinate zero, the tangent value squared is the cube
of the negated abscissa. -/
theorem vertical_tangent_value_sq_eq_cube {j x y : F}
    (_hx : x ≠ 0) (hy : y = 0) (hCurve : y ^ 2 = x ^ 3 + j ^ 2) :
    (y + j) ^ 2 = (-x) ^ 3 := by
  linear_combination -hCurve + 2 * (y + j) * hy

end OEIS.A060748

#print axioms OEIS.A060748.doubling_tangent_value_sq_eq_cube
#print axioms OEIS.A060748.vertical_tangent_value_sq_eq_cube
