import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748TangentDescent

namespace OEIS.A060748

variable {F : Type*} [Field F] [CharZero F]

/-- On the short Weierstrass model `y² = x³ + j²`, the product of the
tangent values at two points differs from the tangent value at their
chord sum by a nonzero cube, provided the three abscissas are nonzero.
The chord has slope `a` and intercept `b`. -/
theorem chord_tangent_values_mul_eq_cube {a b j x₁ x₂ : F}
    (hDistinct : x₁ ≠ x₂) (h₁nz : x₁ ≠ 0) (h₂nz : x₂ ≠ 0)
    (h₁ : (a * x₁ + b) ^ 2 = x₁ ^ 3 + j ^ 2)
    (h₂ : (a * x₂ + b) ^ 2 = x₂ ^ 3 + j ^ 2)
    (h₃nz : a ^ 2 - x₁ - x₂ ≠ 0) :
    let x₃ := a ^ 2 - x₁ - x₂
    ∃ t : F, t ≠ 0 ∧
      (a * x₁ + b + j) * (a * x₂ + b + j) = (-(a * x₃ + b) + j) * t ^ 3 := by
  intro x₃
  have hx₃ : x₃ ≠ 0 := h₃nz
  have hsum : x₁ + x₂ + x₃ = a ^ 2 := by dsimp [x₃]; ring
  have hpair : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -2 * a * b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hDistinct)
    dsimp only [x₃]
    linear_combination h₁ - h₂
  have hprod : x₁ * x₂ * x₃ = b ^ 2 - j ^ 2 := by
    dsimp only [x₃] at hpair ⊢
    linear_combination x₁ * hpair - h₁
  have h₃ : (a * x₃ + b) ^ 2 = x₃ ^ 3 + j ^ 2 := by
    linear_combination -(x₃ ^ 2) * hsum + x₃ * hpair - hprod
  have hVieta := product_tangent_values_eq_cube hsum hpair hprod
  have hOpposite : (a * x₃ + b + j) * (-(a * x₃ + b) + j) = (-x₃) ^ 3 := by
    linear_combination -h₃
  have hValue (x : F) (hnz : x ≠ 0) (h : (a * x + b) ^ 2 = x ^ 3 + j ^ 2) :
      a * x + b + j ≠ 0 := by
    intro hzero
    have he : a * x + b = -j := by linear_combination hzero
    have hpow : x ^ 3 = 0 := by
      rw [he] at h
      linear_combination -h
    exact pow_ne_zero 3 hnz hpow
  have hbase : b + j ≠ 0 := by
    intro hb
    rw [hb, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hVieta
    exact (mul_ne_zero (mul_ne_zero (hValue _ h₁nz h₁) (hValue _ h₂nz h₂))
      (hValue _ hx₃ h₃)) hVieta
  refine ⟨(b + j) / -x₃, div_ne_zero hbase (neg_ne_zero.mpr hx₃), ?_⟩
  have hm := congrArg (fun z : F => z * (-(a * x₃ + b) + j)) hVieta
  rw [mul_assoc ((a * x₁ + b + j) * (a * x₂ + b + j)), hOpposite] at hm
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 3 (neg_ne_zero.mpr hx₃))]
  exact hm.trans (mul_comm _ _)

end OEIS.A060748

#print axioms OEIS.A060748.chord_tangent_values_mul_eq_cube
