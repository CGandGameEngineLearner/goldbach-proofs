import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748RecordPoints
import Mathlib.Tactic.Linarith

namespace OEIS.A060748

private theorem rational_cube_ne_of_integer_bounds {a b : ℤ}
    (hl : b ^ 3 < a) (hu : a < (b + 1) ^ 3) (x : ℚ) : x ^ 3 ≠ (a : ℚ) := by
  intro hx
  have hnum : x.num ^ 3 = a := by simpa using congrArg Rat.num hx
  have hodd : Odd (3 : ℕ) := by decide
  have hxlo : b < x.num := hodd.pow_lt_pow.mp (hl.trans_eq hnum.symm)
  have hxhi : x.num < b + 1 := hodd.pow_lt_pow.mp (hnum.trans_lt hu)
  omega

/-- A rational point of order dividing two on the short model is the identity
whenever `432 m²` is not a cube in `ℚ`. -/
theorem cubeSumWeierstrass_doubling_kernel {m : ℚ}
    (hcube : ∀ x : ℚ, x ^ 3 ≠ 432 * m ^ 2) (P : (cubeSumWeierstrass m).toAffine.Point)
    (hP : (2 : ℤ) • P = 0) : P = 0 := by
  rw [two_zsmul] at hP
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    have hroot := WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h hP
    rw [Polynomial.IsRoot.def, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial] at hroot
    norm_num [cubeSumWeierstrass, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] at hroot
    exact hcube x (by linarith only [hroot])

theorem record6_doubling_kernel (P : (cubeSumWeierstrass 9902523).toAffine.Point)
    (hP : (2 : ℤ) • P = 0) : P = 0 := by
  apply cubeSumWeierstrass_doubling_kernel _ P hP
  intro x
  rw [show 432 * (9902523 : ℚ) ^ 2 = ((42361903482708528 : ℤ) : ℚ) by norm_num]
  exact rational_cube_ne_of_integer_bounds (b := 348598) (by norm_num) (by norm_num) x

theorem record7_doubling_kernel (P : (cubeSumWeierstrass 1144421889).toAffine.Point)
    (hP : (2 : ℤ) • P = 0) : P = 0 := by
  apply cubeSumWeierstrass_doubling_kernel _ P hP
  intro x
  rw [show 432 * (1144421889 : ℚ) ^ 2 = ((565791030729645834672 : ℤ) : ℚ) by norm_num]
  exact rational_cube_ne_of_integer_bounds (b := 8270885) (by norm_num) (by norm_num) x

theorem record8_doubling_kernel (P : (cubeSumWeierstrass 1683200989470).toAffine.Point)
    (hP : (2 : ℤ) • P = 0) : P = 0 := by
  apply cubeSumWeierstrass_doubling_kernel _ P hP
  intro x
  rw [show 432 * (1683200989470 : ℚ) ^ 2 = ((1223927526651604005980548800 : ℤ) : ℚ) by norm_num]
  exact rational_cube_ne_of_integer_bounds (b := 1069675135) (by norm_num) (by norm_num) x

end OEIS.A060748

#print axioms OEIS.A060748.record6_doubling_kernel
#print axioms OEIS.A060748.record7_doubling_kernel
#print axioms OEIS.A060748.record8_doubling_kernel
