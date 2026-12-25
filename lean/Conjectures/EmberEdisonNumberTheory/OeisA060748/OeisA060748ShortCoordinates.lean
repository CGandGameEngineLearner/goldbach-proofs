import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OEIS.A060748

/-- The cube-sum chart and its inverse on the affine short Weierstrass model. -/
theorem cube_sum_short_coordinates {F : Type*} [Field F] [CharZero F]
    {x y m : F} (hm : m ≠ 0) (h : x ^ 3 + y ^ 3 = m) :
    let X := 12 * m / (x + y)
    let Y := 36 * m * (x - y) / (x + y)
    X ≠ 0 ∧ Y ^ 2 = X ^ 3 - 432 * m ^ 2 ∧
      (36 * m + Y) / (6 * X) = x ∧ (36 * m - Y) / (6 * X) = y := by
  intro X Y
  have hs : x + y ≠ 0 := by
    intro hz
    apply hm
    linear_combination (x ^ 2 - x * y + y ^ 2) * hz - h
  have hX : X ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hm) hs
  refine ⟨hX, ?_, ?_, ?_⟩
  · have hscaled : (36 * m * (x - y)) ^ 2 * (x + y) =
        (12 * m) ^ 3 - (432 * m ^ 2) * (x + y) ^ 3 := by
      linear_combination 1728 * m ^ 2 * h
    apply mul_right_cancel₀ (pow_ne_zero 3 hs)
    dsimp only [X, Y]
    rw [div_pow, div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 3 hs)]
    calc
      _ = (36 * m * (x - y)) ^ 2 * (x + y) := by
        rw [show (x + y) ^ 3 = (x + y) ^ 2 * (x + y) by ring,
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
      _ = _ := hscaled
  · apply (div_eq_iff (mul_ne_zero (by norm_num) hX)).2
    dsimp only [X, Y]
    field_simp [hs] <;> ring
  · apply (div_eq_iff (mul_ne_zero (by norm_num) hX)).2
    dsimp only [X, Y]
    field_simp [hs] <;> ring

/-- A finite point with nonzero abscissa gives a cube-sum solution, and
substituting that solution back into the short model recovers the point. -/
theorem short_coordinates_cube_sum {F : Type*} [Field F] [CharZero F]
    {X Y m : F} (hm : m ≠ 0) (hX : X ≠ 0) (h : Y ^ 2 = X ^ 3 - 432 * m ^ 2) :
    let x := (36 * m + Y) / (6 * X)
    let y := (36 * m - Y) / (6 * X)
    x ^ 3 + y ^ 3 = m ∧ 12 * m / (x + y) = X ∧
      36 * m * (x - y) / (x + y) = Y := by
  intro x y
  have hden : 6 * X ≠ 0 := mul_ne_zero (by norm_num) hX
  have hsum : x + y = 12 * m / X := by
    dsimp only [x, y]
    field_simp [hX] <;> ring
  have hdiff : x - y = Y / (3 * X) := by
    dsimp only [x, y]
    field_simp [hX] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [x, y]
    rw [div_pow, div_pow, ← add_div]
    apply (div_eq_iff (pow_ne_zero 3 hden)).2
    linear_combination 216 * m * h
  · rw [hsum]
    field_simp [hX, hm] <;> ring
  · rw [hsum, hdiff]
    field_simp [hX, hm] <;> ring

/-- Only the point at infinity is omitted by the affine cube-sum chart over
the rationals. In particular, an affine point cannot have abscissa zero. -/
theorem short_affine_x_ne_zero {X Y m : ℚ} (hm : m ≠ 0)
    (h : Y ^ 2 = X ^ 3 - 432 * m ^ 2) : X ≠ 0 := by
  intro hz
  rw [hz, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_sub] at h
  have hm_sq : 0 < m ^ 2 := by simpa only [pow_two] using mul_self_pos.mpr hm
  nlinarith only [h, hm_sq, sq_nonneg Y]

end OEIS.A060748

#print axioms OEIS.A060748.cube_sum_short_coordinates
#print axioms OEIS.A060748.short_coordinates_cube_sum
#print axioms OEIS.A060748.short_affine_x_ne_zero
