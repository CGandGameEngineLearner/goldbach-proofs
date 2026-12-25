import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748AffineDescent

/-! Reconstruct the Fermat cubic point represented by a diagonal descent point
whose three coordinates are nonzero. -/

namespace OEIS.A060748

/-- The reconstructed point has the original descent coefficient up to a cube. -/
theorem diagonal_point_gives_affine_cubic {F : Type*} [Field F]
    {ω m a u v w : F} (hω : IsPrimitiveRoot ω 3) (ha : a ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : u ^ 3 + a * v ^ 3 + (m / a) * w ^ 3 = 0) :
    ∃ x y : F, x ^ 3 + y ^ 3 = m ∧ x + y ≠ 0 ∧
      ω * (x + ω * y) / (x + y) = a * (v / u) ^ 3 := by
  let d := u * v * w
  let A := u ^ 3 / d
  let B := (ω ^ 2 * (a * v ^ 3)) / d
  let C := (ω * ((m / a) * w ^ 3)) / d
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) hw
  have hA0 : A ≠ 0 := div_ne_zero (pow_ne_zero _ hu) hd
  have hω0 : ω ≠ 0 := by
    intro h0
    simpa [h0] using hω.pow_eq_one
  have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (hω.ne_one (by decide : 1 < 3))
  have hω3 : ω ^ 2 * ω = 1 := by
    rw [← pow_succ, hω.pow_eq_one]
  have hBscaled : ω * B = a * v ^ 3 / d := by
    dsimp only [B]
    rw [← mul_div_assoc, ← mul_assoc, mul_comm ω (ω ^ 2), hω3, one_mul]
  have hCscaled : ω ^ 2 * C = (m / a) * w ^ 3 / d := by
    dsimp only [C]
    rw [← mul_div_assoc, ← mul_assoc, hω3, one_mul]
  have hsum : A + ω * B + ω ^ 2 * C = 0 := by
    rw [hBscaled, hCscaled]
    dsimp only [A]
    rw [← add_div, ← add_div, h, zero_div]
  have hprod : A * B * C = m := by
    have hBC : (ω ^ 2 * (a * v ^ 3)) * (ω * ((m / a) * w ^ 3)) =
        m * v ^ 3 * w ^ 3 := by
      calc
        _ = ω ^ 3 * (a * (m / a)) * v ^ 3 * w ^ 3 := by ring
        _ = _ := by rw [hω.pow_eq_one, one_mul, mul_div_cancel₀ m ha]
    dsimp only [A, B, C]
    rw [div_mul_div_comm, div_mul_div_comm, mul_assoc _ _ (ω * ((m / a) * w ^ 3)),
      hBC, div_eq_iff (mul_ne_zero (mul_ne_zero hd hd) hd)]
    dsimp only [d]
    ring
  let y := (B - A) / (ω - 1)
  let x := A - y
  have hA : x + y = A := sub_add_cancel A y
  have hy : y * (ω - 1) = B - A := div_mul_cancel₀ _ hω1
  have hB : x + ω * y = B := by
    dsimp only [x]
    linear_combination hy
  have hωsum : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, pow_succ, pow_two, add_assoc] using
      hω.geom_sum_eq_zero (by decide : 1 < 3)
  have hweighted : (x + y) + ω * (x + ω * y) + ω ^ 2 * (x + ω ^ 2 * y) = 0 := by
    linear_combination (x + y) * hωsum + ω * y * hω.pow_eq_one
  have hC : x + ω ^ 2 * y = C := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hω0)
    rw [hA, hB] at hweighted
    linear_combination hweighted - hsum
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [← cubic_linear_factors hω, hA, hB, hC]
    exact hprod
  · simpa only [hA] using hA0
  · rw [hA, hB, hBscaled]
    change (a * v ^ 3 / d) / (u ^ 3 / d) = a * (v / u) ^ 3
    rw [div_div_div_cancel_right₀ hd, div_pow, ← mul_div_assoc]

end OEIS.A060748

#print axioms OEIS.A060748.diagonal_point_gives_affine_cubic
