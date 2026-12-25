import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PoonenFiniteDirections
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A collision in the same affine chart of an odd-degree homogeneous form
must lie over a zero of the form or have unequal slopes. -/

namespace PolynomialMapsFromAlpoge

open MvPolynomial

/-- On a nonzero-value direction, a homogeneous form of odd degree separates
the scales of its rational points. -/
theorem eq_of_homogeneous_eval_eq_of_slope_eq
    {G : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hG : G.IsHomogeneous d) (hd : Odd d)
    {x y : Fin 2 → ℚ} (hx : x 1 ≠ 0) (hy : y 1 ≠ 0)
    (hslope : x 0 / x 1 = y 0 / y 1) (hvalue : G.eval x = G.eval y)
    (hnonzero : G.eval y ≠ 0) : x = y := by
  let q := x 1 / y 1
  have hscale : x = q • y := by
    funext i
    fin_cases i
    · change x 0 = (x 1 / y 1) * y 0
      have hcross := (div_eq_div_iff hx hy).mp hslope
      calc
        x 0 = (x 0 * y 1) / y 1 := (mul_div_cancel_right₀ _ hy).symm
        _ = (x 1 / y 1) * y 0 := by rw [hcross, div_mul_eq_mul_div, mul_comm (y 0) (x 1)]
    · change x 1 = (x 1 / y 1) * y 1
      exact (div_mul_cancel₀ _ hy).symm
  have hpow : q ^ d = 1 := by
    apply mul_right_cancel₀ hnonzero
    rw [one_mul, ← hG.eval_smul q y, ← hscale, hvalue]
  have hq : q = 1 := hd.pow_injective (hpow.trans (one_pow d).symm)
  simpa only [hq, one_smul] using hscale

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.eq_of_homogeneous_eval_eq_of_slope_eq
