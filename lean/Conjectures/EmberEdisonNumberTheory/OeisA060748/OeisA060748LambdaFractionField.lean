import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicFractionField
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaLocalCubic

/-!
# The A060748 local test over the fraction field

This is the modulus-nine test for a normalized ternary cubic over the fraction
field of a Henselian valuation ring with an Eisenstein root.
-/

namespace OEIS.A060748

open IsLocalRing

/-- Every nonzero solution over the fraction field yields a primitive solution
in the valuation ring. With normalized coefficient exponents, solubility is
therefore equivalent to the disjunction of the three modulus-nine tests. -/
theorem eisenstein_fraction_field_cubic_iff_mod_nine {R K α : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R] [HenselianLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hωmax : 1 - ω ∈ maximalIdeal R)
    (rep : α → R)
    (hrep : Function.Surjective fun i => Ideal.Quotient.mk
      (Ideal.span ({(9 : R)} : Set R)) (rep i))
    (b c : Rˣ) {r s : ℕ} (hr : r < 3) (hs : s < 3) :
    (∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      x ^ 3 + (algebraMap R K (1 - ω)) ^ r * algebraMap R K (b : R) * y ^ 3 +
        (algebraMap R K (1 - ω)) ^ s * algebraMap R K (c : R) * z ^ 3 = 0) ↔
      cubicChartTest (Ideal.span ({(9 : R)} : Set R)) (1 - ω) rep
        ((1 - ω) ^ r * (b : R)) ((1 - ω) ^ s * (c : R)) 1 0 ∨
      cubicChartTest (Ideal.span ({(9 : R)} : Set R)) (1 - ω) rep
        1 ((1 - ω) ^ s * (c : R)) b r ∨
      cubicChartTest (Ideal.span ({(9 : R)} : Set R)) (1 - ω) rep
        1 ((1 - ω) ^ r * (b : R)) c s := by
  have hnormalize := primitive_cubic_iff_fraction_field (R := R) (K := K)
    1 ((1 - ω) ^ r * (b : R)) ((1 - ω) ^ s * (c : R))
  simp only [map_mul, map_pow, map_one, one_mul] at hnormalize
  exact hnormalize.symm.trans (eisenstein_primitive_cubic_iff_mod_nine hω hωmax rep hrep b c hr hs)

end OEIS.A060748

#print axioms OEIS.A060748.eisenstein_fraction_field_cubic_iff_mod_nine
