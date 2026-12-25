import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748DescentPrimeExponents
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748EisensteinUnitCube

namespace OEIS.A060748

open scoped NumberField

/-- The finite representative recovers both coordinates from its fractional cube class. -/
theorem descentRepresentative_exponents_eq {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] [NormalizationMonoid (𝓞 K)]
    {ω : K} (hω : IsPrimitiveRoot ω 3) (S : Finset (𝓞 K))
    (hS : ∀ p : S, Prime p.val ∧ normalize p.val = p.val)
    (i j : Fin 3) (e g : S → Fin 3) {t : K} (ht : t ≠ 0)
    (h : algebraMap (𝓞 K) K (eisensteinDescentRepresentative hω S i e) =
      algebraMap (𝓞 K) K (eisensteinDescentRepresentative hω S j g) * t ^ 3) :
    i = j ∧ e = g := by
  have he : e = g := descentRepresentative_primeExponents_eq hω S hS i j e g ht h
  refine ⟨?_, he⟩
  subst g
  let P : 𝓞 K := ∏ p : S, p.val ^ (e p).val
  let f := algebraMap (𝓞 K) K
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hS p).1.ne_zero
  have hfP : f P ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective (𝓞 K) K).ne hP
  apply eisenstein_unit_exponent_eq_of_cube hω i j t
  apply mul_right_cancel₀ hfP
  change f (hω.toInteger ^ i.val * P) = f (hω.toInteger ^ j.val * P) * t ^ 3 at h
  rw [map_mul, map_mul] at h
  calc
    f (hω.toInteger ^ i.val) * f P = (f (hω.toInteger ^ j.val) * f P) * t ^ 3 := h
    _ = (f (hω.toInteger ^ j.val) * t ^ 3) * f P := by ac_rfl

end OEIS.A060748

#print axioms OEIS.A060748.descentRepresentative_exponents_eq
