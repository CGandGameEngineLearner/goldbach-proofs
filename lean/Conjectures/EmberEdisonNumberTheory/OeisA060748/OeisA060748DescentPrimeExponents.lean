import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748GlobalLocalRepresentatives

namespace OEIS.A060748

open UniqueFactorizationMonoid
open scoped Classical NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable [NormalizationMonoid (𝓞 K)]

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private theorem descentRepresentative_count [UniqueFactorizationMonoid (𝓞 K)]
    {ω : K} (hω : IsPrimitiveRoot ω 3) (S : Finset (𝓞 K))
    (hS : ∀ p : S, Prime p.val ∧ normalize p.val = p.val)
    (i : Fin 3) (e : S → Fin 3) (p : S) :
    (normalizedFactors (eisensteinDescentRepresentative hω S i e)).count p.val = (e p).val := by
  have hne (q : S) : q.val ^ (e q).val ≠ 0 := pow_ne_zero _ (hS q).1.ne_zero
  have hunit : IsUnit (hω.toInteger ^ i.val) :=
    (hω.toInteger_isPrimitiveRoot.isUnit (by decide)).pow _
  have count_product (T : Finset S) :
      (normalizedFactors (∏ q ∈ T, q.val ^ (e q).val)).count p.val =
        ∑ q ∈ T, if q = p then (e q).val else 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
      rw [Finset.prod_insert hq, Finset.sum_insert hq,
        normalizedFactors_mul (hne q) (Finset.prod_ne_zero_iff.mpr fun s _ => hne s),
        Multiset.count_add, ih, normalizedFactors_of_irreducible_pow (hS q).1.irreducible,
        (hS q).2, Multiset.count_replicate]
      congr 1
      by_cases hqp : q = p
      · subst q
        simp
      · simp [hqp, show q.val ≠ p.val from fun hv => hqp (Subtype.ext hv)]
  rw [eisensteinDescentRepresentative,
    normalizedFactors_mul hunit.ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ => hne q),
    normalizedFactors_of_isUnit hunit, zero_add, count_product]
  simp

/-- Two finite descent representatives in the same cube class have the same prime exponents. -/
theorem descentRepresentative_primeExponents_eq
    {ω : K} (hω : IsPrimitiveRoot ω 3) (S : Finset (𝓞 K))
    (hS : ∀ p : S, Prime p.val ∧ normalize p.val = p.val)
    (i j : Fin 3) (e g : S → Fin 3) {t : K} (ht : t ≠ 0)
    (h : algebraMap (𝓞 K) K (eisensteinDescentRepresentative hω S i e) =
      algebraMap (𝓞 K) K (eisensteinDescentRepresentative hω S j g) * t ^ 3) : e = g := by
  let _ : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let f := algebraMap (𝓞 K) K
  let a := eisensteinDescentRepresentative hω S i e
  let b := eisensteinDescentRepresentative hω S j g
  have hω₀ : hω.toInteger ≠ 0 := (hω.toInteger_isPrimitiveRoot.isUnit (by decide)).ne_zero
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hω₀)
    (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hS p).1.ne_zero)
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ hω₀)
    (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hS p).1.ne_zero)
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) t
  have hy : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero y.property
  have hyf : f (y : 𝓞 K) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective (𝓞 K) K).ne hy
  change t * f (y : 𝓞 K) = f x at hxy
  have hx : x ≠ 0 := by
    intro hz
    exact mul_ne_zero ht hyf (by rw [hxy, hz, map_zero])
  have hclear : a * (y : 𝓞 K) ^ 3 = b * x ^ 3 := by
    apply IsFractionRing.injective (𝓞 K) K
    change f (a * (y : 𝓞 K) ^ 3) = f (b * x ^ 3)
    change f a = f b * t ^ 3 at h
    rw [map_mul, map_mul, map_pow, map_pow, h, mul_assoc, ← mul_pow, hxy]
  funext p
  have counts : (normalizedFactors (a * (y : 𝓞 K) ^ 3)).count p.val =
      (normalizedFactors (b * x ^ 3)).count p.val :=
    congrArg (fun z : 𝓞 K => (normalizedFactors z).count p.val) hclear
  have count_cube {z : 𝓞 K} (hz : z ≠ 0) :
      (normalizedFactors (z ^ 3)).count p.val = 3 * (normalizedFactors z).count p.val := by
    rw [show z ^ 3 = z * (z * z) by ring, normalizedFactors_mul hz (mul_ne_zero hz hz),
      normalizedFactors_mul hz hz]
    simp only [Multiset.count_add]
    omega
  rw [normalizedFactors_mul ha (pow_ne_zero _ hy), normalizedFactors_mul hb (pow_ne_zero _ hx),
    Multiset.count_add, Multiset.count_add, count_cube hy, count_cube hx,
    descentRepresentative_count hω S hS i e p, descentRepresentative_count hω S hS j g p] at counts
  apply Fin.ext
  have he := (e p).isLt
  have hg := (g p).isLt
  omega

end OEIS.A060748

#print axioms OEIS.A060748.descentRepresentative_primeExponents_eq
