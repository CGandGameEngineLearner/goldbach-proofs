import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748AffineFiniteSearch
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748DescentRepresentativeUniqueness

namespace OEIS.A060748

open IsDedekindDomain NumberField UniqueFactorizationMonoid
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable [NormalizationMonoid (𝓞 K)]

/-- The normalized prime factors of the nonzero total coefficient supply the
indices for the finite Eisenstein descent search. -/
noncomputable def eisensteinDescentSupport (m : 𝓞 K) : Finset (𝓞 K) := by
  classical
  letI : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  exact (normalizedFactors m).toFinset

theorem mem_eisensteinDescentSupport_iff {m p : 𝓞 K} (hm : m ≠ 0) :
    p ∈ eisensteinDescentSupport m ↔ Prime p ∧ normalize p = p ∧ p ∣ m := by
  classical
  letI : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  rw [eisensteinDescentSupport, Multiset.mem_toFinset, mem_normalizedFactors_iff' hm,
    irreducible_iff_prime]

/-- An affine solution determines a unique tuple of descent exponents on the
normalized prime factors of the total coefficient. Its representative is
locally soluble at every finite place. -/
theorem affine_cubic_has_unique_descent_index
    {ω x y : K} (hω : IsPrimitiveRoot ω 3)
    (m : 𝓞 K) (hm : m ≠ 0) (hxy : x ^ 3 + y ^ 3 = algebraMap (𝓞 K) K m) :
    let S := eisensteinDescentSupport m
    ∃! index : Fin 3 × (S → Fin 3),
      ∃ t : K, t ≠ 0 ∧
        let b := eisensteinDescentRepresentative hω S index.1 index.2
        ω * (x + ω * y) / (x + y) = algebraMap (𝓞 K) K b * t ^ 3 ∧
          ∀ v : HeightOneSpectrum (𝓞 K),
            let f := algebraMap (𝓞 K) (v.adicCompletion K)
            lambdaCubicHasPoint (f b) (f m / f b) := by
  intro S
  have hS (p : 𝓞 K) (hp : Prime p) (hdiv : p ∣ m) (hn : normalize p = p) : p ∈ S :=
    (mem_eisensteinDescentSupport_iff hm).2 ⟨hp, hn, hdiv⟩
  have hnormalized (p : S) : Prime p.val ∧ normalize p.val = p.val :=
    let hp := (mem_eisensteinDescentSupport_iff hm).1 p.property
    ⟨hp.1, hp.2.1⟩
  obtain ⟨i, e, t, ht, heq, hlocal⟩ :=
    affine_cubic_descent_in_finite_search hω m hm hxy S hS
  refine ⟨(i, e), ⟨t, ht, heq, hlocal⟩, ?_⟩
  rintro ⟨j, g⟩ ⟨u, hu, hueq, _⟩
  let f := algebraMap (𝓞 K) K
  let a := f (eisensteinDescentRepresentative hω S i e)
  let b := f (eisensteinDescentRepresentative hω S j g)
  have hab : b * u ^ 3 = a * t ^ 3 := hueq.symm.trans heq
  have hcube : b = a * (t / u) ^ 3 := by
    calc
      b = (b * u ^ 3) / u ^ 3 := by field_simp
      _ = (a * t ^ 3) / u ^ 3 := by rw [hab]
      _ = a * (t / u) ^ 3 := by rw [div_pow, mul_div_assoc]
  obtain ⟨hij, heg⟩ :=
    descentRepresentative_exponents_eq hω S hnormalized j i g e (div_ne_zero ht hu) hcube
  exact Prod.ext hij heg

end OEIS.A060748

#print axioms OEIS.A060748.mem_eisensteinDescentSupport_iff
#print axioms OEIS.A060748.affine_cubic_has_unique_descent_index
