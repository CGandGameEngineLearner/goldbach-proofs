import Lib.CM.ReflexField
import Lib.ClassField.Places.Ideles

/-! # The reflex norm on nonzero fractional ideals

Descend the finite idele homomorphism through the divisor map. Its kernel
consists of integral units at every finite place. This works at ramified
primes as well. See Milne, *Complex Multiplication*, Remark 1.25. -/

noncomputable section
open NumberField IsDedekindDomain FractionalIdeal
open scoped Classical nonZeroDivisors

namespace New.CMType

variable (K : Type) [Field K] [NumberField K]

/-- The finite idele divisor map, normalized by the chosen local uniformizers. -/
def ideleDivisor : (𝔸f K)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (exists_idele_divisor_hom (K := K)).choose

theorem ideleDivisor_ker : (ideleDivisor K).ker = idelesUnitOff ∅ :=
  (exists_idele_divisor_hom (K := K)).choose_spec.2.1

theorem ideleDivisor_principal (x : Kˣ) :
    ideleDivisor K (principalIdele x) = toPrincipalIdeal (𝓞 K) K x :=
  (exists_idele_divisor_hom (K := K)).choose_spec.2.2.2 x

theorem ideleDivisor_surjective : Function.Surjective (ideleDivisor K) := by
  intro I
  let prime (v : FinPlace K) := FractionalIdeal.mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hp (v : FinPlace K) : prime v ∈ (ideleDivisor K).range :=
    ⟨locIdele v (uniformizer v), (exists_idele_divisor_hom (K := K)).choose_spec.2.2.1 v⟩
  have he : ∏ᶠ v : FinPlace K, prime v ^ count K v I.val = I := by
    apply Units.ext
    change Units.coeHom _ _ = _
    rw [MonoidHom.map_finprod_of_injective _ Units.val_injective]
    simpa [prime, FractionalIdeal.coe_mk0] using finprod_heightOneSpectrum_factorization' K I.ne_zero
  rw [← he]
  exact finprod_induction (· ∈ (ideleDivisor K).range) (one_mem _) (fun _ _ ↦ mul_mem)
    fun v ↦ Subgroup.zpow_mem _ (hp v) _

variable (E : Type) [Field E] [CMType E] (baseEmb : E →ₐ[ℚ] galoisClosureC E)

theorem reflexFiniteNorm_mem_units {a : (𝔸f (reflexField E))ˣ}
    (ha : a ∈ idelesUnitOff ∅) : a.map (reflexFiniteNorm E baseEmb) ∈ idelesUnitOff ∅ :=
  idelesUnitOff_empty.ge ((idelesUnitOff_empty.le ha).imp
    (reflexFiniteNorm_integral E baseEmb) (reflexFiniteNorm_integral E baseEmb))

/-- The induced homomorphism on the full group of nonzero fractional ideals of the reflex field. -/
def reflexIdealNorm : (FractionalIdeal (𝓞 (reflexField E))⁰ (reflexField E))ˣ →*
    (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
  (ideleDivisor (reflexField E)).liftOfSurjective (ideleDivisor_surjective _) ⟨
    (ideleDivisor E).comp (Units.map (reflexFiniteNorm E baseEmb)), by
      intro a ha
      change a.map (reflexFiniteNorm E baseEmb) ∈ (ideleDivisor E).ker
      rw [ideleDivisor_ker] at ha ⊢
      exact reflexFiniteNorm_mem_units E baseEmb ha⟩

theorem reflexIdealNorm_divisor (a : (𝔸f (reflexField E))ˣ) :
    reflexIdealNorm E baseEmb (ideleDivisor (reflexField E) a) =
      ideleDivisor E (a.map (reflexFiniteNorm E baseEmb)) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem reflexIdealNorm_principal (x : (reflexField E)ˣ) :
    reflexIdealNorm E baseEmb (toPrincipalIdeal _ _ x) = toPrincipalIdeal _ _ (x.map (reflexNorm E baseEmb)) := by
  rw [← ideleDivisor_principal, reflexIdealNorm_divisor, reflexFiniteNorm_principalIdele, ideleDivisor_principal]

end New.CMType
