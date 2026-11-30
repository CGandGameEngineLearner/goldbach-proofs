import New.Congruences.BrumerStark.HilbertRayAvatar
import New.BrumerStark.EisensteinConductor
import DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.GaloisCharacterAtFieldConductor

/-! # The narrow Artin quotient at the conductor of the abelian layer

At a multiple of the conductor the map to the entire Galois group takes
the same value on the T2 ray avatar and the restriction of an absolute
Galois element. Thus every character uses one ray quotient, even after
selecting only some of the odd characters for the determinant.
-/

noncomputable section

namespace ERH.DKRibet

open New NumberField New.BrumerStark DedekindZetaZeroFree.AbelianQuotient
open ClassFieldTheory ClassFieldTheory.GlobalClassFieldComparison
open scoped NumberField

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsAbelianGalois F L]

/-- Finite conductor of the complete extension, before restriction of the character roster. -/
abbrev ribetConductor := finiteRayModulusIdeal F (normConductorRayClassModulus F L).finitePart

theorem ribetConductor_ne_zero : ribetConductor F L ≠ 0 := finiteRayModulusIdeal_ne_bot _ _

variable {n : Ideal (𝓞 F)} (hn : n ≠ 0) (hd : ribetConductor F L ∣ n)

/-- Artin on the ray group of the T2 level. The possible extra primes in
the level, including the smoothing prime, are forgotten before taking Artin. -/
def ribetConductorArtin : RayIdealClass F n hn →* (L ≃ₐ[F] L) :=
  (normConductorArtin F L).comp ((rayClassGroupCast (narrowIdealModulus_normConductor F L)).toMonoidHom.comp
    (rayRestriction (ribetConductor_ne_zero F L) hn hd))

theorem ribetConductorArtin_surjective : Function.Surjective (ribetConductorArtin F L hn hd) :=
  (normConductorArtin_surjective F L).comp
    ((rayClassGroupCast _).surjective.comp (rayRestriction_surjective hd))

/-- Changing the auxiliary level above the common conductor only forgets
ray conditions. The Artin homomorphism of the complete layer is preserved. -/
theorem ribetConductorArtin_restrict {N : Ideal (𝓞 F)} (hN : N ≠ 0) (h : n ∣ N) :
    (ribetConductorArtin F L hn hd).comp (rayRestriction hn hN h) =
      ribetConductorArtin F L hN (hd.trans h) := by
  simp only [ribetConductorArtin, MonoidHom.comp_assoc, rayRestriction_comp]

private theorem cast_prime {a b : RayClassModulus F} (h : a = b) (v : FinPlace F)
    (hv : v ∉ a.finitePart.support) :
    rayClassGroupCast h (rayClassOfFinitePrime a v hv) =
      rayClassOfFinitePrime b v (h ▸ hv) := by cases h; rfl

theorem ribetConductorArtin_prime (v : FinPlace F) (hv : v ∉ (narrowIdealModulus F n hn).finitePart.support)
    (w : FinPlace L) (hw : w.asIdeal.LiesOver v.asIdeal) :
    ribetConductorArtin F L hn hd (rayClassOfFinitePrime _ v hv) =
      arithmeticFrobeniusAt (K := F) w := by
  have hm : v.asIdeal ⊔ ribetConductor F L = ⊤ := by
    by_contra h
    have le : ribetConductor F L ≤ v.asIdeal :=
      le_sup_right.trans_eq (v.isMaximal.eq_of_le h le_sup_left).symm
    exact hv ((narrowModulus_support_iff F n hn v).2 ((Ideal.le_of_dvd hd).trans le))
  unfold ribetConductorArtin rayRestriction
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rayClassIdealModulusProjection_prime,
    cast_prime, normConductorArtin_prime]
  exact arithmeticPrimeArtin_eq_arithmeticFrobeniusAt v w hw ((normConductorIdeal_coprime F L v).mp hm w hw)

variable [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]

/-- Equality on every absolute Galois element, including at ramified places. -/
theorem ribetConductorArtin_projection :
    (ribetConductorArtin F L hn hd).comp (exists_hilbert_ray_projection F n hn).choose =
      AlgEquiv.restrictNormalHom L := by
  let α := (exists_hilbert_ray_projection F n hn).choose
  let res := (AlgEquiv.restrictNormalHom L : Gal(Ω/F) →* (L ≃ₐ[F] L))
  have lα : IsLocallyConstant α := (exists_hilbert_ray_projection F n hn).choose_spec.2.1
  have lr : IsLocallyConstant res := locallyConstant_finite_restriction
  apply MonoidHom.ext
  intro g
  have U := (lα.isOpen_fiber (α g)).inter (lr.isOpen_fiber (res g))
  obtain ⟨v,hv,-,A,hA,s,hs,hf,-⟩ := New.chebotarev U ⟨g,rfl,rfl⟩
    (narrowIdealModulus F n hn).finitePart.support.finite_toSet
  have hα : α s = α g := hs.1
  have hr : res s = res g := hs.2
  have hoff : ¬v.asIdeal ∣ n := fun h ↦ hv ((narrowModulus_support_iff F n hn v).mpr (Ideal.le_of_dvd h))
  have hclass := ((exists_hilbert_ray_projection F n hn).choose_spec.2.2 v hoff A hA).2 s hf
  rw [rayIdealClass_of_finitePrime F n hn v hv] at hclass
  obtain ⟨w, hw, hb⟩ := hA.exists_above (L := L)
  have below : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg (·.asIdeal) hb.symm⟩
  change ribetConductorArtin F L hn hd (α g) = res g
  rw [← hα, ← hr, ← show rayClassOfFinitePrime _ v hv = α s from Option.some.inj hclass,
    ribetConductorArtin_prime F L hn hd v hv w below]
  have hun : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
    apply (normConductorIdeal_coprime F L v).mp _ w below
    by_contra h
    apply hoff ((Ideal.dvd_iff_le.mpr ?_).trans hd)
    exact le_sup_right.trans_eq (v.isMaximal.eq_of_le h le_sup_left).symm
  have hq : Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) = v.q := by
    rw [← below.over, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hf' : IsArithFrobAt (𝓞 F) (res s) w.asIdeal := fun x ↦ by
    change (res s • x - x ^ Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F))) ∈ w.asIdeal
    rw [hq]
    apply (hw _).mp
    change A.valuation (algebraMap L Ω ((res s) (x : L) - (x : L) ^ v.q)) < 1
    have commutes : algebraMap L Ω ((res s) (x : L)) = s (algebraMap L Ω (x : L)) :=
      AlgHom.restrictNormal_commutes s.toAlgHom L _
    rw [map_sub, map_pow, commutes]
    exact hf.2 _ (A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A x⟩)
  have eq := hf'.mul_inv_mem_inertia (IsArithFrobAt.arithFrobAt (𝓞 F) (L ≃ₐ[F] L) w.asIdeal)
  rw [(unramifiedIffInertiaBot v w below).mp hun, Subgroup.mem_bot, mul_inv_eq_one] at eq
  exact eq.symm

end ERH.DKRibet
