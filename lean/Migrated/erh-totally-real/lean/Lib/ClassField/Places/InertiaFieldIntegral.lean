import Lib.ClassField.Places.InertiaFieldResidue

/-! # The geometric valuation ring is integral over the inertia field's valuation ring -/

noncomputable section
namespace New

/-- Integrality already holds over the smaller decomposition-field ring. Passing
its defining monic polynomial to inertia gives integrality of the specified inclusion. -/
theorem IsPlaceOver.isIntegral_valuationRingInclusion {K : Type} [Field K] [NumberField K]
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hv : IsPlaceOver A v) :
    (valuationRingInclusion A (IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A))).IsIntegral := by
  let D := fixedFieldOf (decompGroup Gal(Ω/K) A)
  let F := IntermediateField.fixedField (inertiaGroup Gal(Ω/K) A)
  let V := A.comap F.val.toRingHom
  have sub : D ≤ F := fun r hr ↦ (IntermediateField.mem_fixedField_iff _ _).mpr
    fun σ hσ ↦ hr (⟨σ,(mem_inertiaGroup_iff.mp hσ).mem_decompGroup⟩ : decompGroup Gal(Ω/K) A)
  let i := IntermediateField.inclusion sub
  let b : valRingBelow D A →+* V := (i.toRingHom.comp (valRingBelow D A).subtype).codRestrict V
    fun r ↦ (A.valuation_le_one_iff _).mp r.property
  intro x
  have localGal := hv.isLocalGalois_decompGroup Gal(Ω/K)
  have int := localGal.isIntegral_valRingBelow ⟨x.1, A.valuation_le_one x⟩
  obtain ⟨f,mon,zero⟩ := int
  refine ⟨f.map b,mon.map _,Subtype.ext ?_⟩
  change A.subtype ((f.map b).eval₂ (valuationRingInclusion A F) x) = 0
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  exact zero

end New
