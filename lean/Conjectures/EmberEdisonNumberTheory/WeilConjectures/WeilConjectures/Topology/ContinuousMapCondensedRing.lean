/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingObjects.Condensed.ContinuousMap
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SheafTensor

/-!
# Continuous-map condensed rings with arbitrary coefficient universe

## Implementation details

The upstream continuous-map construction fixes the coefficient ring in `Type 0`.
These universe-polymorphic versions retain the same sections, restrictions and canonical
ring-object construction, allowing independent universes for the profinite sets and ring.
The common coefficient universe is `max u v + 1`, so sheafification is available.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

open CategoryTheory Opposite
open scoped CategoryTheory.MonoidalClosed

namespace Profinite

/-- Continuous maps into an arbitrary topological ring, with pointwise operations and
precomposition restrictions. The lift changes only the universe of sections. -/
noncomputable def continuousMapRingPresheafOfUniverse (T : Type v) [TopologicalSpace T]
    [Ring T] [IsTopologicalRing T] : Profinite.{u}ᵒᵖ ⥤ RingCat.{max u v + 1} where
  obj S := RingCat.of (ULift.{max u v + 1} C(S.unop, T))
  map f := RingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp
      (((ContinuousMap.compRightAlgHom ℤ T f.unop.hom.hom).toRingHom).comp
        ULift.ringEquiv.toRingHom))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The continuous-map presheaf is a sheaf of unital rings. -/
theorem isSheaf_continuousMapRingPresheafOfUniverse (T : Type v) [TopologicalSpace T]
    [Ring T] [IsTopologicalRing T] :
    Presheaf.IsSheaf (coherentTopology Profinite.{u})
      (continuousMapRingPresheafOfUniverse.{u, v} T) := by
  let e : continuousMapRingPresheafOfUniverse.{u, v} T ⋙
      forget RingCat.{max u v + 1} ≅
      ContinuousMap.yonedaPresheaf Profinite.toTopCat.{u} T ⋙
        uliftFunctor.{max u v + 1} :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  have h : Presheaf.IsSheaf (coherentTopology Profinite.{u})
      (continuousMapRingPresheafOfUniverse.{u, v} T ⋙
        forget RingCat.{max u v + 1}) := by
    rw [Presheaf.isSheaf_of_iso_iff e,
      isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff,
      ← isSheaf_iff_isSheaf_of_type]
    rw [Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition]
    refine ⟨inferInstance, ?_⟩
    apply +allowSynthFailures equalizerCondition_yonedaPresheaf Profinite.toTopCat.{u} T
    intro Z B π hπ
    exact .of_surjective_continuous (((Profinite.effectiveEpi_tfae π).out 1 3).mp hπ)
      π.hom.hom.continuous
  exact Presheaf.isSheaf_coherent_of_hasPullbacks_of_comp
    (continuousMapRingPresheafOfUniverse.{u, v} T)
    (forget RingCat.{max u v + 1}) h

/-- The condensed ring with sections `C(S, T)` and precomposition restrictions. -/
noncomputable def continuousMapRingSheafOfUniverse (T : Type v) [TopologicalSpace T]
    [Ring T] [IsTopologicalRing T] :
    Sheaf (coherentTopology Profinite.{u}) RingCat.{max u v + 1} :=
  ⟨continuousMapRingPresheafOfUniverse T,
    isSheaf_continuousMapRingPresheafOfUniverse T⟩

/-- The actual abelian sheaf underlying the continuous-map condensed ring. -/
noncomputable def continuousMapRingObjOfUniverse (T : Type v) [TopologicalSpace T]
    [Ring T] [IsTopologicalRing T] :
    Sheaf (coherentTopology Profinite.{u}) AddCommGrpCat.{max u v + 1} :=
  (sheafCompose (coherentTopology Profinite.{u})
    (forget₂ RingCat.{max u v + 1} AddCommGrpCat.{max u v + 1})).obj
      (continuousMapRingSheafOfUniverse T)

/-- The canonical ring-object structure for the sheafified tensor over the integers,
transporting the sectionwise multiplication and integer unit along the sheafification counit. -/
@[instance_reducible]
noncomputable def continuousMapRingObjOfUniverseMonObj (T : Type v) [TopologicalSpace T]
    [Ring T] [IsTopologicalRing T] :
    @MonObj (Sheaf (coherentTopology Profinite.{u}) AddCommGrpCat.{max u v + 1}) _
      (sfbSheafTensorStructure (A := AddCommGrpCat.{max u v + 1})
        (coherentTopology Profinite.{u})).monoidal
      (continuousMapRingObjOfUniverse T) := by
  let h := presheaf_enrichedHoms_exist
    (C := Profinite.{u}) (A := AddCommGrpCat.{max u v + 1})
  letI : ∀ (F G : Profinite.{u}ᵒᵖ ⥤ AddCommGrpCat.{max u v + 1}),
    Enriched.FunctorCategory.HasEnrichedHom AddCommGrpCat.{max u v + 1} F G := h.1
  letI : ∀ (F G : Profinite.{u}ᵒᵖ ⥤ AddCommGrpCat.{max u v + 1}),
    Enriched.FunctorCategory.HasFunctorEnrichedHom AddCommGrpCat.{max u v + 1} F G := h.2
  exact Sheaf.monObj_sheafCompose_obj (coherentTopology Profinite.{u})
    (continuousMapRingSheafOfUniverse T)

end Profinite

namespace Profinite

section

open CategoryTheory Opposite
open scoped CategoryTheory.MonoidalClosed

/-- The canonical ring object is commutative when the topological ring is commutative. -/
theorem isCommMonObj_continuousMapRingObjOfUniverse (T : Type v) [TopologicalSpace T]
    [CommRing T] [IsTopologicalRing T] :
    @IsCommMonObj
      (Sheaf (coherentTopology Profinite.{u}) AddCommGrpCat.{max u v + 1}) _
      (sfbSheafTensorStructure (A := AddCommGrpCat.{max u v + 1})
        (coherentTopology Profinite.{u})).monoidal
      (sfbSheafTensorStructure (A := AddCommGrpCat.{max u v + 1})
        (coherentTopology Profinite.{u})).symmetric.toBraidedCategory
      (continuousMapRingObjOfUniverse T) (continuousMapRingObjOfUniverseMonObj T) := by
  let h := presheaf_enrichedHoms_exist
    (C := Profinite.{u}) (A := AddCommGrpCat.{max u v + 1})
  let : ∀ (F G : Profinite.{u}ᵒᵖ ⥤ AddCommGrpCat.{max u v + 1}),
    Enriched.FunctorCategory.HasEnrichedHom AddCommGrpCat.{max u v + 1} F G := h.1
  let : ∀ (F G : Profinite.{u}ᵒᵖ ⥤ AddCommGrpCat.{max u v + 1}),
    Enriched.FunctorCategory.HasFunctorEnrichedHom AddCommGrpCat.{max u v + 1} F G := h.2
  exact Sheaf.isCommMonObj_sheafCompose_obj (coherentTopology Profinite.{u})
    (continuousMapRingSheafOfUniverse T)
    fun S (a b : ULift.{max u v + 1} C(S.unop, T)) ↦ mul_comm a b

end

end Profinite
