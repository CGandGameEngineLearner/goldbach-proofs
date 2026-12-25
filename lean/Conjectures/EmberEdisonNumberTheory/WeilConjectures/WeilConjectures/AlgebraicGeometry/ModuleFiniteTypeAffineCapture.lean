/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Coherent
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ModuleFiniteTypeAffineGenerators
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Modules.QuasicoherentCokernel
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Finite-type capture on a compact open inside an affine open

## References

* [Stacks, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
private theorem isQuasicoherent_overEquiv_functor_obj {X : Scheme.{u}} (U : X.Opens)
    (F : SheafOfModules.{u} (X.ringCatSheaf.over U)) [F.IsQuasicoherent] :
    ((overEquiv U).functor.obj F).IsQuasicoherent := by
  have (V : Over U) :
      HasSheafify (((Opens.grothendieckTopology X).over U).over V) AddCommGrpCat.{u} :=
    inferInstance
  have (V : Over U) :
      (((Opens.grothendieckTopology X).over U).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := inferInstance
  have (V : U.toScheme.Opens) :
      HasSheafify ((Opens.grothendieckTopology U.carrier).over V) AddCommGrpCat.{u} :=
    inferInstance
  have (V : U.toScheme.Opens) :
      ((Opens.grothendieckTopology U.carrier).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := inferInstance
  have := U.instIsDenseSubsiteSubtypeMemOverGrothendieckTopologyOverInverseOverEquivalence
  have (V : U.toScheme.Opens) :
      (Over.post U.overEquivalence.inverse).IsContinuous
        ((Opens.grothendieckTopology U.carrier).over V)
        (((Opens.grothendieckTopology X).over U).over
          (U.overEquivalence.inverse.obj V)) := by
    exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous U.overEquivalence.inverse _ _).overPost V)
  have (V : Over U) :
      (Over.post U.overEquivalence.functor).IsContinuous
        (((Opens.grothendieckTopology X).over U).over V)
        ((Opens.grothendieckTopology U.carrier).over (U.overEquivalence.functor.obj V)) := by
    exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous U.overEquivalence.functor _ _).overPost V)
  exact SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint
    U.overEquivalence.inverse _ (U.sheafOfModulesEquivOverUnit X.ringCatSheaf)

private theorem isQuasicoherent_of_overEquiv_functor_obj {X : Scheme.{u}} (U : X.Opens)
    (F : SheafOfModules.{u} (X.ringCatSheaf.over U))
    (hF : ((overEquiv U).functor.obj F).IsQuasicoherent) :
    F.IsQuasicoherent := by
  have (V : Over U) :
      HasSheafify (((Opens.grothendieckTopology X).over U).over V) AddCommGrpCat.{u} :=
    inferInstance
  have (V : Over U) :
      (((Opens.grothendieckTopology X).over U).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := inferInstance
  have (V : U.toScheme.Opens) :
      HasSheafify ((Opens.grothendieckTopology U.carrier).over V) AddCommGrpCat.{u} :=
    inferInstance
  have (V : U.toScheme.Opens) :
      ((Opens.grothendieckTopology U.carrier).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := inferInstance
  have := U.instIsDenseSubsiteSubtypeMemOverGrothendieckTopologyOverInverseOverEquivalence
  have (V : U.toScheme.Opens) :
      (Over.post U.overEquivalence.inverse).IsContinuous
        ((Opens.grothendieckTopology U.carrier).over V)
        (((Opens.grothendieckTopology X).over U).over
          (U.overEquivalence.inverse.obj V)) := by
    exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous U.overEquivalence.inverse _ _).overPost V)
  have (V : Over U) :
      (Over.post U.overEquivalence.functor).IsContinuous
        (((Opens.grothendieckTopology X).over U).over V)
        ((Opens.grothendieckTopology U.carrier).over (U.overEquivalence.functor.obj V)) := by
    exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous U.overEquivalence.functor _ _).overPost V)
  have hback : ((overEquiv U).inverse.obj ((overEquiv U).functor.obj F)).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint
      U.overEquivalence.functor _ (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf)
  exact (SheafOfModules.isQuasicoherent (X.ringCatSheaf.over U)).prop_of_iso
    ((overEquiv U).unitIso.app F).symm hback

private theorem quasiCoherent_slice_image {X : Scheme.{u}} (U : X.Opens)
    {F G : SheafOfModules.{u} (X.ringCatSheaf.over U)}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) :
    (Abelian.image φ).IsQuasicoherent := by
  let T := (overEquiv U).functor
  have : (T.obj F).IsQuasicoherent := isQuasicoherent_overEquiv_functor_obj U F
  have : (T.obj G).IsQuasicoherent := isQuasicoherent_overEquiv_functor_obj U G
  have hc := isQuasicoherent_cokernel (T.map φ)
  have : (T.obj (Limits.cokernel φ)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
      (Limits.PreservesCokernel.iso T φ).symm hc
  have hk := isQuasicoherent_kernel (T.map (Limits.cokernel.π φ))
  exact isQuasicoherent_of_overEquiv_functor_obj U _
    ((SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
      (Limits.PreservesKernel.iso T (Limits.cokernel.π φ)).symm hk)

private theorem finiteType_image_free_slice (X : Scheme.{u}) (U : X.Opens) (n : ℕ)
    {G : SheafOfModules.{u} (X.ringCatSheaf.over U)}
    (φ : SheafOfModules.free (R := X.ringCatSheaf.over U) (ULift.{u} (Fin n)) ⟶ G) :
    (Abelian.image φ).IsFiniteType := by
  have hs (V : Over U) :
      HasSheafify (((Opens.grothendieckTopology X).over U).over V) AddCommGrpCat.{u} :=
    inferInstance
  have (V : Over U) :
      HasWeakSheafify (((Opens.grothendieckTopology X).over U).over V) AddCommGrpCat.{u} :=
    (hs V).isRightAdjoint
  have (V : Over U) :
      (((Opens.grothendieckTopology X).over U).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := inferInstance
  let g := (SheafOfModules.free.generatingSections
    (R := X.ringCatSheaf.over U) (ULift.{u} (Fin n))).ofEpi (Abelian.factorThruImage φ)
  let q := g.localGeneratorsData
  have : g.IsFiniteType := ⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩
  apply SheafOfModules.IsFiniteType.mk
  refine ⟨q, ?_⟩
  refine SheafOfModules.LocalGeneratorsData.IsFiniteType.mk (p := q) (fun i ↦ ?_)
  dsimp [q, SheafOfModules.GeneratingSections.localGeneratorsData]
  infer_instance

private theorem overMap_preservesMonomorphisms (X : Scheme.{u}) {K V : X.Opens} (hKV : K ≤ V) :
    (SheafOfModules.overMap (moduleRings X.toRingedSpace) (homOfLE hKV) :
      SheafOfModules.{u} _ ⥤ _).PreservesMonomorphisms := by
  let T := SheafOfModules.overMap (moduleRings X.toRingedSpace) (homOfLE hKV)
  let B := (overEquiv K).functor
  have : Limits.PreservesLimitsOfSize.{u, u} (T ⋙ B) :=
    Limits.preservesLimits_of_natIso (overMapCompOverEquiv (homOfLE hKV)).symm
  have : Limits.ReflectsLimitsOfSize.{u, u} B :=
    Limits.reflectsLimits_of_reflectsIsomorphisms
  have : Limits.PreservesLimitsOfSize.{u, u} T :=
    Limits.preservesLimits_of_reflects_of_preserves _ B
  exact preservesMonomorphisms_of_preservesLimitsOfShape T

private theorem isIso_map_image_ι {C D : Type*} [Category C] [Category D] [Abelian C]
    [Abelian D] (T : C ⥤ D) [T.PreservesMonomorphisms] {A B : C} (φ : A ⟶ B)
    (hφ : Epi (T.map φ)) : IsIso (T.map (Abelian.image.ι φ)) := by
  have : Mono (T.map (Abelian.image.ι φ)) := T.map_mono _
  have : Epi (T.map (Abelian.image.ι φ)) :=
    epi_of_epi_fac (by rw [← T.map_comp, Abelian.image.fac])
  exact isIso_of_mono_of_epi _

private theorem image_free_slice_isQuasicoherent_isFiniteType (X : Scheme.{u}) (U : X.Opens)
    (n : ℕ) {G : SheafOfModules.{u} (X.ringCatSheaf.over U)}
    (φ : SheafOfModules.free (R := X.ringCatSheaf.over U) (ULift.{u} (Fin n)) ⟶ G)
    (hG : G.IsQuasicoherent) :
    (Abelian.image φ).IsQuasicoherent ∧ (Abelian.image φ).IsFiniteType :=
  ⟨@quasiCoherent_slice_image X U _ G
    (SheafOfModules.isQuasicoherent_free (R := X.ringCatSheaf.over U) (ULift.{u} (Fin n)))
    hG φ, finiteType_image_free_slice X U n φ⟩

/-- A quasi-coherent module on an affine open has a finite-type submodule agreeing
with it on a compact open where it is already of finite type (Stacks, Tag 01PF). -/
theorem exists_finiteType_affine_capture
    (X : Scheme.{u}) (V : X.affineOpens) (K : X.Opens)
    (hK : IsCompact (K : Set X)) (hKV : K ≤ V.1)
    (H : SheafOfModules.{u} (moduleRings X.toRingedSpace)) [H.IsQuasicoherent]
    [(H.over K).IsFiniteType] :
    ∃ Q : SheafOfModules.{u} ((moduleRings X.toRingedSpace).over V.1),
      Q.IsQuasicoherent ∧ Q.IsFiniteType ∧ ∃ (ι : Q ⟶ H.over V.1),
        Mono ι ∧ IsIso ((SheafOfModules.overMap (moduleRings X.toRingedSpace)
          (homOfLE hKV)).map ι) := by
  obtain ⟨n, φ, hφ⟩ := exists_finiteType_affine_generators X V K hK hKV H
  obtain ⟨hqc, hft⟩ := image_free_slice_isQuasicoherent_isFiniteType X V.1 n φ
    (SheafOfModules.isQuasicoherent_over H V.1)
  refine ⟨Abelian.image φ, hqc, hft, Abelian.image.ι φ, inferInstance, ?_⟩
  have := overMap_preservesMonomorphisms X hKV
  exact isIso_map_image_ι _ φ hφ

end AlgebraicGeometry.Scheme.Modules
