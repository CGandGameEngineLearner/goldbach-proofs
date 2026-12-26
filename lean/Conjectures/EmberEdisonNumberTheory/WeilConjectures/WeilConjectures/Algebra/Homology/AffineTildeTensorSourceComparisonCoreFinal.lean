/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.AffineTildeTensorSourceComparisonCorePre
public import Mathlib.Algebra.Homology.Localization
import all Mathlib.Algebra.Homology.Localization
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedBaseChangeUnitCompatibility

/-! # Core affine derived tensor source comparison

## References

* Stacks Project, Tag 06Y6
* Stacks Project, Tag 08DW
* Stacks Project, Tag 06Z0
* Stacks Project, Tag 08D4
* Stacks Project, Tag 08HY
* Stacks Project, Tag 0AVW
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u w wM
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace AlgebraicGeometry

local instance coreSourceCoordinatesCategory (Y : Scheme.{u}) :
    Category Y.Modules := SheafOfModules.instCategory (R := Y.ringCatSheaf)
local instance coreSourceCoordinatesPreadditive (Y : Scheme.{u}) :
    Preadditive Y.Modules := SheafOfModules.instPreadditive Y.ringCatSheaf
local instance coreSourceCoordinatesAbelian (Y : Scheme.{u}) :
    Abelian Y.Modules := inferInstanceAs (Abelian (SheafOfModules.{u} Y.ringCatSheaf))
local instance coreTildeAdditive (C : Type u) [CommRing C] :
    (affinePushforwardTilde C).Additive := by
  constructor
  intro M N f g
  exact tilde.map_add (R := .of C) f g
local instance coreTildeHomology (C : Type u) [CommRing C] :
    (affinePushforwardTilde C).PreservesHomology := tilde_preservesHomology C
local instance coreTildeLimits (C : Type u) [CommRing C] :
    PreservesFiniteLimits (affinePushforwardTilde C) :=
  (affinePushforwardTilde C).preservesFiniteLimits_of_preservesHomology
local instance coreTildeColimits (C : Type u) [CommRing C] :
    PreservesFiniteColimits (affinePushforwardTilde C) :=
  (affinePushforwardTilde C).preservesFiniteColimits_of_preservesHomology
variable [∀ Y : Scheme.{u},
  HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))]
local instance coreSourceComparisonHasDerivedCategory (Y : Scheme.{u}) :
    HasDerivedCategory.{w} Y.Modules :=
  (‹∀ Z : Scheme.{u},
    HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Z.toRingedSpace))›) Y

local instance corePullbackAdditive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.tensorPullback f).Additive :=
  SingleComplexBaseChange.tensorPullbackAdditive.{u, w} f

omit [∀ Y : Scheme.{u},
  HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))] in
private theorem normalized_unit_exchange
    {C D : Type*} [Category C] [Category D] (L : C ⥤ D)
    {N N' : C} {X Y Z T V : D} (e : X ≅ L.obj N) (u : N ⟶ N') [IsIso u]
    (b : L.obj N' ⟶ Y) (a : Y ⟶ Z) (ε : L.obj N ⟶ T)
    (c : X ⟶ V) (o : V ⟶ T) (d : T ⟶ Z)
    (hc : e.hom ≫ ε = c ≫ o) (hb : L.map u ≫ b ≫ a = ε ≫ d) :
    (e ≪≫ L.mapIso (asIso u)).hom ≫ b ≫ a = c ≫ o ≫ d := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
  rw [hb, ← Category.assoc, hc, Category.assoc]
attribute [local irreducible] tilde tilde.functor Functor.mapDerivedCategory
  affineTildePushforwardComparison Functor.rightDerivedFunctor Functor.rightDerivedFunctorUnit
  Scheme.Modules.tensorPullback schemeDerivedBaseChangeMap moduleHomotopyBaseChange
  affineTildeTensorOrdinarySourceIso affineTildeTensorDerivedCounit

/-- `exists_affineTildeTensorSourceComparisonCore` for
`F₀ = (affinePushforwardTilde B).mapDerivedCategory`. Proving it without `subst` keeps the
`let`s of the statement out of the proof term. -/
private theorem exists_affineTildeTensorSourceComparisonCore_mapDerivedCategory
    (R A B D : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra (A ⊗[R] B) D]
    [HasDerivedCategory.{wM} (ModuleCat.{u} R)]
    [HasDerivedCategory.{wM} (ModuleCat.{u} B)]
    (M : CochainComplex (ModuleCat.{u} A) ℤ)
    (m : ModuleCat.BaseDerivedTensorCohomologyModel R A B M D) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let g := Spec.map (CommRingCat.ofHom (algebraMap R B))
    let H := (HomotopyCategory.quotient _ (.up ℤ)).obj
      (((affinePushforwardTilde A).mapHomologicalComplex (.up ℤ)).obj M)
    ∃ χ : (Functor.mapDerivedCategory.{wM, w} (affinePushforwardTilde B)).obj
          (m.derived.obj (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj
            (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
              (.up ℤ)).obj M)))) ≅
        (derivedPullback g).obj ((schemeDerivedDirectImage f).obj (DerivedCategory.Qh.obj H)),
      ∀ (φ : A →+* D) (ψ : B →+* D)
        (hw : Spec.map (CommRingCat.ofHom φ) ≫ f =
          Spec.map (CommRingCat.ofHom ψ) ≫ g),
        let p := Spec.map (CommRingCat.ofHom φ)
        let f' := Spec.map (CommRingCat.ofHom ψ)
        χ.hom ≫ schemeDerivedBaseChangeMap f f' g p hw (DerivedCategory.Qh.obj H) ≫
          (schemeDerivedDirectImage f').map ((SingleComplexBaseChange.counit p).app H) =
        affineTildeTensorDerivedCounit R A B D M m
            (Functor.mapDerivedCategory.{wM, w} (affinePushforwardTilde B)) rfl ≫
          DerivedCategory.Q.map (affineTildeTensorOrdinarySourceIso R A B M).hom ≫
          cast (by rfl) (DerivedCategory.Qh.{w}.map
            ((moduleHomotopyBaseChange f f' g p hw).app H)) ≫
          (RingedSpace.moduleDirectImage f'.toLRSHom.toShHom).rightDerivedFunctorUnit.app
            (((Scheme.Modules.tensorPullback p).mapHomotopyCategory (.up ℤ)).obj H) := by
  classical
  -- `letI`/`haveI` inline their values: with `let`/`have` binders the kernel compares
  -- the bound variables with the objects written out in the statement, which unfolds large
  -- functors on concrete objects.
  exact
    letI d := (‹∀ Y : Scheme.{u},
      HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))›)
    letI : HasDerivedCategory.{w} (Spec (.of R)).Modules := d _
    letI : HasDerivedCategory.{w} (Spec (.of A)).Modules := d _
    letI : HasDerivedCategory.{w} (Spec (.of B)).Modules := d _
    letI : HasDerivedCategory.{w} (Spec (.of D)).Modules := d _
    letI f := Spec.map (CommRingCat.ofHom (algebraMap R A))
    letI g := Spec.map (CommRingCat.ofHom (algebraMap R B))
    letI C := ((affinePushforwardTilde A).mapHomologicalComplex (.up ℤ)).obj M
    letI H := (HomotopyCategory.quotient _ (.up ℤ)).obj C
    letI E := ModuleCat.extendScalars (algebraMap R B)
    letI T := affinePushforwardTilde B
    letI P := Scheme.Modules.pushforward f
    letI PB := Scheme.Modules.tensorPullback g
    letI PC := P.mapHomologicalComplex (.up ℤ)
    letI qs := HomotopyCategory.quotient (Spec (.of R)).Modules (.up ℤ)
    haveI : PB.Additive := SingleComplexBaseChange.tensorPullbackAdditive.{u, w} g
    haveI : (E ⋙ T).Additive := inferInstance
    haveI : P.Additive := inferInstance
    haveI : (affinePushforwardTilde A ⋙ P).Additive := inferInstance
    haveI : (affinePushforwardTilde A ⋙ P).PreservesZeroMorphisms :=
      ⟨fun _ _ ↦ by
        rw [Functor.comp_map, (affinePushforwardTilde A).map_zero]
        exact P.map_zero _ _⟩
    letI U := RingedSpace.moduleDirectImage f.toLRSHom.toShHom
    letI unit := U.rightDerivedFunctorUnit.{_, _, _, _, w, w}.app H
    haveI hu : IsIso unit := affineTilde_pushforward_unit_isIso R A M
    letI χpre := Classical.choose (affineTildeTensorSourcePrecomparison R A B D M m)
    haveI hc : χpre.hom ≫ (SingleComplexBaseChange.counit g).app (qs.obj (PC.obj C)) =
        affineTildeTensorDerivedCounit R A B D M m
            (affinePushforwardTilde B).mapDerivedCategory rfl ≫
          DerivedCategory.Q.map (affineTildeTensorOrdinarySourceIso R A B M).hom :=
      Classical.choose_spec (affineTildeTensorSourcePrecomparison R A B D M m)
    ⟨χpre ≪≫ (derivedPullback g).mapIso (asIso unit), fun φ ψ hw ↦
      letI p := Spec.map (CommRingCat.ofHom φ)
      letI f' := Spec.map (CommRingCat.ofHom ψ)
      haveI hb : (derivedPullback g).map unit ≫
          schemeDerivedBaseChangeMap f f' g p hw (DerivedCategory.Qh.obj H) ≫
          (schemeDerivedDirectImage f').map ((SingleComplexBaseChange.counit p).app H) =
        (SingleComplexBaseChange.counit g).app (qs.obj (PC.obj C)) ≫
          DerivedCategory.Qh.map ((moduleHomotopyBaseChange f f' g p hw).app H) ≫
          (RingedSpace.moduleDirectImage f'.toLRSHom.toShHom).rightDerivedFunctorUnit.app
            (((Scheme.Modules.tensorPullback p).mapHomotopyCategory (.up ℤ)).obj H) :=
        @derivedBaseChange_unit_compatibility.{u, w} d _ _ _ _ f f' g p hw _ _ H
      normalized_unit_exchange (derivedPullback g) χpre unit
        (schemeDerivedBaseChangeMap f f' g p hw (DerivedCategory.Qh.obj H))
        ((schemeDerivedDirectImage f').map ((SingleComplexBaseChange.counit p).app H))
        ((SingleComplexBaseChange.counit g).app (qs.obj (PC.obj C)))
        (affineTildeTensorDerivedCounit R A B D M m
          (affinePushforwardTilde B).mapDerivedCategory rfl)
        (DerivedCategory.Q.map (affineTildeTensorOrdinarySourceIso R A B M).hom)
        (DerivedCategory.Qh.map ((moduleHomotopyBaseChange f f' g p hw).app H) ≫
          (RingedSpace.moduleDirectImage f'.toLRSHom.toShHom).rightDerivedFunctorUnit.app
            (((Scheme.Modules.tensorPullback p).mapHomotopyCategory (.up ℤ)).obj H)) hc hb⟩


-- Comparing affine tensor units and counits requires substantial reduction.
/-- The affine source comparison is normalized by its derived counit. -/
theorem exists_affineTildeTensorSourceComparisonCore
    (R A B D : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra (A ⊗[R] B) D]
    [HasDerivedCategory.{wM} (ModuleCat.{u} R)]
    [HasDerivedCategory.{wM} (ModuleCat.{u} B)]
    (M : CochainComplex (ModuleCat.{u} A) ℤ)
    (m : ModuleCat.BaseDerivedTensorCohomologyModel R A B M D)
    (F₀ : DerivedCategory.{wM} (ModuleCat.{u} B) ⥤
      schemeDerivedCategory.{u, w} (Spec (.of B)))
    (hF₀ : F₀ = Functor.mapDerivedCategory.{wM, w} (affinePushforwardTilde B)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let g := Spec.map (CommRingCat.ofHom (algebraMap R B))
    let H := (HomotopyCategory.quotient _ (.up ℤ)).obj
      (((affinePushforwardTilde A).mapHomologicalComplex (.up ℤ)).obj M)
    ∃ χ : F₀.obj
          (m.derived.obj (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj
            (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
              (.up ℤ)).obj M)))) ≅
        (derivedPullback g).obj ((schemeDerivedDirectImage f).obj (DerivedCategory.Qh.obj H)),
      ∀ (φ : A →+* D) (ψ : B →+* D)
        (hw : Spec.map (CommRingCat.ofHom φ) ≫ f =
          Spec.map (CommRingCat.ofHom ψ) ≫ g),
        let p := Spec.map (CommRingCat.ofHom φ)
        let f' := Spec.map (CommRingCat.ofHom ψ)
        χ.hom ≫ schemeDerivedBaseChangeMap f f' g p hw (DerivedCategory.Qh.obj H) ≫
          (schemeDerivedDirectImage f').map ((SingleComplexBaseChange.counit p).app H) =
        affineTildeTensorDerivedCounit R A B D M m F₀ hF₀ ≫
          DerivedCategory.Q.map (affineTildeTensorOrdinarySourceIso R A B M).hom ≫
          cast (by rfl) (DerivedCategory.Qh.{w}.map
            ((moduleHomotopyBaseChange f f' g p hw).app H)) ≫
          (RingedSpace.moduleDirectImage f'.toLRSHom.toShHom).rightDerivedFunctorUnit.app
            (((Scheme.Modules.tensorPullback p).mapHomotopyCategory (.up ℤ)).obj H) := by
  subst hF₀
  exact exists_affineTildeTensorSourceComparisonCore_mapDerivedCategory R A B D M m

end AlgebraicGeometry
