/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.AffinePushforwardComparisonCoordinates
public import Mathlib.Algebra.Homology.Localization
import all Mathlib.Algebra.Homology.Localization

/-! # Naturality of the ordinary affine comparison on cohomology

## References

* Stacks Project, Tag 0AVW
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u w
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace AlgebraicGeometry
private lemma cancelComparison {D : Type*} [Category D]
    {X₀ X₁ X₂ Y₀ Y₁ Y₂ Z : D} (s : X₁ ≅ X₀) (t : Y₁ ≅ Y₀) (u : X₂ ≅ X₁) (v : Y₂ ≅ Y₁)
    (σ : X₀ ⟶ Y₀) (m : X₁ ⟶ Y₁) (n : X₂ ⟶ Y₂) (e e' : Y₂ ⟶ Z) (he : e = e')
    (hn : m ≫ v.inv = u.inv ≫ n) (hh : m = s.hom ≫ σ ≫ t.inv) :
    s.inv ≫ u.inv ≫ n ≫ e = σ ≫ t.inv ≫ v.inv ≫ e' := by
  subst he
  rw [← reassoc_of% hn, hh]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/- Two casts of the same term agree. Proving this by `rfl` at the use site would make the kernel
reduce both casts, re-checking the equality of their (large) types. -/
private lemma cast_eq_cast.{v} {α β : Sort v} (h₁ h₂ : α = β) (x : α) : cast h₁ x = cast h₂ x :=
  rfl

private lemma homologyMap_mapNatTrans_app {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology C] [CategoryWithHomology D]
    {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [F.PreservesHomology] [G.PreservesHomology] (τ : F ⟶ G) (K : CochainComplex C ℤ) (i : ℤ) :
    (HomologicalComplex.homologyFunctor D (.up ℤ) i).map
        ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) =
      ((K.sc i).mapHomologyIso F).hom ≫ τ.app (K.homology i) ≫ ((K.sc i).mapHomologyIso G).inv :=
  ShortComplex.homologyMap_mapNatTrans (K.sc i) τ

variable [∀ Y : Scheme.{u},
  HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))]

/-- The ordinary comparison can be evaluated on cohomology before the derived unit. -/
theorem affinePushforwardComparison_factorization
    (A B : Type u) [CommRing A] [CommRing B] (φ : B →+* A) (i : ℤ)
    (σ : ModuleCat.restrictScalars φ ⋙ affinePushforwardTilde B ≅
      affinePushforwardTilde A ⋙
        Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ)))
    [(affinePushforwardTilde A ⋙ RingedSpace.moduleDirectImage
      (Spec.map (CommRingCat.ofHom φ)).toLRSHom.toShHom).PreservesZeroMorphisms]
    [(affinePushforwardTilde A ⋙ RingedSpace.moduleDirectImage
      (Spec.map (CommRingCat.ofHom φ)).toLRSHom.toShHom).PreservesHomology]
    (C : CochainComplex (ModuleCat A) ℤ) :
    affinePushforwardCohomologyMapOfComparison A B φ σ C i =
      σ.hom.app (C.homology i) ≫
        ((C.sc i).mapHomologyIso
          (affinePushforwardTilde A ⋙ RingedSpace.moduleDirectImage
            (Spec.map (CommRingCat.ofHom φ)).toLRSHom.toShHom)).inv ≫
        ((DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{u} (moduleRings (Spec (.of B)).toRingedSpace)) i).app
          (((affinePushforwardTilde A ⋙ RingedSpace.moduleDirectImage
            (Spec.map (CommRingCat.ofHom φ)).toLRSHom.toShHom).mapHomologicalComplex
              (.up ℤ)).obj C)).inv ≫
        (cast (by rfl)
          ((DerivedCategory.homologyFunctor
            (SheafOfModules.{u} (moduleRings (Spec (.of B)).toRingedSpace)) i).map
            ((RingedSpace.moduleDirectImage
              (Spec.map (CommRingCat.ofHom φ)).toLRSHom.toShHom).rightDerivedFunctorUnit.app
              ((HomotopyCategory.quotient _ (.up ℤ)).obj
                (((affinePushforwardTilde A).mapHomologicalComplex (.up ℤ)).obj C))))) := by
  let F := ModuleCat.restrictScalars φ ⋙ affinePushforwardTilde B
  let G := affinePushforwardTilde A ⋙ RingedSpace.moduleDirectImage
    (Spec.map (CommRingCat.ofHom φ)).toLRSHom.toShHom
  let : (affinePushforwardTilde B).Additive := by
    constructor
    intro M N f g
    exact tilde.map_add (R := .of B) f g
  let : (affinePushforwardTilde B).PreservesHomology := tilde_preservesHomology B
  let : PreservesFiniteLimits (affinePushforwardTilde B) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  let : PreservesFiniteColimits (affinePushforwardTilde B) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  let : F.PreservesHomology := inferInstance
  let : (affinePushforwardTilde A ⋙
      Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).PreservesZeroMorphisms :=
    ⟨fun X Y => by
      rw [Functor.comp_map, (affinePushforwardTilde A).map_zero]
      exact (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).map_zero _ _⟩
  let σ' : F ≅ G := σ
  let a := (σ'.hom.mapHomologicalComplex (.up ℤ)).app C
  have hn := (DerivedCategory.homologyFunctorFactors
    (SheafOfModules.{u} (moduleRings (Spec (.of B)).toRingedSpace)) i).inv.naturality a
  dsimp only [Functor.comp_map] at hn
  dsimp only [affinePushforwardCohomologyMapOfComparison]
  have hh := homologyMap_mapNatTrans_app σ'.hom C i
  dsimp only [F, G, σ'] at hh
  exact cancelComparison _ _ _ _ _ _ _ _ _ (cast_eq_cast _ _ _) hn hh

end AlgebraicGeometry
