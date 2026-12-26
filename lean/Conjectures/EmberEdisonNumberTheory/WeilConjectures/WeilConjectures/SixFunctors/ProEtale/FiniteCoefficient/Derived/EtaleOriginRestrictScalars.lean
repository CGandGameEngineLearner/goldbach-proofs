/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.Whiskering
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison

/-!

# Twisting the coefficients of complexes of étale origin

For a ring automorphism `τ : Λ ≃+* Λ`, restricting scalars along `τ` is an autoequivalence of
`ModuleCat Λ`. Applied sectionwise, it gives an exact autoequivalence of the category of
sheaves of `Λ`-modules on any site. On the étale and pro-étale sites of a scheme `T`, it commutes
on the nose with the restriction `ν_*`, which is precomposition, hence with its left adjoint
`ν^*` by uniqueness of left adjoints. Consequently, the twist of a complex of pro-étale sheaves
which is bounded below of étale origin is again bounded below of étale origin.

## Main definitions

- `CategoryTheory.sheafComposeRestrictScalarsAdjunction`: restricting scalars sectionwise along
  a ring automorphism `τ` is left adjoint to restricting scalars sectionwise along `τ⁻¹`.
- `AlgebraicGeometry.ProEtale.comparisonUpperStarRestrictScalarsIso`: the isomorphism
  `ν^* ⋙ (restrictScalars τ) ≅ (restrictScalars τ) ⋙ ν^*`, where `restrictScalars τ` is applied
  sectionwise to étale, resp. pro-étale, sheaves.

## Main statements

- `CategoryTheory.preservesFiniteLimits_sheafCompose_restrictScalars` and
  `CategoryTheory.preservesFiniteColimits_sheafCompose_restrictScalars`: restricting scalars
  along a ring automorphism sectionwise is an exact functor on sheaves of modules.
- `AlgebraicGeometry.ProEtale.DerivedCategory.plusEtaleOrigin_mapDerivedCategory_restrictScalars`:
  restricting scalars along a ring automorphism preserves the complexes which are bounded below
  of étale origin.

## Implementation details

`CategoryTheory.sheafComposeRestrictScalarsAdjunction` is `CategoryTheory.sheafComposeAdjunction`
applied to the equivalence `ModuleCat.restrictScalarsEquivalenceOfRingEquiv τ`. Both sides of
`AlgebraicGeometry.ProEtale.comparisonUpperStarRestrictScalarsIso` are left adjoint to the same
functor, since restricting scalars along `τ⁻¹` commutes on the nose with the restriction `ν_*`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe w v u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace CategoryTheory

variable {C : Type w} [Category.{v} C] (J : GrothendieckTopology C) {R : Type u} [Ring R]
  (τ : R ≃+* R)

/-- Restricting scalars sectionwise along a ring automorphism `τ` is left adjoint to restricting
scalars sectionwise along `τ⁻¹`. -/
noncomputable def sheafComposeRestrictScalarsAdjunction :
    sheafCompose J (ModuleCat.restrictScalars.{max v w} τ.toRingHom) ⊣
      sheafCompose J (ModuleCat.restrictScalars.{max v w} τ.symm.toRingHom) :=
  sheafComposeAdjunction J ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv τ).toAdjunction :
    ModuleCat.restrictScalars.{max v w} τ.toRingHom ⊣
      ModuleCat.restrictScalars.{max v w} τ.symm.toRingHom)

/-- Restricting scalars sectionwise along a ring automorphism is left exact on sheaves. -/
instance preservesFiniteLimits_sheafCompose_restrictScalars :
    PreservesFiniteLimits (sheafCompose J (ModuleCat.restrictScalars.{max v w} τ.toRingHom)) := by
  have : PreservesLimitsOfSize.{0, 0}
      (sheafCompose J (ModuleCat.restrictScalars.{max v w} τ.toRingHom)) :=
    (sheafComposeRestrictScalarsAdjunction J τ.symm).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize0.preservesFiniteLimits _

/-- Restricting scalars sectionwise along a ring automorphism is right exact on sheaves. -/
instance preservesFiniteColimits_sheafCompose_restrictScalars :
    PreservesFiniteColimits
      (sheafCompose J (ModuleCat.restrictScalars.{max v w} τ.toRingHom)) := by
  have : PreservesColimitsOfSize.{0, 0}
      (sheafCompose J (ModuleCat.restrictScalars.{max v w} τ.toRingHom)) :=
    (sheafComposeRestrictScalarsAdjunction J τ).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize0.preservesFiniteColimits _

end CategoryTheory

namespace AlgebraicGeometry.ProEtale

variable {T : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ] (τ : Λ ≃+* Λ)

/-- The comparison functor `ν^*` commutes with restricting scalars sectionwise along a ring
automorphism `τ`. -/
noncomputable def comparisonUpperStarRestrictScalarsIso :
    ν^*(T)[ModuleCat.{u + 1} Λ] ⋙
        sheafCompose (Scheme.ProEt.topology T) (ModuleCat.restrictScalars.{u + 1} τ.toRingHom) ≅
      sheafCompose T.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} τ.toRingHom) ⋙
        ν^*(T)[ModuleCat.{u + 1} Λ] :=
  ((comparisonAdjunction (ModuleCat.{u + 1} Λ) T).comp
      (sheafComposeRestrictScalarsAdjunction (Scheme.ProEt.topology T) τ)).leftAdjointUniq
    (((sheafComposeRestrictScalarsAdjunction T.smallEtaleTopology τ).comp
      (comparisonAdjunction (ModuleCat.{u + 1} Λ) T)).ofNatIsoRight (Iso.refl _))

/-- Restricting scalars along a ring automorphism `τ` preserves the complexes of pro-étale
sheaves which are bounded below of étale origin: the twist of `D(ν^*) K'` is
`D(ν^*)` of the twist of `K'`. -/
theorem DerivedCategory.plusEtaleOrigin_mapDerivedCategory_restrictScalars
    (N : DerivedCategory (Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} Λ)))
    (hN : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T N) :
    DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T
      ((sheafCompose (Scheme.ProEt.topology T)
        (ModuleCat.restrictScalars.{u + 1} τ.toRingHom)).mapDerivedCategory.obj N) := by
  obtain ⟨K', ⟨n, hn⟩, ⟨e⟩⟩ := hN
  refine (DerivedCategory.plusEtaleOrigin _ T).prop_of_iso ?_
    (DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj
      ⟨n, (sheafCompose T.smallEtaleTopology
        (ModuleCat.restrictScalars.{u + 1} τ.toRingHom)).isGE_mapDerivedCategory_obj K' n⟩)
  exact (Functor.mapDerivedCategoryCompIso _ _).app K' ≪≫
    (Functor.mapDerivedCategoryNatIso (comparisonUpperStarRestrictScalarsIso τ)).symm.app K' ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm.app K' ≪≫
    (sheafCompose (Scheme.ProEt.topology T)
      (ModuleCat.restrictScalars.{u + 1} τ.toRingHom)).mapDerivedCategory.mapIso e

end AlgebraicGeometry.ProEtale
