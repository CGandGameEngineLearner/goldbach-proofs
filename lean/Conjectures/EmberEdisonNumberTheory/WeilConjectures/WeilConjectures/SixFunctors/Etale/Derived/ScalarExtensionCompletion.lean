/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.Complete.IntegralCompletion
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.ScalarExtension

/-!
# Scalar extension commutes with derived completion and rationalization

Let `E ⊆ E'` be finite extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, with rings of integers `𝒪_E ⊆ 𝒪_{E'}`,
and let `Ψ = - ⊗ᴸ_{𝒪_E} 𝒪_{E'} : D(Y_ét, 𝒪_E) ⥤ D(Y_ét, 𝒪_{E'})` be derived extension of scalars.
This file shows that the scalar extension `- ⊗_E E' : D_comp(Y_ét, E) ⥤ D_comp(Y_ét, E')` of
the rationalized completion of a complex `K` is the rationalized completion of `Ψ K`, naturally
in `K`.

Restriction of scalars along `𝒪_E ⟶ 𝒪_{E'}` preserves derived completeness, being right adjoint
to `Ψ`, which carries objects on which a uniformizer of `𝒪_E` acts invertibly to objects on which
a uniformizer of `𝒪_{E'}` acts invertibly. Hence the derived base change between the integral
stages `D_comp(Y_ét, 𝒪_E) ⥤ D_comp(Y_ét, 𝒪_{E'})` is left adjoint to the restriction of
scalars between the integral stages, and both composites `(-)^ ⋙ (- ⊗ᴸ 𝒪_{E'})` and
`Ψ ⋙ (-)^` are left adjoint to `D_comp(Y_ét, 𝒪_{E'}) ⥤ D(Y_ét, 𝒪_E)`.

## Main results

- `PadicAlgCl.integersShrinkMap_mem_maximalIdealShrink`: the inclusion `𝒪_E ⟶ 𝒪_{E'}` carries
  the maximal ideal into the maximal ideal.
- `AlgebraicGeometry.Etale.derivedCompleteIntegral_derivedRestrictScalars_integersShrinkMap`:
  restriction of scalars along `𝒪_E ⟶ 𝒪_{E'}` preserves derived completeness.
- `AlgebraicGeometry.Etale.derivedCompleteIntegralScalarExtensionAdjunction`: the derived base
  change between the integral stages is left adjoint to restriction of scalars.
- `AlgebraicGeometry.Etale.completionCompDerivedCompleteIntegralScalarExtensionIso`:
  `(-)^ ⋙ (- ⊗ᴸ 𝒪_{E'}) ≅ Ψ ⋙ (-)^`.
- `AlgebraicGeometry.Etale.completionCompDerivedCompleteRationalScalarExtensionIso`: the
  rationalized completion followed by `- ⊗_E E'` is `Ψ` followed by the rationalized
  completion.
- `AlgebraicGeometry.Etale.nonempty_arrowIso_derivedCompleteRationalScalarExtension_map`: the
  same statement for morphisms, as an isomorphism of arrows.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe w u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

attribute [local instance] AlgebraicGeometry.Scheme.Etale.essentiallySmall

namespace PadicAlgCl

variable (l : ℕ) [Fact l.Prime] (E E' : Type w) [Field E] [Field E']
  [Algebra E (PadicAlgCl l)] [Algebra E' (PadicAlgCl l)] [Algebra E E']
  [IsScalarTower E E' (PadicAlgCl l)] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)]
  [FiniteDimensional ℚ_[l] E] [Algebra ℚ_[l] E'] [IsScalarTower ℚ_[l] E' (PadicAlgCl l)]
  [FiniteDimensional ℚ_[l] E'] [Small.{u + 1} E] [Small.{u + 1} E']

/-- The inclusion `𝒪_E ⟶ 𝒪_{E'}` carries the maximal ideal `𝔪_E` into `𝔪_{E'}`: it is an
injective integral morphism of local rings, hence a local morphism. -/
lemma integersShrinkMap_mem_maximalIdealShrink {x : Shrink.{u + 1} (integers l E)}
    (hx : x ∈ maximalIdealShrink l E) :
    integersShrinkMap l E E' x ∈ maximalIdealShrink l E' := by
  have hf : (integersShrinkMap.{w, u} l E E').Finite := finite_integersShrinkMap l E E'
  have := hf.to_isIntegral.isLocalHom (integersShrinkMap_injective l E E')
  have hx' : ¬IsUnit x := by
    rw [maximalIdealShrink, Ideal.mem_map_of_equiv] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [isUnit_map_iff]
    exact (IsLocalRing.mem_maximalIdeal z).1 hz
  rw [maximalIdealShrink, Ideal.mem_map_of_equiv]
  refine ⟨(shrinkRingEquiv l E').symm (integersShrinkMap l E E' x), ?_, by simp⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  exact fun h ↦ hx' (isUnit_of_map_unit _ _ h)

end PadicAlgCl

namespace AlgebraicGeometry

open Scheme

namespace Etale

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ", " Λ ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

variable (l : ℕ) [Fact l.Prime] (E E' : Type w) [Field E] [Field E']
  [Algebra E (PadicAlgCl l)] [Algebra E' (PadicAlgCl l)] [Algebra E E']
  [IsScalarTower E E' (PadicAlgCl l)] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)]
  [FiniteDimensional ℚ_[l] E] [Algebra ℚ_[l] E'] [IsScalarTower ℚ_[l] E' (PadicAlgCl l)]
  [FiniteDimensional ℚ_[l] E'] [Small.{u + 1} E] [Small.{u + 1} E']

variable {Y : Scheme.{u}}

variable {l E E'} in
/-- Restriction of scalars along `𝒪_E ⟶ 𝒪_{E'}` preserves derived completeness: a morphism
`Z ⟶ Res K` from an object on which a uniformizer `ϖ_E` acts invertibly corresponds to a
morphism `Z ⊗ᴸ 𝒪_{E'} ⟶ K`, and a uniformizer of `𝒪_{E'}`, dividing the image of `ϖ_E`, acts
invertibly on `Z ⊗ᴸ 𝒪_{E'}`. -/
theorem derivedCompleteIntegral_derivedRestrictScalars_integersShrinkMap
    {K : 𝐃(Y, Shrink.{u + 1} (PadicAlgCl.integers l E'))}
    (hK : _root_.DerivedCategory.derivedCompleteIntegral Y.smallEtaleTopology l E' K) :
    _root_.DerivedCategory.derivedCompleteIntegral Y.smallEtaleTopology l E
      ((derivedRestrictScalars (PadicAlgCl.integersShrinkMap l E E') Y).obj K) := by
  let φ := PadicAlgCl.integersShrinkMap.{w, u} l E E'
  let adj := derivedBaseChangeAdjunction φ Y exists_isDerivedBaseChange_integersShrinkMap
  obtain ⟨ϖE, hϖE, hIE⟩ :=
    PadicAlgCl.exists_mem_nonZeroDivisors_maximalIdealShrink_eq_span.{w, u} l E
  obtain ⟨ϖL, hϖL, hIL⟩ :=
    PadicAlgCl.exists_mem_nonZeroDivisors_maximalIdealShrink_eq_span.{w, u} l E'
  replace hK := (_root_.DerivedCategory.derivedComplete_iff_rightOrthogonal hϖL hIL K).1 hK
  refine (_root_.DerivedCategory.derivedComplete_iff_rightOrthogonal hϖE hIE _).2 ?_
  intro Z f (hZ : IsIso (ϖE • 𝟙 Z))
  have hdvd : ϖL ∣ φ ϖE := by
    rw [← Ideal.mem_span_singleton, ← hIL]
    exact PadicAlgCl.integersShrinkMap_mem_maximalIdealShrink l E E'
      (hIE ▸ Ideal.mem_span_singleton_self ϖE)
  have hΨZ : IsIso (φ ϖE • 𝟙 ((derivedBaseChange φ Y
      exists_isDerivedBaseChange_integersShrinkMap).obj Z)) := by
    rw [← CategoryTheory.Functor.map_id, ← derivedBaseChange_map_smul]
    exact Functor.map_isIso _ _
  rw [← (adj.homEquiv _ _).apply_symm_apply f,
    hK ((adj.homEquiv _ _).symm f) (_root_.DerivedCategory.smulInvertible.of_dvd hdvd hΨZ),
    Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]

/-- Restriction of scalars `D_comp(Y_ét, 𝒪_{E'}) ⥤ D_comp(Y_ét, 𝒪_E)` between the integral
stages, along `𝒪_E ⟶ 𝒪_{E'}`. -/
noncomputable def derivedCompleteIntegralRestrictScalars :
    DerivedCategoryDerivedCompleteIntegral Y.smallEtaleTopology l E' ⥤
      DerivedCategoryDerivedCompleteIntegral Y.smallEtaleTopology l E :=
  (_root_.DerivedCategory.derivedCompleteIntegral Y.smallEtaleTopology l E).lift
    ((_root_.DerivedCategory.derivedCompleteIntegral Y.smallEtaleTopology l E').ι ⋙
      derivedRestrictScalars (PadicAlgCl.integersShrinkMap l E E') Y)
    fun K ↦ derivedCompleteIntegral_derivedRestrictScalars_integersShrinkMap K.property

/-- The derived base change `D_comp(Y_ét, 𝒪_E) ⥤ D_comp(Y_ét, 𝒪_{E'})` between the integral
stages is left adjoint to restriction of scalars: the restriction of the adjunction between
derived base change and restriction of scalars to derived complete objects. -/
noncomputable def derivedCompleteIntegralScalarExtensionAdjunction :
    derivedCompleteIntegralScalarExtension (Y := Y) l E E' ⊣
      derivedCompleteIntegralRestrictScalars l E E' :=
  (derivedBaseChangeAdjunction (PadicAlgCl.integersShrinkMap l E E') Y
    exists_isDerivedBaseChange_integersShrinkMap).restrictFullyFaithful
    (iC := DerivedCategoryDerivedCompleteIntegral.ι Y.smallEtaleTopology l E)
    (iD := DerivedCategoryDerivedCompleteIntegral.ι Y.smallEtaleTopology l E')
    (.ofFullyFaithful _) (.ofFullyFaithful _) (Iso.refl _) (Iso.refl _)

/-- Derived extension of scalars commutes with derived completion: the completion of `K` followed
by the derived base change between the integral stages is the completion of `K ⊗ᴸ_{𝒪_E} 𝒪_{E'}`,
both functors being left adjoint to `D_comp(Y_ét, 𝒪_{E'}) ⥤ D(Y_ét, 𝒪_E)`. -/
noncomputable def completionCompDerivedCompleteIntegralScalarExtensionIso :
    DerivedCategoryDerivedCompleteIntegral.completion Y.smallEtaleTopology l E ⋙
        derivedCompleteIntegralScalarExtension l E E' ≅
      L(sheafExtendScalars (PadicAlgCl.integersShrinkMap l E E') Y) ⋙
        DerivedCategoryDerivedCompleteIntegral.completion Y.smallEtaleTopology l E' :=
  ((DerivedCategoryDerivedCompleteIntegral.completionAdjunction _ l E).comp
      (derivedCompleteIntegralScalarExtensionAdjunction l E E')).leftAdjointUniq
    (((leftDerivedEtaleSheafExtendScalarsAdjunction _ Y).comp
      (DerivedCategoryDerivedCompleteIntegral.completionAdjunction _ l E')).ofNatIsoRight
        (Iso.refl _))

/-- The scalar extension `- ⊗_E E'` of the rationalization of an integral object `K` is the
rationalization of its derived base change, naturally in `K`. -/
noncomputable def fromIntegralCompDerivedCompleteRationalScalarExtensionIso :
    DerivedCategoryDerivedCompleteRational.fromIntegral Y.smallEtaleTopology l E ⋙
        derivedCompleteRationalScalarExtension l E E' ≅
      derivedCompleteIntegralScalarExtension l E E' ⋙
        DerivedCategoryDerivedCompleteRational.fromIntegral Y.smallEtaleTopology l E' :=
  Localization.Lifting.iso (Rationalization.Q _ _)
    (Rationalization.W (nonZeroDivisors (Shrink.{u + 1} (PadicAlgCl.integers l E))) _)
    (derivedCompleteIntegralScalarExtension l E E' ⋙ Rationalization.Q _ _)
    (derivedCompleteRationalScalarExtension l E E')

/-- The scalar extension `- ⊗_E E' : D_comp(Y_ét, E) ⥤ D_comp(Y_ét, E')` of the rationalized
completion of `K ∈ D(Y_ét, 𝒪_E)` is the rationalized completion of `K ⊗ᴸ_{𝒪_E} 𝒪_{E'}`,
naturally in `K`. -/
noncomputable def completionCompDerivedCompleteRationalScalarExtensionIso :
    DerivedCategoryDerivedCompleteIntegral.completion Y.smallEtaleTopology l E ⋙
        DerivedCategoryDerivedCompleteRational.fromIntegral Y.smallEtaleTopology l E ⋙
          derivedCompleteRationalScalarExtension l E E' ≅
      L(sheafExtendScalars (PadicAlgCl.integersShrinkMap l E E') Y) ⋙
        DerivedCategoryDerivedCompleteIntegral.completion Y.smallEtaleTopology l E' ⋙
          DerivedCategoryDerivedCompleteRational.fromIntegral Y.smallEtaleTopology l E' :=
  Functor.isoWhiskerLeft _ (fromIntegralCompDerivedCompleteRationalScalarExtensionIso l E E') ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (completionCompDerivedCompleteIntegralScalarExtensionIso l E E') _ ≪≫
    Functor.associator _ _ _

/-- The scalar extension `- ⊗_E E'` of the rationalized completion of a morphism
`a : K₁ ⟶ K₂` of `D(Y_ét, 𝒪_E)` is, as an arrow, the rationalized completion of the derived
extension of scalars `a ⊗ᴸ_{𝒪_E} 𝒪_{E'}`. -/
theorem nonempty_arrowIso_derivedCompleteRationalScalarExtension_map
    {K₁ K₂ : 𝐃(Y, Shrink.{u + 1} (PadicAlgCl.integers l E))} (a : K₁ ⟶ K₂) :
    Nonempty (Arrow.mk ((derivedCompleteRationalScalarExtension l E E').map
        ((DerivedCategoryDerivedCompleteRational.fromIntegral Y.smallEtaleTopology l E).map
          ((DerivedCategoryDerivedCompleteIntegral.completion Y.smallEtaleTopology l E).map a))) ≅
      Arrow.mk ((DerivedCategoryDerivedCompleteRational.fromIntegral Y.smallEtaleTopology l E').map
          ((DerivedCategoryDerivedCompleteIntegral.completion Y.smallEtaleTopology l E').map
            ((L(sheafExtendScalars (PadicAlgCl.integersShrinkMap l E E') Y)).map a)))) :=
  ⟨Arrow.isoOfNatIso (completionCompDerivedCompleteRationalScalarExtensionIso l E E')
    (Arrow.mk a)⟩

end Etale

end AlgebraicGeometry
