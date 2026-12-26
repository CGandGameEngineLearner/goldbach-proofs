/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.BaseChange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.QuasiCompact
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.EtaleCohomology.Purity.Smooth.CohomologicalSmoothness
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.EtaleCohomology.Purity.Smooth.AffineSpacePurity
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.EtaleCohomology.Purity.Smooth.Deformation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.EtaleCohomology.Purity.Smooth.SectionThomFrames
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.TensorStructure

/-!
# Finite-coefficient smooth purity

For `f : X ⟶ Y` smooth separated of pure relative dimension `d` and a finite coefficient ring
`Λ` whose exponent is invertible on `X`, *smooth purity* says `ω_f ≅ Λ_X(d)[2d]`, hence
`Rf^! K ≅ Lf^* K(d)[2d]`. It rests on *cohomological smoothness*, stated in
`WeilConjectures.EtaleCohomology.Purity.Smooth.CohomologicalSmoothness`.

## Main definitions

- `AlgebraicGeometry.Etale.twistShiftObjIso`: the twist reassociation
  `M(m)[2m] ≅ M ⊗ Λ_X(m)[2m]`.
- `AlgebraicGeometry.Etale.smoothPurityIso`: the smooth purity map
  `γ_{f,K} : Lf^* K(d)[2d] ≅ Rf^! K`.
- `AlgebraicGeometry.Etale.smoothPullbackExchange`: the smooth pullback exchange
  `Lg^* Rf^! K ≅ Rf'^! Lv^* K`.

## Main statements

- `AlgebraicGeometry.Etale.nonempty_iso_sectionInvariant_diagonal`: `𝒞(p₁, Δ) ≅ ω_f`.
- `AlgebraicGeometry.Etale.nonempty_iso_dualizingComplex_twistShift`: `ω_f ≅ Λ_X(d)[2d]`.
- `AlgebraicGeometry.Etale.nonempty_iso_rightDerivedUpperShriek_twistShift`:
  `Rf^! K ≅ Lf^* K(d)[2d]`.
- `AlgebraicGeometry.Etale.nonempty_iso_dualizingComplex_comp`: `ω_{g ≫ f} ≅ ω_g ⊗ Lg^* ω_f`.
- `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_comp_smoothPullbackExchange_hom`: smooth
  base-change coherence.

## Implementation details

The identification `ω_f ≅ Λ_X(d)[2d]` is obtained from the diagonal `Δ : X ⟶ X ×_Y X`, a closed
section of the first projection `p₁`: smooth base change gives `𝒞(p₁, Δ) ≅ ω_f`, and the section
invariant of a section of a smooth morphism is `Λ_X(d)[2d]`
(`AlgebraicGeometry.Etale.nonempty_iso_sectionInvariant_twistShift_of_section`). The latter
glues a fundamental class of `Δ` directly from étale coordinate frames near the diagonal, as for
regular immersions, rather than using the deformation to the normal cone.

The isomorphisms of this file should be the canonical ones, built from the mate
`φ_K : Lf^* K ⊗ ω_f ⟶ Rf^! K` of the projection formula. That map does not exist yet — the
projection map itself is a TODO of `WeilConjectures.SixFunctors.Etale.Derived.Exchange` — so
each statement records the existence of the isomorphism only. For the same reason the smooth
purity map `γ_{f,K}` and the smooth pullback exchange are built from their constituent
isomorphisms, which are arguments of the constructions.

Statements whose type does not mention the relative dimension `d` carry `include d in`;
without it the hypothesis `[SmoothOfRelativeDimension d f]` would silently be dropped.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasTateTwist Λ] {X Y : Scheme.{u}}
  {d : ℕ} (f : X ⟶ Y) [IsSeparated f] [SmoothOfRelativeDimension d f] [HasCompactification f]
  [HasInvertibleExponent Λ X]

/-! ### The twist reassociation and its compatibility with pullback -/

section Twist

variable (X) in
/-- The twist reassociation

`M(m)[2m] = (M ⊗ Λ_X(m))[2m] ≅ M ⊗ Λ_X(m)[2m]`,

moving the shift into the twisting factor and reading `Λ_X(m)[2m]` as the twist-and-shift
of `Λ_X`. -/
noncomputable def twistShiftObjIso (m : ℤ)
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (twistShift Λ X m).obj M ≅
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M).obj
        ((twistShift Λ X m).obj (constantComplex Λ X)) :=
  ((((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M).commShiftIso (2 * m)).app
      (tateObject Λ X m)).symm ≪≫
    ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M).mapIso (twistShiftConstantComplexIso Λ X m).symm
end Twist

/-! ### The diagonal -/

omit [HasTateTwist Λ] [IsSeparated f] in
include d in
/-- **Base change for the dualizing object of a projection.** Let `W = X ×_Y X` with projections
`p₁, p₂`, for `f` smooth and quasi-compact over a quasi-separated `Y`. Then

`ω_{p₁} = Rp₁^! Λ_X ≅ Lp₂^* Rf^! Λ_Y = Lp₂^* ω_f`. -/
theorem nonempty_iso_dualizingComplex_pullbackFst [QuasiSeparatedSpace Y] [QuasiCompact f] :
    Nonempty (dualizingComplex Λ (pullback.fst f f) ≅
      (L((pullback.snd f f)^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ f)) := by
  obtain ⟨e⟩ := nonempty_iso_leftDerivedUpperStar_comp_rightDerivedUpperShriek Λ (d := d) f
    (IsPullback.of_hasPullback f f).flip
  obtain ⟨ι⟩ := nonempty_iso_leftDerivedUpperStar_unit (ModuleCat.{u + 1} Λ) f
  exact ⟨(rightDerivedUpperShriek _ (pullback.fst f f)).mapIso ι.symm ≪≫ (e.app (𝟙_ _)).symm⟩

omit [HasTateTwist Λ] [IsSeparated f] in
include d in
/-- **Base change for the dualizing object of a projection.** For the projections `p₁, p₂` of
`X ×_Y X`: `ω_{p₂} ≅ Lp₁^* ω_f`. -/
theorem nonempty_iso_dualizingComplex_pullbackSnd [QuasiSeparatedSpace Y] [QuasiCompact f] :
    Nonempty (dualizingComplex Λ (pullback.snd f f) ≅
      (L((pullback.fst f f)^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ f)) := by
  obtain ⟨e⟩ := nonempty_iso_leftDerivedUpperStar_comp_rightDerivedUpperShriek Λ (d := d) f
    (IsPullback.of_hasPullback f f)
  obtain ⟨ι⟩ := nonempty_iso_leftDerivedUpperStar_unit (ModuleCat.{u + 1} Λ) f
  exact ⟨(rightDerivedUpperShriek _ (pullback.snd f f)).mapIso ι.symm ≪≫ (e.app (𝟙_ _)).symm⟩

omit [HasTateTwist Λ] [IsSeparated f] in
include d in
/-- The section invariant of the diagonal `Δ : X ⟶ X ×_Y X`, a closed section of `p₁`, is the
dualizing complex of `f`: `𝒞(p₁, Δ) ≅ ω_f`. -/
theorem nonempty_iso_sectionInvariant_diagonal [QuasiSeparatedSpace Y] [QuasiCompact f] :
    Nonempty (sectionInvariant Λ (pullback.fst f f) (pullback.diagonal f) ≅
      dualizingComplex Λ f) := by
  obtain ⟨e⟩ := nonempty_iso_dualizingComplex_pullbackFst Λ (d := d) f
  exact ⟨(L((pullback.diagonal f)^*[ModuleCat.{u + 1} Λ])).mapIso e ≪≫
    (leftDerivedUpperStarCompSectionIso _ _ _ (pullback.diagonal_snd f)).app _⟩

/-- **Smooth purity, finite coefficients.** For `f : X ⟶ Y` smooth separated of pure relative
dimension `d`, `Y` separated of finite type over a field, and a finite coefficient ring `Λ`
whose exponent is invertible on `X`,

`ω_f = Rf^! Λ_Y ≅ Λ_X(d)[2d]`. -/
theorem nonempty_iso_dualizingComplex_twistShift [HasTateTwist.IsNormalized Λ]
    {k : Type u} [Field k]
    (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY] :
    Nonempty (dualizingComplex Λ f ≅
      (twistShift Λ X d).obj (constantComplex Λ X)) := by
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated aY
  have : QuasiCompact f := HasCompactification.quasiCompact_of_locallyOfFiniteType f aY
  have := SmoothOfRelativeDimension.smooth d f
  have : HasInvertibleExponent Λ (pullback f f) := .of_hom (pullback.fst f f)
  obtain ⟨e₁⟩ := nonempty_iso_sectionInvariant_diagonal Λ (d := d) f
  obtain ⟨e₂⟩ := nonempty_iso_sectionInvariant_twistShift_of_section Λ d (pullback.fst f f)
    (pullback.diagonal f) (pullback.diagonal_fst f) (f ≫ aY)
  exact ⟨e₁.symm ≪≫ e₂⟩

/-! ### The smooth purity map -/

/-- For `f` smooth separated of pure relative dimension `d` and `K ∈ D(Y_ét, Λ)`, the *smooth
purity map* is the composite

`γ_{f,K} : Lf^* K(d)[2d] ≅ Lf^* K ⊗ Λ_X(d)[2d] ≅ Lf^* K ⊗ ω_f ≅ Rf^! K`

of the twist reassociation (`AlgebraicGeometry.Etale.twistShiftObjIso`), the inverse of a
given identification `θ : ω_f ≅ Λ_X(d)[2d]`, and a given tensor formula
`φ : Lf^* K ⊗ ω_f ≅ Rf^! K`. -/
noncomputable def smoothPurityIso
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (θ : dualizingComplex Λ f ≅
      (twistShift Λ X d).obj (constantComplex Λ X))
    (φ : ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)).obj
          (dualizingComplex Λ f) ≅
      (rightDerivedUpperShriek Λ f).obj K) :
    (twistShift Λ X d).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K) ≅
      (rightDerivedUpperShriek Λ f).obj K :=
  twistShiftObjIso Λ X d _ ≪≫
    ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)).mapIso
      θ.symm ≪≫ φ

/-- **The purity isomorphism on all coefficients.** For `f` smooth separated of pure relative
dimension `d` and every `K ∈ D^b_{ctf}(Y, Λ)`,

`Rf^! K ≅ (Lf^* K)(d)[2d]`. -/
theorem nonempty_iso_rightDerivedUpperShriek_twistShift [HasTateTwist.IsNormalized Λ]
    {k : Type u} [Field k]
    (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (hK : DerivedCategory.boundedConstructibleFiniteTor Λ Y K) :
    Nonempty ((rightDerivedUpperShriek Λ f).obj K ≅
      (twistShift Λ X d).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)) := by
  obtain ⟨θ⟩ := nonempty_iso_dualizingComplex_twistShift Λ (d := d) f aY
  obtain ⟨φ⟩ := nonempty_iso_rightDerivedUpperShriek_obj_derivedTensor Λ (d := d) f K hK
  exact ⟨(smoothPurityIso Λ (d := d) f K θ φ).symm⟩

include d in
/-- **Additivity of the dualizing complex under composition.** For composable smooth separated
morphisms `g : W ⟶ X` and `f : X ⟶ Y`,

`ω_{g ≫ f} ≅ ω_g ⊗^L Lg^* ω_f`. -/
theorem nonempty_iso_dualizingComplex_comp [HasTateTwist.IsNormalized Λ]
    {k : Type u} [Field k] (aY : Y ⟶ Spec (.of k))
    [IsSeparated aY] [LocallyOfFiniteType aY] {W : Scheme.{u}} {e : ℕ} (g : W ⟶ X)
    [IsSeparated g] [SmoothOfRelativeDimension e g] [HasCompactification g]
    [HasCompactification (g ≫ f)] [HasInvertibleExponent Λ W] :
    Nonempty (dualizingComplex Λ (g ≫ f) ≅
      ((derivedTensor (ModuleCat.{u + 1} Λ) W).obj
          (dualizingComplex Λ g)).obj
        ((L((g)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ f))) := by
  obtain ⟨θ⟩ := nonempty_iso_dualizingComplex_twistShift Λ (d := e + d) (g ≫ f) aY
  obtain ⟨θg⟩ := nonempty_iso_dualizingComplex_twistShift Λ (d := e) g (f ≫ aY)
  obtain ⟨θf⟩ := nonempty_iso_dualizingComplex_twistShift Λ (d := d) f aY
  exact ⟨θ ≪≫ twistShiftConstantComplexIso Λ W _ ≪≫ eqToIso (by push_cast; rfl) ≪≫
    (shiftTateObjectAddIso Λ W e d).symm ≪≫
    ((derivedTensor _ W).mapIso (θg ≪≫ twistShiftConstantComplexIso Λ W e).symm).app _ ≪≫
    ((derivedTensor _ W).obj (dualizingComplex _ g)).mapIso
      ((L((g)^*[ModuleCat.{u + 1} Λ])).mapIso (θf ≪≫ twistShiftConstantComplexIso Λ X d) ≪≫
        leftDerivedUpperStarTateShiftIso Λ g d).symm⟩

/-! ### Base change -/

section BaseChange

variable {X' Y' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ Y'} {v : Y' ⟶ Y}
  [HasInvertibleExponent Λ X']

variable (d) in
/-- The base-change identification of the source of the purity map: for a commutative square
`g ≫ f = f' ≫ v`,

`Lg^* (Lf^* K(d)[2d]) ≅ (Lg^* Lf^* K)(d)[2d] ≅ (Lf'^* Lv^* K)(d)[2d]`. -/
noncomputable def leftDerivedUpperStarTwistShiftBaseChangeIso (sq : CommSq g f' f v)
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).obj
        ((twistShift Λ X d).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)) ≅
      (twistShift Λ X' d).obj ((L((f')^*[ModuleCat.{u + 1} Λ])).obj
        ((L((v)^*[ModuleCat.{u + 1} Λ])).obj K)) :=
  leftDerivedUpperStarTwistShiftIso Λ g d _ ≪≫ (twistShift Λ X' d).mapIso
    (((leftDerivedUpperStarComp _ g f (g ≫ f) rfl).app K).symm ≪≫
      (leftDerivedUpperStarComp _ f' v (g ≫ f) sq.w).app K)

variable [HasCompactification f']

/-- For a cartesian square `g ≫ f = f' ≫ v` with `f` smooth of relative dimension `d`, the smooth
pullback exchange is the composite

`Ex^{!,sm}_{f,v,K} : Lg^* Rf^! K ≅ Lg^* Lf^* K(d)[2d] ≅ Lf'^* Lv^* K(d)[2d] ≅ Rf'^! Lv^* K`

of the inverse of `Lg^* γ_{f,K}`, the base-change identification
`AlgebraicGeometry.Etale.leftDerivedUpperStarTwistShiftBaseChangeIso` and `γ_{f',Lv^* K}`,
where `γ_{f,K}` and `γ_{f',Lv^* K}` are the smooth purity maps
(`AlgebraicGeometry.Etale.smoothPurityIso`) built from `θ, φ` and `θ', φ'`. -/
noncomputable def smoothPullbackExchange (sq : IsPullback g f' f v)
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (θ : dualizingComplex Λ f ≅
      (twistShift Λ X d).obj (constantComplex Λ X))
    (φ : ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)).obj
          (dualizingComplex Λ f) ≅
      (rightDerivedUpperShriek Λ f).obj K)
    (θ' : dualizingComplex Λ f' ≅
      (twistShift Λ X' d).obj (constantComplex Λ X'))
    (φ' : ((derivedTensor (ModuleCat.{u + 1} Λ) X').obj
        ((L((f')^*[ModuleCat.{u + 1} Λ])).obj ((L((v)^*[ModuleCat.{u + 1} Λ])).obj K))).obj
          (dualizingComplex Λ f') ≅
      (rightDerivedUpperShriek Λ f').obj
        ((L((v)^*[ModuleCat.{u + 1} Λ])).obj K)) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).obj ((rightDerivedUpperShriek Λ f).obj K) ≅
      (rightDerivedUpperShriek Λ f').obj
        ((L((v)^*[ModuleCat.{u + 1} Λ])).obj K) :=
  (L((g)^*[ModuleCat.{u + 1} Λ])).mapIso (smoothPurityIso Λ f K θ φ).symm ≪≫
    leftDerivedUpperStarTwistShiftBaseChangeIso Λ d f sq.toCommSq K ≪≫
      smoothPurityIso Λ f' _ θ' φ'

omit [IsSeparated f] [SmoothOfRelativeDimension d f] in
/-- **Smooth base-change coherence.** For a cartesian square `g ≫ f = f' ≫ v` with `f` smooth
of relative dimension `d`, the pullback of the purity isomorphism
is the purity isomorphism of the base change: the square

```
Lg^* Lf^* K(d)[2d] ──Lg^* γ_{f,K}──▶ Lg^* Rf^! K
        │ ≅                              │ Ex^{!,sm}_{f,v,K}
        ▼                                ▼
Lf'^* Lv^* K(d)[2d] ──γ_{f',Lv^*K}──▶ Rf'^! Lv^* K
```

commutes. -/
theorem leftDerivedUpperStar_map_comp_smoothPullbackExchange_hom (sq : IsPullback g f' f v)
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (θ : dualizingComplex Λ f ≅
      (twistShift Λ X d).obj (constantComplex Λ X))
    (φ : ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)).obj
          (dualizingComplex Λ f) ≅
      (rightDerivedUpperShriek Λ f).obj K)
    (θ' : dualizingComplex Λ f' ≅
      (twistShift Λ X' d).obj (constantComplex Λ X'))
    (φ' : ((derivedTensor (ModuleCat.{u + 1} Λ) X').obj
        ((L((f')^*[ModuleCat.{u + 1} Λ])).obj ((L((v)^*[ModuleCat.{u + 1} Λ])).obj K))).obj
          (dualizingComplex Λ f') ≅
      (rightDerivedUpperShriek Λ f').obj
        ((L((v)^*[ModuleCat.{u + 1} Λ])).obj K)) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map (smoothPurityIso Λ f K θ φ).hom ≫
        (smoothPullbackExchange Λ f sq K θ φ θ' φ').hom =
      (leftDerivedUpperStarTwistShiftBaseChangeIso Λ d f sq.toCommSq K).hom ≫
        (smoothPurityIso Λ f' _ θ' φ').hom := by
  simp [smoothPullbackExchange, ← Functor.map_comp_assoc]

end BaseChange

end Etale

end AlgebraicGeometry
