/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocalizingBaseChange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenLowerShriekLocalizing
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperNoetherianBase
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProjectionFormulaPadicAlgCl
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProjectionFormulaPadicIntegers
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperPadicSubfield
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperAmbientIntegral
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperShriekLocalizingEllAdic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerStarEllAdicReduction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Tactic.ExactModProofs

/-!
# Inputs from other subsections for the projection formula on `Loc(Dbc)`

The projection formula and proper base change on the localizing categories `Loc(Dbc(-, Λ))`
for the `ℓ`-adic coefficient rings `Λ = 𝒪̲_E, E̲, ℚ̲̄_ℓ` rest on the following statements,
stated here for the module objects over `Λ_X` of
`WeilConjectures.SixFunctors.ProEtale.ModuleObject`. Each theorem states one result for one
coefficient ring. Tensor preservation follows from
`AlgebraicGeometry.ProEtale.CondensedRing.isMonoidal_boundedConstructible`. Open direct image
for a finite extension field follows from the integral open-immersion case by coefficient change.
The proper direct image maps `Loc(Dbc)` into `Loc(Dbc)` and preserves direct sums there by
`properLowerStarHypotheses_padicIntegersRingObj`,
`properLowerStarHypotheses_continuousMapRingObj` and `properLowerStarHypotheses_padicAlgClRingObj`
(`localizingBoundedConstructible_rightDerivedLowerStar_of_properLowerStarHypotheses`).

* `⊗ᴸ` preserves bounded constructible complexes;
* proper direct image, proper base change and the projection formula on `Dbc(-, Λ)`;
* the proper direct image maps `Loc(Dbc(X, Λ))` into `Loc(Dbc(Y, Λ))` and preserves direct sums
  there (and so does the extension by zero along an open immersion);
* proper base change on the localizing categories;
* the direct image along a quasi-compact open immersion preserves `Dbc(-, Λ)`.

## The setting

As for the bounded constructible six functors
(`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible`), all schemes
are separated and of finite type over a field `k` of characteristic `p > 0` with `p ≠ ℓ`
, and the functors are those of the underlying morphisms of
schemes. The coefficient rings are the condensed rings `𝒪̲_E = Profinite.padicIntegersRingObj ℓ E`
(for a finite extension `E ⊆ ℚ̄_ℓ` of `ℚ_ℓ`), `E̲ = Profinite.continuousMapRingObj E` (for a finite
subextension `E` of `ℚ̄_ℓ / ℚ_ℓ`, `E : PadicAlgCl.FiniteIntermediateField ℓ`) and
`ℚ̲̄_ℓ = Profinite.padicAlgClRingObj ℓ`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

set_option hygiene false in
/-- The derived category `D(X_proét, Λ) = D(Mod_{Λ_X})` of module objects over `Λ_X`. -/
local notation "𝔻[" Λ "](" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

/-- If `Rp_*` has the properties `ProperLowerStarHypotheses` (it maps `Dᵇc(Z)⟦Λ⟧` into `Dᵇc(Y)⟦Λ⟧`,
and its restriction to `Loc(Dᵇc(Z)⟦Λ⟧)` preserves direct sums), then `Rp_*` maps `Loc(Dᵇc(Z)⟦Λ⟧)`
into `Loc(Dᵇc(Y)⟦Λ⟧)` and preserves direct sums on `Loc(Dᵇc(Z)⟦Λ⟧)`. -/
theorem localizingBoundedConstructible_rightDerivedLowerStar_of_properLowerStarHypotheses
    {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    {Z Y : Scheme.{u}} {p : Z ⟶ Y} (hp : ProperLowerStarHypotheses Λ p) :
    (∀ M, localizingBoundedConstructible Λ Z M →
      localizingBoundedConstructible Λ Y ((R((p)_*⟦Λ⟧)).obj M)) ∧
    (R((p)_*⟦Λ⟧)).PreservesCoproductsOn.{u + 1} (localizingBoundedConstructible Λ Z) := by
  let P := localizingBoundedConstructible Λ Z
  have hsum : (R((p)_*⟦Λ⟧)).PreservesCoproductsOn.{u + 1} P := by
    intro J K c hc hK
    let A : Discrete J ⥤ P.FullSubcategory := P.lift K hK
    let cA : Cocone A :=
      { pt := ⟨c.pt, P.prop_of_isColimit hc hK⟩
        ι :=
          { app := fun j ↦ ObjectProperty.homMk (c.ι.app j)
            naturality := fun i j f ↦ by
              apply ObjectProperty.hom_ext
              exact c.ι.naturality f } }
    have hcA' : IsColimit (P.ι.mapCocone cA) :=
      hc.ofIsoColimit (Cocone.ext (Iso.refl _) (fun j ↦ by simp [A, cA]))
    have hcA : IsColimit cA := isColimitOfReflects P.ι hcA'
    have := hp.2 J
    exact ⟨(isColimitOfPreserves (P.ι ⋙ R((p)_*⟦Λ⟧)) hcA).ofIsoColimit
      (Cocone.ext (Iso.refl _) (fun j ↦ by simp [A, cA]))⟩
  exact ⟨fun M hM ↦ ObjectProperty.localizingClosure_map (boundedConstructible
      (condensedRingObj Λ Z)) (boundedConstructible (condensedRingObj Λ Y)) R((p)_*⟦Λ⟧) hsum
      (fun K hK ↦ le_localizingBoundedConstructible Λ Y _ (hp.1 K hK)) hM, hsum⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
  [IsSeparated X'.hom] [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]

include ℓ k

/-! ### The integral coefficient ring `𝒪̲_E` -/

section Integers

variable (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

omit [Fact (ringChar k).Prime] [IsSeparated X.hom] [Fact (ringChar k ≠ ℓ)] in
/-- `⊗ᴸ` preserves bounded constructible complexes, for `Λ = 𝒪̲_E`. -/
theorem boundedConstructible_tensor_padicIntegersRingObj
    {K L : 𝔻[Profinite.padicIntegersRingObj.{u} ℓ E](X.left)}
    (hK : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) K)
    (hL : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) L) :
    boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left)
      (K ⊗ L) :=
  ObjectProperty.prop_tensor hK hL

/-- Proper direct image, base change and projection formula for `𝒪_E`: for `p : X ⟶ Y` proper,
`Rp_*` maps `Dbc(X, 𝒪_E)` into `Dbc(Y, 𝒪_E)`, and the proper base change and projection formula maps
are isomorphisms on `Dbc`. -/
theorem properDirectImage_baseChange_projectionFormula_padicIntegersRingObj (p : X ⟶ Y)
    [IsProper p.left] :
    (∀ K : 𝔻[Profinite.padicIntegersRingObj.{u} ℓ E](X.left),
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) K →
        boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y.left)
          ((R((p.left)_*⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K)) ∧
    (∀ {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' p' p g)
      (K : 𝔻[Profinite.padicIntegersRingObj.{u} ℓ E](X.left)),
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) K →
        IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E)
          ((Over.forget _).map_commSq sq.toCommSq)).app K)) ∧
    (∀ (K : 𝔻[Profinite.padicIntegersRingObj.{u} ℓ E](X.left))
      (M : 𝔻[Profinite.padicIntegersRingObj.{u} ℓ E](Y.left)),
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) K →
        boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y.left) M →
          IsIso (((projectionMap (Profinite.padicIntegersRingObj ℓ E) p.left).app K).app M)) :=
  ⟨fun K hK ↦ PadicIntegersRingObj.boundedConstructible_rightDerivedLowerStar_obj ℓ E p ⟨K, hK⟩,
    fun sq K hK ↦ isIso_baseChangeMap_app_padicIntegers_of_isProper ℓ E sq
      ((Over.forget _).map_commSq sq.toCommSq) rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl K hK,
    fun K M hK hM ↦
      isIso_projectionMap_padicIntegersRingObj_of_boundedConstructible ℓ E p K M hK hM⟩

omit [Fact (ringChar k).Prime] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] in
/-- Integral proper direct image on the localizing categories: for `p : X ⟶ Y` proper, `Rp_*` maps
`Loc(Dbc(X, 𝒪_E))` into `Loc(Dbc(Y, 𝒪_E))` and preserves direct sums there. -/
theorem localizingBoundedConstructible_rightDerivedLowerStar_padicIntegersRingObj (p : X ⟶ Y)
    [IsProper p.left] :
    (∀ M, localizingBoundedConstructible (Profinite.padicIntegersRingObj ℓ E) X.left M →
      localizingBoundedConstructible (Profinite.padicIntegersRingObj ℓ E) Y.left
        ((R((p.left)_*⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj M)) ∧
    (R((p.left)_*⟦Profinite.padicIntegersRingObj ℓ E⟧)).PreservesCoproductsOn.{u + 1}
      (localizingBoundedConstructible (Profinite.padicIntegersRingObj ℓ E) X.left) :=
  have := isNoetherian_of_locallyOfFiniteType Y.hom
  localizingBoundedConstructible_rightDerivedLowerStar_of_properLowerStarHypotheses
    (properLowerStarHypotheses_padicIntegersRingObj ℓ E Y.hom p.left)

omit [Fact (ringChar k).Prime] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom] in
/-- Extending proper base change from `Dctf` to the localizing closure, for `Λ = 𝒪̲_E` (for which
`Dctf = Dbc`): for a cartesian square `g' ≫ p = p' ≫ g` with `p` proper, if the base change map
`g^*Rp_*K ⟶ Rp'_*g'^*K` is an isomorphism on `Dbc(X, 𝒪_E)`, then it is an isomorphism on
`Loc(Dbc(X, 𝒪_E))`. -/
theorem isIso_baseChangeMap_of_localizing_padicIntegersRingObj {p : X ⟶ Y} {g : Y' ⟶ Y}
    {p' : X' ⟶ Y'} {g' : X' ⟶ X} [IsProper p.left] (sq : IsPullback g' p' p g)
    (h : ∀ K, boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left)
      K → IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E)
        ((Over.forget _).map_commSq sq.toCommSq)).app K))
    {K : 𝔻[Profinite.padicIntegersRingObj.{u} ℓ E](X.left)}
    (hK : localizingBoundedConstructible (Profinite.padicIntegersRingObj ℓ E) X.left K) :
    IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E)
      ((Over.forget _).map_commSq sq.toCommSq)).app K) := by
  have : IsProper p'.left :=
    MorphismProperty.of_isPullback (P := @IsProper) (sq.map (Over.forget _)) ‹IsProper p.left›
  have h₁ := (localizingBoundedConstructible_rightDerivedLowerStar_padicIntegersRingObj ℓ E p).2
  have h₂ := (localizingBoundedConstructible_rightDerivedLowerStar_padicIntegersRingObj ℓ E p').2
  exact isIso_baseChangeMap_of_localizingBoundedConstructible
    (Profinite.padicIntegersRingObj ℓ E) ((Over.forget _).map_commSq sq.toCommSq) h₁ h₂
    (fun K hK ↦ boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ g'.left K hK) h hK

omit [Fact (ringChar k).Prime] in
/-- Direct image along an open immersion, for `Λ = 𝒪̲_E`: for a quasi-compact open immersion
`j : U ⟶ X`, `Rj_*` maps `Dbc(U, 𝒪_E)` into `Dbc(X, 𝒪_E)`. -/
theorem boundedConstructible_rightDerivedLowerStar_openImmersion_padicIntegersRingObj
    (j : X ⟶ Y) [IsOpenImmersion j.left] [QuasiCompact j.left]
    {K : 𝔻[Profinite.padicIntegersRingObj.{u} ℓ E](X.left)}
    (hK : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) K) :
    boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y.left)
      ((R((j.left)_*⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K) :=
  PadicIntegersRingObj.boundedConstructible_rightDerivedLowerStar_obj ℓ E j ⟨K, hK⟩

end Integers


/-! ### The coefficient ring E̲ -/

section Field

variable (E : PadicAlgCl.FiniteIntermediateField ℓ)

set_option hygiene false in
/-- The condensed field `E̲`. -/
local notation "𝐄" => Profinite.continuousMapRingObj.{u} E

omit [Fact (ringChar k).Prime] [IsSeparated X.hom] [Fact (ringChar k ≠ ℓ)] in
/-- `⊗ᴸ` preserves bounded constructible complexes, for `Λ = E̲`. -/
theorem boundedConstructible_tensor_continuousMapRingObj
    {K L : 𝔻[𝐄](X.left)}
    (hK : boundedConstructible (condensedRingObj 𝐄 X.left) K)
    (hL : boundedConstructible (condensedRingObj 𝐄 X.left) L) :
    boundedConstructible (condensedRingObj 𝐄 X.left) (K ⊗ L) :=
  ObjectProperty.prop_tensor hK hL

omit [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [IsSeparated Y'.hom] in
/-- Proper direct image, base change and projection formula for `Λ = E̲`: for `p : X ⟶ Y` proper,
`Rp_*` maps `Dbc(X, Λ)` into `Dbc(Y, Λ)`, and the proper base change and projection formula maps are
isomorphisms on `Dbc`. -/
theorem properDirectImage_baseChange_projectionFormula_continuousMapRingObj (p : X ⟶ Y)
    [IsProper p.left] :
    (∀ K : 𝔻[𝐄](X.left), boundedConstructible (condensedRingObj 𝐄 X.left) K →
      boundedConstructible (condensedRingObj 𝐄 Y.left) ((R((p.left)_*⟦𝐄⟧)).obj K)) ∧
    (∀ {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' p' p g)
      (K : 𝔻[𝐄](X.left)), boundedConstructible (condensedRingObj 𝐄 X.left) K →
        IsIso ((baseChangeMap 𝐄 ((Over.forget _).map_commSq sq.toCommSq)).app K)) ∧
    (∀ (K : 𝔻[𝐄](X.left)) (M : 𝔻[𝐄](Y.left)), boundedConstructible (condensedRingObj 𝐄 X.left) K →
      boundedConstructible (condensedRingObj 𝐄 Y.left) M →
        IsIso (((projectionMap 𝐄 p.left).app K).app M)) := by
  refine ⟨fun K hK ↦ ?_, fun {g p' g'} sq K hK ↦ ?_, fun K M hK hM ↦ ?_⟩
  · exact ContinuousMapRingObj.boundedConstructible_rightDerivedLowerStar_obj ℓ E p ⟨K, hK⟩
  · have : IsNoetherian ((Over.forget (Spec (.of k))).obj Y) := isNoetherian_left Y
    have : IsNoetherian ((Over.forget (Spec (.of k))).obj Y') := isNoetherian_left Y'
    have : IsProper ((Over.forget (Spec (.of k))).map p) := ‹IsProper p.left›
    exact isIso_baseChangeMap_app_padicSubfield_of_isProper ℓ (Y := (Over.forget _).obj Y)
      (Y' := (Over.forget _).obj Y') Y.hom Y'.hom ((Over.forget _).map_commSq sq.toCommSq)
      (sq.map (Over.forget _)) E K hK
  · exact isIso_projectionMap_continuousMapRingObj_of_boundedConstructible ℓ E p K M hK hM

/-- Proper direct image and extension by zero, for `Λ = E̲` (for which `Dctf = Dbc`): for `p`
proper, `Rp_*` maps `Loc(Dbc(X, Λ))` into `Loc(Dbc(Y, Λ))` and preserves direct sums there; for `j`
an open immersion, `j_!` maps `Dbc(U, Λ)` into `Dbc(X, Λ)`, preserves direct sums, and maps
`Loc(Dbc(U, Λ))` into `Loc(Dbc(X, Λ))`. -/
theorem localizingBoundedConstructible_lowerStar_lowerShriek_continuousMapRingObj :
    (∀ (p : X ⟶ Y) [IsProper p.left],
      (∀ M, localizingBoundedConstructible 𝐄 X.left M →
        localizingBoundedConstructible 𝐄 Y.left ((R((p.left)_*⟦𝐄⟧)).obj M)) ∧
      (R((p.left)_*⟦𝐄⟧)).PreservesCoproductsOn.{u + 1}
        (localizingBoundedConstructible 𝐄 X.left)) ∧
    (∀ (j : X' ⟶ X) [IsOpenImmersion j.left],
      boundedConstructible (condensedRingObj 𝐄 X'.left) ≤
          (boundedConstructible (condensedRingObj 𝐄 X.left)).inverseImage D((j.left)_!open⟦𝐄⟧) ∧
        (∀ J : Type (u + 1), PreservesColimitsOfShape (Discrete J) D((j.left)_!open⟦𝐄⟧)) ∧
        localizingBoundedConstructible 𝐄 X'.left ≤
          (localizingBoundedConstructible 𝐄 X.left).inverseImage D((j.left)_!open⟦𝐄⟧)) :=
  ⟨fun p _ ↦
      have := isNoetherian_of_locallyOfFiniteType Y.hom
      localizingBoundedConstructible_rightDerivedLowerStar_of_properLowerStarHypotheses
        (properLowerStarHypotheses_continuousMapRingObj ℓ E Y.hom p.left),
    fun j _ ↦ localizingClosure_boundedConstructible_openImmersionLowerShriek 𝐄 ℓ j⟩

/-- Proper base change on the localizing categories, for `Λ = E̲` (for which `Dctf = Dbc`): for a
cartesian square `g' ≫ p = p' ≫ g` with `p` proper, the base change map
`g^*Rp_*K ⟶ Rp'_*g'^*K` is an isomorphism for every `K ∈ Loc(Dbc(X, Λ))`. -/
theorem isIso_baseChangeMap_of_localizing_continuousMapRingObj {p : X ⟶ Y} {g : Y' ⟶ Y}
    {p' : X' ⟶ Y'} {g' : X' ⟶ X} [IsProper p.left] (sq : IsPullback g' p' p g)
    {K : 𝔻[𝐄](X.left)} (hK : localizingBoundedConstructible 𝐄 X.left K) :
    IsIso ((baseChangeMap 𝐄 ((Over.forget _).map_commSq sq.toCommSq)).app K) := by
  have : IsProper p'.left :=
    MorphismProperty.of_isPullback (P := @IsProper) (sq.map (Over.forget _)) ‹IsProper p.left›
  have h₁ :=
    ((localizingBoundedConstructible_lowerStar_lowerShriek_continuousMapRingObj (X' := X) ℓ E).1
      p).2
  have h₂ :=
    ((localizingBoundedConstructible_lowerStar_lowerShriek_continuousMapRingObj (X' := X') ℓ E).1
      p').2
  exact isIso_baseChangeMap_of_localizingBoundedConstructible 𝐄
    ((Over.forget _).map_commSq sq.toCommSq) h₁ h₂
    (fun K hK ↦ boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ g'.left K hK)
    (fun K hK ↦ by
      have : IsNoetherian ((Over.forget (Spec (.of k))).obj Y) := isNoetherian_left Y
      have : IsNoetherian ((Over.forget (Spec (.of k))).obj Y') := isNoetherian_left Y'
      have : IsProper ((Over.forget (Spec (.of k))).map p) := ‹IsProper p.left›
      exact isIso_baseChangeMap_app_padicSubfield_of_isProper ℓ
        (Y := (Over.forget _).obj Y) (Y' := (Over.forget _).obj Y') Y.hom Y'.hom
        ((Over.forget _).map_commSq sq.toCommSq) (sq.map (Over.forget _)) E K hK) hK

omit [Fact (ringChar k).Prime] in
/-- Direct image along an open immersion, for `Λ = E̲`: for a quasi-compact open immersion
`j : U ⟶ X`, `Rj_*` maps `Dbc(U, Λ)` into `Dbc(X, Λ)`. -/
theorem boundedConstructible_rightDerivedLowerStar_openImmersion_continuousMapRingObj
    (j : X ⟶ Y) [IsOpenImmersion j.left] [QuasiCompact j.left]
    {K : 𝔻[𝐄](X.left)} (hK : boundedConstructible (condensedRingObj 𝐄 X.left) K) :
    boundedConstructible (condensedRingObj 𝐄 Y.left) ((R((j.left)_*⟦𝐄⟧)).obj K) := by
  have : IsNoetherian X.left := isNoetherian_of_locallyOfFiniteType X.hom
  have : QuasiSeparated j.left := inferInstance
  exact boundedConstructible_rightDerivedLowerStar_obj_continuousMapRingObj_of_padicIntegers
    ℓ j.left E (fun K₀ ↦
      boundedConstructible_rightDerivedLowerStar_openImmersion_padicIntegersRingObj
        ℓ E.1 j K₀.property) ⟨K, hK⟩

end Field

/-! ### The coefficient ring ℚ̲̄_ℓ -/

section AlgCl

set_option hygiene false in
/-- The condensed field `ℚ̲̄_ℓ`. -/
local notation "𝐐" => Profinite.padicAlgClRingObj.{u} ℓ

omit [Fact (ringChar k).Prime] [IsSeparated X.hom] [Fact (ringChar k ≠ ℓ)] in
/-- `⊗ᴸ` preserves bounded constructible complexes, for `Λ = ℚ̲̄_ℓ`. -/
theorem boundedConstructible_tensor_padicAlgClRingObj
    {K L : 𝔻[𝐐](X.left)}
    (hK : boundedConstructible (condensedRingObj 𝐐 X.left) K)
    (hL : boundedConstructible (condensedRingObj 𝐐 X.left) L) :
    boundedConstructible (condensedRingObj 𝐐 X.left) (K ⊗ L) :=
  ObjectProperty.prop_tensor hK hL

omit [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [IsSeparated Y'.hom] in
/-- Proper direct image, base change and projection formula for `Λ = ℚ̲̄_ℓ`: for `p : X ⟶ Y` proper,
`Rp_*` maps `Dbc(X, Λ)` into `Dbc(Y, Λ)`, and the proper base change and projection formula maps are
isomorphisms on `Dbc`. -/
theorem properDirectImage_baseChange_projectionFormula_padicAlgClRingObj (p : X ⟶ Y)
    [IsProper p.left] :
    (∀ K : 𝔻[𝐐](X.left), boundedConstructible (condensedRingObj 𝐐 X.left) K →
      boundedConstructible (condensedRingObj 𝐐 Y.left) ((R((p.left)_*⟦𝐐⟧)).obj K)) ∧
    (∀ {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' p' p g)
      (K : 𝔻[𝐐](X.left)), boundedConstructible (condensedRingObj 𝐐 X.left) K →
        IsIso ((baseChangeMap 𝐐 ((Over.forget _).map_commSq sq.toCommSq)).app K)) ∧
    (∀ (K : 𝔻[𝐐](X.left)) (M : 𝔻[𝐐](Y.left)), boundedConstructible (condensedRingObj 𝐐 X.left) K →
      boundedConstructible (condensedRingObj 𝐐 Y.left) M →
        IsIso (((projectionMap 𝐐 p.left).app K).app M)) :=
  ⟨fun K hK ↦ boundedConstructible_rightDerivedLowerStar_obj ℓ p ⟨K, hK⟩,
    fun sq K hK ↦ by
      have : IsNoetherian ((Over.forget (Spec (.of k))).obj Y) := isNoetherian_left Y
      have : IsNoetherian ((Over.forget (Spec (.of k))).obj Y') := isNoetherian_left Y'
      have : IsProper ((Over.forget (Spec (.of k))).map p) := ‹IsProper p.left›
      exact isIso_baseChangeMap_app_padicAlgCl_of_isProper ℓ (Y := (Over.forget _).obj Y)
        (Y' := (Over.forget _).obj Y') Y.hom Y'.hom ((Over.forget _).map_commSq sq.toCommSq)
        (sq.map (Over.forget _)) K hK,
    fun K M hK hM ↦ isIso_projectionMap_padicAlgClRingObj_of_integral ℓ p
      (fun E K M hK hM ↦ by
        exact_mod_proofs (properDirectImage_baseChange_projectionFormula_padicIntegersRingObj ℓ
          (X' := X) (Y' := Y) E.1 p).2.2 K M hK hM) K M hK hM⟩

/-- Proper direct image and extension by zero, for `Λ = ℚ̲̄_ℓ` (for which `Dctf = Dbc`): for `p`
proper, `Rp_*` maps `Loc(Dbc(X, Λ))` into `Loc(Dbc(Y, Λ))` and preserves direct sums there; for `j`
an open immersion, `j_!` maps `Dbc(U, Λ)` into `Dbc(X, Λ)`, preserves direct sums, and maps
`Loc(Dbc(U, Λ))` into `Loc(Dbc(X, Λ))`. -/
theorem localizingBoundedConstructible_lowerStar_lowerShriek_padicAlgClRingObj :
    (∀ (p : X ⟶ Y) [IsProper p.left],
      (∀ M, localizingBoundedConstructible 𝐐 X.left M →
        localizingBoundedConstructible 𝐐 Y.left ((R((p.left)_*⟦𝐐⟧)).obj M)) ∧
      (R((p.left)_*⟦𝐐⟧)).PreservesCoproductsOn.{u + 1}
        (localizingBoundedConstructible 𝐐 X.left)) ∧
    (∀ (j : X' ⟶ X) [IsOpenImmersion j.left],
      boundedConstructible (condensedRingObj 𝐐 X'.left) ≤
          (boundedConstructible (condensedRingObj 𝐐 X.left)).inverseImage D((j.left)_!open⟦𝐐⟧) ∧
        (∀ J : Type (u + 1), PreservesColimitsOfShape (Discrete J) D((j.left)_!open⟦𝐐⟧)) ∧
        localizingBoundedConstructible 𝐐 X'.left ≤
          (localizingBoundedConstructible 𝐐 X.left).inverseImage D((j.left)_!open⟦𝐐⟧)) :=
  ⟨fun p _ ↦
      have := isNoetherian_of_locallyOfFiniteType Y.hom
      localizingBoundedConstructible_rightDerivedLowerStar_of_properLowerStarHypotheses
        (properLowerStarHypotheses_padicAlgClRingObj ℓ Y.hom p.left),
    fun j _ ↦ localizingClosure_boundedConstructible_openImmersionLowerShriek 𝐐 ℓ j⟩

omit [Fact (ringChar k).Prime] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [IsSeparated Y.hom] [LocallyOfFiniteType X'.hom]
  [QuasiCompact X'.hom] [IsSeparated X'.hom] [IsSeparated Y'.hom] in
private theorem isIso_baseChangeMap_app_padicAlgCl_of_isProper_over
    {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X}
    [IsProper p.left] (sq : IsPullback g' p' p g)
    (K : 𝔻[𝐐](X.left)) (hK : boundedConstructible (condensedRingObj 𝐐 X.left) K) :
    IsIso ((baseChangeMap 𝐐 ((Over.forget _).map_commSq sq.toCommSq)).app K) := by
  have : IsNoetherian ((Over.forget (Spec (.of k))).obj Y) := isNoetherian_left Y
  have : IsNoetherian ((Over.forget (Spec (.of k))).obj Y') := isNoetherian_left Y'
  have : IsProper ((Over.forget (Spec (.of k))).map p) := ‹IsProper p.left›
  exact isIso_baseChangeMap_app_padicAlgCl_of_isProper ℓ
    (Y := (Over.forget _).obj Y) (Y' := (Over.forget _).obj Y') Y.hom Y'.hom
    ((Over.forget _).map_commSq sq.toCommSq) (sq.map (Over.forget _)) K hK

/-- Proper base change on the localizing categories, for `Λ = ℚ̲̄_ℓ` (for which `Dctf = Dbc`): for a
cartesian square `g' ≫ p = p' ≫ g` with `p` proper, the base change map `g^*Rp_*K ⟶ Rp'_*g'^*K` is
an isomorphism for every `K ∈ Loc(Dbc(X, Λ))`. -/
theorem isIso_baseChangeMap_of_localizing_padicAlgClRingObj {p : X ⟶ Y} {g : Y' ⟶ Y}
    {p' : X' ⟶ Y'} {g' : X' ⟶ X} [IsProper p.left] (sq : IsPullback g' p' p g)
    {K : 𝔻[𝐐](X.left)} (hK : localizingBoundedConstructible 𝐐 X.left K) :
    IsIso ((baseChangeMap 𝐐 ((Over.forget _).map_commSq sq.toCommSq)).app K) := by
  have : IsProper p'.left :=
    MorphismProperty.of_isPullback (P := @IsProper) (sq.map (Over.forget _)) ‹IsProper p.left›
  have h₁ :=
    ((localizingBoundedConstructible_lowerStar_lowerShriek_padicAlgClRingObj (X' := X) ℓ).1 p).2
  have h₂ :=
    ((localizingBoundedConstructible_lowerStar_lowerShriek_padicAlgClRingObj (X' := X') ℓ).1
      p').2
  exact isIso_baseChangeMap_of_localizingBoundedConstructible 𝐐
    ((Over.forget _).map_commSq sq.toCommSq) h₁ h₂
    (fun K hK ↦ boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ g'.left K hK)
    (isIso_baseChangeMap_app_padicAlgCl_of_isProper_over ℓ sq) hK

omit [Fact (ringChar k).Prime] in
/-- Direct image along an open immersion, for `Λ = ℚ̲̄_ℓ`: for a quasi-compact open immersion
`j : U ⟶ X`, `Rj_*` maps `Dbc(U, Λ)` into `Dbc(X, Λ)`. -/
theorem boundedConstructible_rightDerivedLowerStar_openImmersion_padicAlgClRingObj
    (j : X ⟶ Y) [IsOpenImmersion j.left] [QuasiCompact j.left]
    {K : 𝔻[𝐐](X.left)} (hK : boundedConstructible (condensedRingObj 𝐐 X.left) K) :
    boundedConstructible (condensedRingObj 𝐐 Y.left) ((R((j.left)_*⟦𝐐⟧)).obj K) :=
  boundedConstructible_rightDerivedLowerStar_obj ℓ j ⟨K, hK⟩

end AlgCl

end AlgebraicGeometry.ProEtale.CondensedRing
