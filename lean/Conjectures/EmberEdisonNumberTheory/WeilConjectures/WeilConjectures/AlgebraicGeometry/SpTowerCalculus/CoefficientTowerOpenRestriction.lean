/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryNatTrans
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.LowerShriek.Open.FullyFaithful

/-!
# Open restriction on strict varying-coefficient towers

For an open immersion `j : U ⟶ T`, we transport the derived adjunction `j_! ⊣ j^*` of the
recorded strict tower operations to the original tower coordinates, and record the basic
compatibilities of extension by zero and restriction.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.openAdjunction`: the adjunction `j_! ⊣ j^*`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_openAdjunction_unit`: its unit is an
  isomorphism, so that `j^* j_! ≅ 𝟭` (`openRestrictionExtensionIso`).
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.etalePullbackComp` and
  `AlgebraicGeometry.ProEtale.SpTowerCalculus.openExtensionComp`: compatibility with composition.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.openExtensionBaseChange`: base change of extension
  by zero along a pullback square of open immersions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.bijective_map_comp_openExtension_iff`: a pair
  `(H, ε)` represents `Hom(Rf_{!,•}(-), K)` on the extension by zero `e_! N` if and only if its
  restriction `(e^* H, restrictCounit ε)` represents it at `N`.

## Implementation details

The unit of the strict tower open adjunction is the termwise localization of the ordinary unit.
The ordinary unit is an isomorphism, since the system evaluations jointly reflect isomorphisms
and each evaluation of the ordinary unit is the unit of the finite open adjunction, for which
extension by zero is fully faithful.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Reuse the inherited coefficient-universe sheafification instead of small-site transport.
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures
open ZeroObject

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The ordinary system evaluations jointly reflect isomorphisms of strict systems. -/
theorem isIso_of_isIso_ev (b : SpTowerShriek.Base l E) {T : Scheme.{u}}
    {M N : SpTowerShriek.S l E T} (f : M ⟶ N)
    (h : ∀ n : ℕ, IsIso ((SpTowerShriek.ev l E T n).map f)) : IsIso f := by
  have hm : Mono f := by
    rw [← (ShortComplex.mk (0 : (0 : SpTowerShriek.S l E T) ⟶ M) f (by simp)).exact_iff_mono rfl,
      (b.calculus T).componentwise]
    intro n
    rw [ShortComplex.exact_iff_mono _ (by simp)]
    exact (h n).mono_of_iso
  have he : Epi f := by
    rw [← (ShortComplex.mk f (0 : N ⟶ (0 : SpTowerShriek.S l E T)) (by simp)).exact_iff_epi rfl,
      (b.calculus T).componentwise]
    intro n
    rw [ShortComplex.exact_iff_epi _ (by simp)]
    exact (h n).epi_of_iso
  exact isIso_of_mono_of_epi f

/-- The finite open extension by zero is fully faithful, so the unit of the finite open
adjunction is an isomorphism. -/
theorem isIso_finiteOpenAdjunction_unit (b : SpTowerShriek.Base l E) {U T : Scheme.{u}}
    (j : U ⟶ T) [IsOpenImmersion j] (n : ℕ) :
    IsIso (SpTowerShriek.finiteOpenAdjunction l E b j n).unit := by
  have : (sfIntrinsicExtensionByZero j (SpTowerShriek.R l E n)).Full := by
    dsimp only [sfIntrinsicExtensionByZero]
    infer_instance
  have : (sfIntrinsicExtensionByZero j (SpTowerShriek.R l E n)).Faithful := by
    dsimp only [sfIntrinsicExtensionByZero]
    infer_instance
  exact (SpTowerShriek.finiteOpenAdjunction l E b j n).unit_isIso_of_L_fully_faithful

/-- The ordinary unit of the strict open adjunction is an isomorphism. -/
theorem isIso_ordinaryAdjunction_unit (b : SpTowerShriek.Base l E) {U T : Scheme.{u}}
    {j : U ⟶ T} [IsOpenImmersion j] {g : SpTowerShriek.Geometry l E b j}
    (p : SpTowerShriek.Open l E b j g) : IsIso p.ordinaryAdjunction.unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  refine isIso_of_isIso_ev l E b _ fun n ↦ ?_
  have := isIso_finiteOpenAdjunction_unit l E b j n
  have : IsIso ((SpTowerShriek.ev l E U n).map (p.ordinaryAdjunction.unit.app M) ≫
      (p.ordinaryPullEvaluation n).hom.app (p.extension.obj M) ≫
      (proEtaleConstantRingPullback (SpTowerShriek.R l E n) j).map
        ((p.evaluation n).hom.app M)) := by
    rw [p.unit_evaluation n M]
    infer_instance
  exact IsIso.of_isIso_comp_right ((SpTowerShriek.ev l E U n).map (p.ordinaryAdjunction.unit.app M))
    ((p.ordinaryPullEvaluation n).hom.app (p.extension.obj M) ≫
      (proEtaleConstantRingPullback (SpTowerShriek.R l E n) j).map ((p.evaluation n).hom.app M))

variable (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  (q : Coordinates l E b)

/-- The adjunction `j_! ⊣ j^*` for an open immersion `j`, transported from the strict tower
open adjunction through the realization equivalences. -/
def openAdjunction {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] :
    openExtension l E b o q j ⊣ etalePullback l E b o q j :=
  ((realization l E b U (q.abelian U)).toAdjunction.comp (o.openOp j).derivedAdjunction).comp
    (realization l E b T (q.abelian T)).symm.toAdjunction

/-- The unit of the derived strict open adjunction is an isomorphism. -/
theorem isIso_open_derivedAdjunction_unit {U T : Scheme.{u}}
    {j : U ⟶ T} [IsOpenImmersion j] {g : SpTowerShriek.Geometry l E b j}
    (p : SpTowerShriek.Open l E b j g) (K : SpTowerShriek.D l E U) :
    IsIso (p.derivedAdjunction.unit.app K) := by
  have := isIso_ordinaryAdjunction_unit l E b p
  have : IsIso ((SpTowerShriek.deriveMap l E p.ordinaryAdjunction.unit).app K) :=
    Functor.isIso_mapDerivedCategoryNatTrans_app _ K fun _ ↦ inferInstance
  rw [p.unit_termwise]
  simp only [NatTrans.comp_app]
  infer_instance

/-- The unit `N ⟶ j^* j_! N` of the open adjunction is an isomorphism. -/
theorem isIso_openAdjunction_unit {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]
    (N : spDerivedCoefficientTowers l E U (q.abelian U)) :
    IsIso ((openAdjunction l E b o q j).unit.app N) := by
  have := isIso_open_derivedAdjunction_unit l E b (o.openOp j)
    ((realization l E b U (q.abelian U)).functor.obj N)
  simp only [openAdjunction, Adjunction.comp_unit_app]
  infer_instance

/-- Restriction to an open subscheme after extension by zero is the identity:
`j^* j_! ≅ 𝟭`, the inverse of the unit of the open adjunction. -/
def openRestrictionExtensionIso {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] :
    openExtension l E b o q j ⋙ etalePullback l E b o q j ≅ 𝟭 _ :=
  haveI := isIso_openAdjunction_unit l E b o q j
  haveI : IsIso (openAdjunction l E b o q j).unit := NatIso.isIso_of_isIso_app _
  (asIso (openAdjunction l E b o q j).unit).symm

/-- Restriction along a composite is the composite of restrictions, from the specified
pullback compositor and the realization counit. -/
def etalePullbackComp {W U T : Scheme.{u}} (a : W ⟶ U) (j : U ⟶ T) :
    etalePullback l E b o q (a ≫ j) ≅ etalePullback l E b o q j ⋙ etalePullback l E b o q a :=
  (composeTransport l E b q _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (o.comp a j) _)).symm

/-- Extension by zero along a composite of open immersions is the composite of extensions by
zero, from the canonical composition of strict open extensions. -/
def openExtensionComp {W U T : Scheme.{u}} (a : W ⟶ U) (j : U ⟶ T) [IsOpenImmersion a]
    [IsOpenImmersion j] :
    openExtension l E b o q a ⋙ openExtension l E b o q j ≅ openExtension l E b o q (a ≫ j) :=
  composeTransport l E b q _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (sequenceOpenComposition l E b o a j) _)

/-- Base change of extension by zero along a pullback square of open immersions
`h : U' ⟶ U`, `j' : U' ⟶ T'`, `j : U ⟶ T`, `g : T' ⟶ T`: `g^* j_! ≅ j'_! h^*`. -/
def openExtensionBaseChange (x : SpTowerShriek.OpenExchange l E b o)
    {U' U T' T : Scheme.{u}} (h : U' ⟶ U) (j' : U' ⟶ T') (j : U ⟶ T) (g : T' ⟶ T)
    [IsOpenImmersion j] [IsOpenImmersion j'] (sq : IsPullback h j' j g) :
    openExtension l E b o q j ⋙ etalePullback l E b o q g ≅
      etalePullback l E b o q h ⋙ openExtension l E b o q j' :=
  composeTransport l E b q _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (x.exchange h j' j g sq) _) ≪≫
    (composeTransport l E b q _ _).symm

section Representing

variable {T Z Y U : Scheme.{u}} (i : T ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ Y) [IsProper g]
  (e : U ⟶ T) [IsOpenImmersion e]

/-- The composition `Rf_{!,•} e_! ≅ R(f e)_{!,•}` for the compactification `(i, g)` and an open
immersion `e`, with the compactification `(e ≫ i, g)` of `(e ≫ i) ≫ g`. -/
def openExtensionCompactSupportIso :
    openExtension l E b o q e ⋙
        F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ : Compactification (i ≫ g)) ≅
      F l E b o q
        (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ : Compactification ((e ≫ i) ≫ g)) :=
  openComposition l E b o q e
    (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ : Compactification (i ≫ g))

/-- The restriction of a morphism `ε : Rf_{!,•} H ⟶ K` to the open subscheme `e : U ⟶ T`:
the composite `R(f e)_{!,•} e^* H ≅ Rf_{!,•} e_! e^* H ⟶ Rf_{!,•} H ⟶ K` of the open counit. -/
def restrictCounit {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    {H : spDerivedCoefficientTowers l E T (q.abelian T)}
    (ε : (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
      Compactification (i ≫ g))).obj H ⟶ K) :
    (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
      Compactification ((e ≫ i) ≫ g))).obj ((etalePullback l E b o q e).obj H) ⟶ K :=
  (openExtensionCompactSupportIso l E b o q i g e).inv.app _ ≫
    (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
      Compactification (i ≫ g))).map ((openAdjunction l E b o q e).counit.app H) ≫ ε

/-- A pair `(H, ε)` represents `Hom(Rf_{!,•}(-), K)` at the extension by zero `e_! N` if and
only if its restriction `(e^* H, restrictCounit ε)` represents `Hom(R(f e)_{!,•}(-), K)` at
`N`. -/
theorem bijective_map_comp_openExtension_iff
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    {H : spDerivedCoefficientTowers l E T (q.abelian T)}
    (ε : (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
      Compactification (i ≫ g))).obj H ⟶ K)
    (N : spDerivedCoefficientTowers l E U (q.abelian U)) :
    Function.Bijective (fun β : (openExtension l E b o q e).obj N ⟶ H ↦
        (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
          Compactification (i ≫ g))).map β ≫ ε) ↔
      Function.Bijective (fun α : N ⟶ (etalePullback l E b o q e).obj H ↦
        (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
          Compactification ((e ≫ i) ≫ g))).map α ≫ restrictCounit l E b o q i g e ε) := by
  have key : (fun α : N ⟶ (etalePullback l E b o q e).obj H ↦
      (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
        Compactification ((e ≫ i) ≫ g))).map α ≫ restrictCounit l E b o q i g e ε) =
      (fun γ ↦ (openExtensionCompactSupportIso l E b o q i g e).inv.app N ≫ γ) ∘
        (fun β : (openExtension l E b o q e).obj N ⟶ H ↦
          (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
            Compactification (i ≫ g))).map β ≫ ε) ∘
        ((openAdjunction l E b o q e).homEquiv N H).symm := by
    funext α
    dsimp only [Function.comp_apply, restrictCounit]
    rw [Adjunction.homEquiv_counit, Functor.map_comp_assoc]
    exact (openExtensionCompactSupportIso l E b o q i g e).inv.naturality_assoc α _
  have hι : Function.Bijective (fun γ : (F l E b o q
      (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ : Compactification (i ≫ g))).obj
        ((openExtension l E b o q e).obj N) ⟶ K ↦
      (openExtensionCompactSupportIso l E b o q i g e).inv.app N ≫ γ) :=
    ⟨fun _ _ hγ ↦ (cancel_epi _).1 hγ,
      fun γ ↦ ⟨(openExtensionCompactSupportIso l E b o q i g e).hom.app N ≫ γ, by simp⟩⟩
  rw [key]
  exact ((hι.of_comp_iff' _).trans
    (Function.Bijective.of_comp_iff _ (Equiv.bijective _))).symm

end Representing

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
