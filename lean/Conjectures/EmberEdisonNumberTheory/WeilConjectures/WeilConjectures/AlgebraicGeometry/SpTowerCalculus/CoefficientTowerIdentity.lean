/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOpenRestriction

/-!
# Identities, isomorphisms and composition for strict tower operations

For the recorded operations `o` on strict varying-coefficient towers we derive formal
consequences of the specified composition comparisons and of the open adjunction.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.pullIdIso`: the inverse image along an identity is
  the identity, `(𝟙 T)^* ≅ 𝟭`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.pullEquivalence`: the inverse image along an
  isomorphism is an equivalence; extension by zero and direct image along an isomorphism `u` are
  the inverse image along `u⁻¹` (`openDIsoOfIso`, `pushIsoOfIso`), and extension by zero along
  an identity is the identity (`openDIdIso`).
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.pushCompIso`: `R(f ≫ g)_* ≅ Rg_* ∘ Rf_*`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isZero_of_isEmpty`: bounded below towers on the
  empty scheme are zero.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_of_isIso_pull_of_isIso_pull`: a morphism of
  bounded below towers is an isomorphism if its restrictions to an open subscheme and to a
  closed complement are.

## Implementation details

The open adjunction `(𝟙 T)_! ⊣ (𝟙 T)^*` has invertible unit, and `(𝟙 T)^* ∘ (𝟙 T)^* ≅ (𝟙 T)^*`
by the composition comparison. Whiskering the latter by `(𝟙 T)_!` gives `(𝟙 T)^* ≅ 𝟭`. Bounded
below towers on the empty scheme are zero by the localization triangle for the identity,
viewed both as an open and as a closed immersion.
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
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

/-- The specified composition comparison, with the composite rewritten along an equation. -/
def pullCompOfEq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (w : f ≫ g = h) :
    SpTowerShriek.pull l E b (o.geometry g) ⋙ SpTowerShriek.pull l E b (o.geometry f) ≅
      SpTowerShriek.pull l E b (o.geometry h) :=
  o.comp f g ≪≫ eqToIso (congrArg (fun k ↦ SpTowerShriek.pull l E b (o.geometry k)) w)

/-- The inverse image along the identity is the identity: `(𝟙 T)^* ≅ 𝟭`. -/
def pullIdIso (T : Scheme.{u}) :
    SpTowerShriek.pull l E b (o.geometry (𝟙 T)) ≅ 𝟭 _ :=
  let adj := (o.openOp (𝟙 T)).derivedAdjunction
  haveI : IsIso adj.unit := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact isIso_open_derivedAdjunction_unit l E b (o.openOp (𝟙 T))
  let η : 𝟭 _ ≅ SpTowerShriek.openD l E b (o.openOp (𝟙 T)) ⋙
      SpTowerShriek.pull l E b (o.geometry (𝟙 T)) := asIso adj.unit
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight η _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (pullCompOfEq l E b o (𝟙 T) (𝟙 T) (Category.id_comp _)) ≪≫ η.symm

/-- The inverse image along the identity reflects isomorphisms. -/
theorem isIso_of_isIso_pull_id {T : Scheme.{u}} {K L : SpTowerShriek.D l E T} (φ : K ⟶ L)
    (h : IsIso ((SpTowerShriek.pull l E b (o.geometry (𝟙 T))).map φ)) : IsIso φ :=
  (NatIso.isIso_map_iff (pullIdIso l E b o T) φ).1 h

/-- The counit of the open adjunction for the identity is an isomorphism. -/
theorem isIso_openId_counit {T : Scheme.{u}} (K : SpTowerShriek.D l E T) :
    IsIso ((o.openOp (𝟙 T)).derivedAdjunction.counit.app K) := by
  let adj := (o.openOp (𝟙 T)).derivedAdjunction
  have := isIso_open_derivedAdjunction_unit l E b (o.openOp (𝟙 T))
    ((SpTowerShriek.pull l E b (o.geometry (𝟙 T))).obj K)
  refine isIso_of_isIso_pull_id l E b o _ ?_
  have h := adj.right_triangle_components K
  have : IsIso (adj.unit.app ((SpTowerShriek.pull l E b (o.geometry (𝟙 T))).obj K) ≫
      (SpTowerShriek.pull l E b (o.geometry (𝟙 T))).map (adj.counit.app K)) := by
    rw [h]; exact IsIso.id _
  exact IsIso.of_isIso_comp_left (adj.unit.app _) _

/-- The inverse image along an isomorphism `u` is an equivalence, with inverse the inverse image
along `u⁻¹`. -/
def pullEquivalence {X Y : Scheme.{u}} (u : X ≅ Y) :
    SpTowerShriek.D l E Y ≌ SpTowerShriek.D l E X :=
  CategoryTheory.Equivalence.mk (SpTowerShriek.pull l E b (o.geometry u.hom))
    (SpTowerShriek.pull l E b (o.geometry u.inv))
    ((pullIdIso l E b o Y).symm ≪≫
      (pullCompOfEq l E b o u.inv u.hom u.inv_hom_id).symm)
    (pullCompOfEq l E b o u.hom u.inv u.hom_inv_id ≪≫ pullIdIso l E b o X)

/-- Extension by zero along an isomorphism `u` is the inverse image along `u⁻¹`. -/
def openDIsoOfIso {X Y : Scheme.{u}} (u : X ≅ Y) [IsOpenImmersion u.hom] :
    SpTowerShriek.openD l E b (o.openOp u.hom) ≅ SpTowerShriek.pull l E b (o.geometry u.inv) :=
  (o.openOp u.hom).derivedAdjunction.leftAdjointUniq (pullEquivalence l E b o u).symm.toAdjunction

/-- Extension by zero along the identity is the identity: `(𝟙 T)_! ≅ 𝟭`. -/
def openDIdIso (T : Scheme.{u}) : SpTowerShriek.openD l E b (o.openOp (𝟙 T)) ≅ 𝟭 _ :=
  openDIsoOfIso l E b o (Iso.refl T) ≪≫ pullIdIso l E b o T

/-- The direct image along an isomorphism `u` is the inverse image along `u⁻¹`. -/
def pushIsoOfIso {X Y : Scheme.{u}} (u : X ≅ Y) :
    SpTowerShriek.push l E b (o.geometry u.hom) ≅ SpTowerShriek.pull l E b (o.geometry u.inv) :=
  (SpTowerShriek.adjunction l E b (o.geometry u.hom)).rightAdjointUniq
    (pullEquivalence l E b o u).toAdjunction

/-- The direct image along a composite is the composite of the direct images:
`R(f ≫ g)_* ≅ Rg_* ∘ Rf_*`. -/
def pushCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SpTowerShriek.push l E b (o.geometry (f ≫ g)) ≅
      SpTowerShriek.push l E b (o.geometry f) ⋙ SpTowerShriek.push l E b (o.geometry g) :=
  (SpTowerShriek.adjunction l E b (o.geometry (f ≫ g))).rightAdjointUniq
    (((SpTowerShriek.adjunction l E b (o.geometry g)).comp
      (SpTowerShriek.adjunction l E b (o.geometry f))).ofNatIsoLeft (o.comp f g))

/-- The ordinary inverse image along the identity is the identity. -/
def ordinaryPullIdIso (T : Scheme.{u}) : (o.geometry (𝟙 T)).pull ≅ 𝟭 _ :=
  let adj := (o.openOp (𝟙 T)).ordinaryAdjunction
  haveI : IsIso adj.unit := isIso_ordinaryAdjunction_unit l E b (o.openOp (𝟙 T))
  let η : 𝟭 _ ≅ (o.openOp (𝟙 T)).extension ⋙ (o.geometry (𝟙 T)).pull := asIso adj.unit
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight η _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (o.ordinaryComp (𝟙 T) (𝟙 T) ≪≫
      eqToIso (congrArg (fun k ↦ (o.geometry k).pull) (Category.id_comp _))) ≪≫ η.symm

/-- The unit of the ordinary geometric adjunction for the identity is an isomorphism. -/
theorem isIso_ordinaryAdjunction_id_unit (T : Scheme.{u}) :
    IsIso (o.geometry (𝟙 T)).ordinaryAdjunction.unit := by
  have : (o.geometry (𝟙 T)).pull.IsEquivalence :=
    Functor.isEquivalence_of_iso (ordinaryPullIdIso l E b o T).symm
  exact (o.geometry (𝟙 T)).ordinaryAdjunction.unit_isIso_of_L_fully_faithful

/-- Bounded below towers on the empty scheme are zero. -/
theorem isZero_of_isEmpty {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) {T : Scheme.{u}} [IsEmpty T]
    (C : DerivedCategory.Plus (SpTowerShriek.S l E T)) : IsZero C.obj := by
  have hc : Set.range (𝟙 T : T ⟶ T) = (Set.range (𝟙 T : T ⟶ T))ᶜ :=
    Set.ext fun t ↦ isEmptyElim t
  obtain ⟨d⟩ := hL.localization (𝟙 T) (𝟙 T) hc
  have := d.closedLimits
  have := d.closedColimits
  obtain ⟨δ, hT, -⟩ := d.triangle C
  have := isIso_openId_counit l E b o C.obj
  have h₃ := Triangle.isZero₃_of_isIso₁ _ hT this
  have := isIso_ordinaryAdjunction_id_unit l E b o T
  have hu : IsIso ((SpTowerShriek.deriveMap l E (o.geometry (𝟙 T)).ordinaryAdjunction.unit).app
      C.obj) :=
    Functor.isIso_mapDerivedCategoryNatTrans_app _ C.obj fun _ ↦ inferInstance
  have h₂ : IsIso (Triangle.mk ((o.openOp (𝟙 T)).derivedAdjunction.counit.app C.obj)
      (((Functor.mapDerivedCategoryIdIso _).inv ≫
        SpTowerShriek.deriveMap l E (o.geometry (𝟙 T)).ordinaryAdjunction.unit ≫
        (Functor.mapDerivedCategoryCompIso (o.geometry (𝟙 T)).pull
          (o.geometry (𝟙 T)).push).inv).app C.obj) δ).mor₂ := by
    dsimp only [Triangle.mk_mor₂, NatTrans.comp_app]
    infer_instance
  exact h₃.of_iso (@asIso _ _ _ _ _ h₂)

/-- **Detection on an open subscheme and its closed complement.** Let `a : U ⟶ T` be a
quasi-compact open immersion and `i : Z ⟶ T` a closed immersion onto the complement. A
morphism of bounded below towers on `T` whose restrictions along `a` and along `i` are
isomorphisms is an isomorphism. -/
theorem isIso_of_isIso_pull_of_isIso_pull {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) {Z U T : Scheme.{u}} (i : Z ⟶ T) (a : U ⟶ T)
    [IsClosedImmersion i] [IsOpenImmersion a] [QuasiCompact a]
    (hc : Set.range a = (Set.range i)ᶜ) {A B : SpTowerShriek.D l E T}
    (hA : DerivedCategory.TStructure.t.plus A) (hB : DerivedCategory.TStructure.t.plus B)
    (φ : A ⟶ B) (ha : IsIso ((SpTowerShriek.pull l E b (o.geometry a)).map φ))
    (hi : IsIso ((SpTowerShriek.pull l E b (o.geometry i)).map φ)) : IsIso φ := by
  obtain ⟨C, ψ, δ, hT⟩ := distinguished_cocone_triangle φ
  have hC : DerivedCategory.TStructure.t.plus C :=
    DerivedCategory.TStructure.t.plus.ext_of_isTriangulatedClosed₃ _ hT hA hB
  obtain ⟨d⟩ := hL.localization i a hc
  have := d.closedLimits
  have := d.closedColimits
  obtain ⟨δ', hT', -⟩ := d.triangle ⟨C, hC⟩
  have hCa : IsZero ((SpTowerShriek.pull l E b (o.geometry a)).obj C) :=
    Triangle.isZero₃_of_isIso₁ _
      ((SpTowerShriek.pull l E b (o.geometry a)).map_distinguished _ hT) ha
  have hCi : IsZero ((SpTowerShriek.pull l E b (o.geometry i)).obj C) :=
    Triangle.isZero₃_of_isIso₁ _
      ((SpTowerShriek.pull l E b (o.geometry i)).map_distinguished _ hT) hi
  have hC0 : IsZero C :=
    Triangle.isZero₂_of_isZero₁₃ _ hT'
      ((SpTowerShriek.openD l E b (o.openOp a)).map_isZero hCa)
      ((o.geometry i).push.mapDerivedCategory.map_isZero hCi)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC0

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
