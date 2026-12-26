/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerClopen
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerCompactSupportComposition
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.EtaleLowerShriekCompactification

/-!
# The graph of a compactification of an étale morphism on towers

Let `e : X ⟶ Y` be étale with a compactification `c = (X ⟶[j] Z ⟶[p] Y)`, and let
`W = Z ×_Y X` with projections `q_Z : W ⟶ Z` and `q : W ⟶ X`. The graph
`σ = (j, 𝟙) : X ⟶ W` is an open and closed immersion (`Compactification.selfGraph`).
For the recorded operations `o` on strict varying-coefficient towers, this file constructs
the tower analogues of the ingredients of `AlgebraicGeometry.Etale.compactificationEtaleUnit`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerGraphIso`: the isomorphism
  `σ^* q^* ≅ σ^* q_Z^* j_!`, through `σ ≫ q = 𝟙`, the open unit of `j` and `σ ≫ q_Z = j`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerGraphMap`: the map `q^* K ⟶ q_Z^* j_! K`
  on bounded below towers, restricting to the graph and extending by zero.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerBaseChange`: the base change map
  `e^* p_* ⟶ q_* q_Z^*`, the mate of the pullback square.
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
  {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e] (c : Compactification e)

/-- The isomorphism `σ^* q^* ≅ σ^* q_Z^* j_!` of the graph `σ` of the open immersion `j` of a
compactification: both sides are identified with the identity, through `σ ≫ q = 𝟙`,
`σ ≫ q_Z = j` and the open unit of `j`. -/
def towerGraphIso :
    SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e)) ⋙
        SpTowerShriek.pull l E b (o.geometry c.selfGraph) ≅
      (SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))) ⋙
        SpTowerShriek.pull l E b (o.geometry c.selfGraph) :=
  pullCompOfEq l E b o c.selfGraph (pullback.snd c.g e) c.selfGraph_snd ≪≫
    pullIdIso l E b o X ≪≫ openDerivedUnitIso l E b o c.i ≪≫
    Functor.isoWhiskerLeft _
      (pullCompOfEq l E b o c.selfGraph (pullback.fst c.g e) c.selfGraph_fst).symm ≪≫
    (Functor.associator _ _ _).symm

variable {x : SpTowerShriek.OpenExchange l E b o} (hL : SpTowerShriek.Laws l E b o x)

/-- Restriction of a bounded below tower to the source of `q : Z ×_Y X ⟶ X`, as a bounded
below tower. -/
def graphPullPlus :
    (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E X)).plus.FullSubcategory ⥤
      (DerivedCategory.TStructure.t
        (C := SpTowerShriek.S l E (pullback c.g e))).plus.FullSubcategory :=
  ObjectProperty.lift _ (DerivedCategory.TStructure.t.plus.ι ⋙
      SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e)))
    fun K ↦ by
      obtain ⟨m, hm⟩ := K.property
      have : (DerivedCategory.TStructure.t.plus.ι.obj K).IsGE m := hm
      exact ⟨m, (o.geometry (pullback.snd c.g e)).pull.isGE_mapDerivedCategory_obj _ m⟩

/-- **The graph map.** The map `q^* K ⟶ q_Z^* j_! K` on bounded below towers `K` on `X`: the
projection onto the clopen graph `σ`, the extension by zero along `σ` of the graph isomorphism,
and the counit of `σ_! ⊣ σ^*`. -/
def towerGraphMap :
    DerivedCategory.TStructure.t.plus.ι ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e)) ⟶
      DerivedCategory.TStructure.t.plus.ι ⋙ SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) :=
  haveI := (preservesFiniteLimits_and_preservesFiniteColimits_push l E b o
    c.selfGraph hL).1
  haveI := (preservesFiniteLimits_and_preservesFiniteColimits_push l E b o
    c.selfGraph hL).2
  Functor.whiskerLeft (graphPullPlus l E b o e c)
      (clopenProjection l E b o c.selfGraph hL) ≫
    Functor.whiskerLeft DerivedCategory.TStructure.t.plus.ι
      (Functor.whiskerRight (towerGraphIso l E b o e c).hom
        (SpTowerShriek.openD l E b (o.openOp c.selfGraph))) ≫
    Functor.whiskerLeft DerivedCategory.TStructure.t.plus.ι
      (Functor.whiskerLeft (SpTowerShriek.openD l E b (o.openOp c.i) ⋙
          SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)))
        (o.openOp c.selfGraph).derivedAdjunction.counit)

/-- **The base change map** `e^* p_* ⟶ q_* q_Z^*` of the pullback square of `p` along `e`: the
mate of the pullback-square comparison under `p^* ⊣ p_*` and `q^* ⊣ q_*`. -/
def towerBaseChange :
    SpTowerShriek.push l E b (o.geometry c.g) ⋙ SpTowerShriek.pull l E b (o.geometry e) ⟶
      SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) ⋙
        SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) :=
  mateEquiv (SpTowerShriek.adjunction l E b (o.geometry c.g))
    (SpTowerShriek.adjunction l E b (o.geometry (pullback.snd c.g e)))
    (SpTowerShriek.square l E b o (pullback.fst c.g e) (pullback.snd c.g e) c.g e
      pullback.condition).hom

/-- The pre-unit `K ⟶ q_* q_Z^* j_! K` on bounded below towers: the unit of `q^* ⊣ q_*`
followed by the direct image of the graph map. -/
def towerPreUnit :
    DerivedCategory.TStructure.t.plus.ι ⟶
      DerivedCategory.TStructure.t.plus.ι ⋙ SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) ⋙
        SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) :=
  (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft DerivedCategory.TStructure.t.plus.ι
      (SpTowerShriek.adjunction l E b (o.geometry (pullback.snd c.g e))).unit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (towerGraphMap l E b o e c hL)
      (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)))

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
