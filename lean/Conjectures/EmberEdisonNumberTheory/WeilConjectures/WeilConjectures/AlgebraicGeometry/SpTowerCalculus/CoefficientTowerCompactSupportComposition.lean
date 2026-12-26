/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerIdentity
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOrigin
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.CommonRefinement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.Comp
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.Refinement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersOpen
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SmoothPurity.CompactifiableOverField
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Devissage
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Composition of compact support on strict towers

For the recorded operations `o` on strict varying-coefficient towers, satisfying the
compact-support laws, we compare compact support along a composite with the composite of the
compact supports, on towers which are bounded below and have an étale origin at every level.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.swapIso`: for a cartesian square
  ```
  Z₁ --I'--> W
  |g₁        |G'
  v          v
  S  --i₂--> Z₂
  ```
  with `g₁`, `G'` proper and `I'`, `i₂` open immersions, `i₂! g₁* ≅ G'_* I'_!`.

## Implementation details

The comparison `i₂! g₁* N ⟶ G'_* I'_! N` is the transpose, under `i₂! ⊣ i₂^*`, of the inverse
of the compact-support exchange `i₂^* G'_* I'_! N ⟶ g₁* N`, which is invertible by the laws.
It is an isomorphism, since its restriction to `S` is the exchange, and its restriction to the
closed complement of `S` is a morphism between zero objects: both sides are compact supports
of towers on the empty scheme.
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

/-- Bounded below towers with an étale origin at every level. -/
def IsGood (T : Scheme.{u}) : ObjectProperty (SpTowerShriek.D l E T) :=
  fun K ↦ DerivedCategory.TStructure.t.plus K ∧
    ∀ n : ℕ, Nonempty (SpTowerShriek.Origin l E b T n K)

/-- Compact support along a compactification whose open immersion is an isomorphism is the
direct image. -/
def compactSupportIsoPushOfIsIso {X Y : Scheme.{u}} {f : X ⟶ Y} (e : Compactification f)
    [IsIso e.i] :
    SpTowerShriek.F l E b o e ≅ SpTowerShriek.push l E b (o.geometry f) :=
  haveI : IsOpenImmersion (asIso e.i).hom := e.isOpenImmersion
  Functor.isoWhiskerRight (openDIsoOfIso l E b o (asIso e.i)) _ ≪≫
    Functor.isoWhiskerRight (pushIsoOfIso l E b o (asIso e.i)).symm _ ≪≫
    (pushCompIso l E b o e.i e.g).symm ≪≫
    eqToIso (congrArg (fun k ↦ SpTowerShriek.push l E b (o.geometry k)) e.comm.symm)

section Swap

variable {Z₁ W S Z₂ : Scheme.{u}} (I' : Z₁ ⟶ W) (g₁ : Z₁ ⟶ S) (G' : W ⟶ Z₂) (i₂ : S ⟶ Z₂)
  [IsOpenImmersion I'] [IsProper g₁] [IsProper G'] [IsOpenImmersion i₂]
  (sq : IsPullback I' g₁ G' i₂)

/-- The compactification `(I', G')` of `g₁ ≫ i₂`. -/
def swapCompactification : Compactification (g₁ ≫ i₂) :=
  ⟨W, G', I', sq.w.symm, inferInstance, inferInstance⟩

/-- The base change of `swapCompactification` along `i₂` is a compactification of `g₁` whose
open immersion is an isomorphism, since the square is cartesian. -/
instance isIso_swapCompactification_ofIsPullback_i :
    IsIso ((swapCompactification I' g₁ G' i₂ sq).ofIsPullback
      (IsPullback.id_comp_of_mono g₁ i₂)).i := by
  have : ((swapCompactification I' g₁ G' i₂ sq).ofIsPullback
      (IsPullback.id_comp_of_mono g₁ i₂)).i = sq.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Compactification.ofIsPullback_i_fst, Category.id_comp]
      exact (IsPullback.isoPullback_hom_fst sq).symm
    · rw [Compactification.ofIsPullback_i_snd]
      exact (IsPullback.isoPullback_hom_snd sq).symm
  rw [this]
  infer_instance

/-- The compact-support exchange `i₂^* G'_* I'_! ⟶ g₁*`. -/
def swapExchange (x : SpTowerShriek.OpenExchange l E b o) :
    SpTowerShriek.F l E b o (swapCompactification I' g₁ G' i₂ sq) ⋙
        SpTowerShriek.pull l E b (o.geometry i₂) ⟶
      SpTowerShriek.push l E b (o.geometry g₁) :=
  SpTowerShriek.exchange l E b o x (IsPullback.id_comp_of_mono g₁ i₂)
      (swapCompactification I' g₁ G' i₂ sq) ≫
    (Functor.isoWhiskerRight (pullIdIso l E b o Z₁) _ ≪≫ Functor.leftUnitor _ ≪≫
      compactSupportIsoPushOfIsIso l E b o _).hom

variable [QuasiCompact i₂]

theorem isIso_swapExchange_app {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) {N : SpTowerShriek.D l E Z₁}
    (hN : IsGood l E b Z₁ N) : IsIso ((swapExchange l E b o I' g₁ G' i₂ sq x).app N) := by
  have := hL.exchange_iso (IsPullback.id_comp_of_mono g₁ i₂)
    (swapCompactification I' g₁ G' i₂ sq) ⟨N, hN.1⟩ (fun n ↦ (hN.2 n).some)
  dsimp only [swapExchange, NatTrans.comp_app]
  infer_instance

/-- The compact-support exchange, as an isomorphism on good towers. -/
def swapExchangeIso {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) :
    (IsGood l E b Z₁).ι ⋙ SpTowerShriek.F l E b o (swapCompactification I' g₁ G' i₂ sq) ⋙
        SpTowerShriek.pull l E b (o.geometry i₂) ≅
      (IsGood l E b Z₁).ι ⋙ SpTowerShriek.push l E b (o.geometry g₁) :=
  NatIso.ofComponents
    (fun N ↦ haveI := isIso_swapExchange_app l E b o I' g₁ G' i₂ sq hL N.property
      asIso ((swapExchange l E b o I' g₁ G' i₂ sq x).app N.obj))
    (fun f ↦ (swapExchange l E b o I' g₁ G' i₂ sq x).naturality f.hom)

/-- The comparison `i₂! g₁* N ⟶ G'_* I'_! N` on good towers: the transpose of the inverse
exchange. -/
def swapHom {x : SpTowerShriek.OpenExchange l E b o} (hL : SpTowerShriek.Laws l E b o x)
    (N : (IsGood l E b Z₁).FullSubcategory) :
    (SpTowerShriek.openD l E b (o.openOp i₂)).obj
        ((SpTowerShriek.push l E b (o.geometry g₁)).obj N.obj) ⟶
      (SpTowerShriek.F l E b o (swapCompactification I' g₁ G' i₂ sq)).obj N.obj :=
  ((o.openOp i₂).derivedAdjunction.homEquiv _ _).symm
    ((swapExchangeIso l E b o I' g₁ G' i₂ sq hL).inv.app N)

/-- The comparison `i₂! g₁* N ⟶ G'_* I'_! N` is an isomorphism on good towers. -/
theorem isIso_swapHom {Zc : Scheme.{u}} (k : Zc ⟶ Z₂) [IsClosedImmersion k]
    (hc : Set.range i₂ = (Set.range k)ᶜ) {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) (N : (IsGood l E b Z₁).FullSubcategory) :
    IsIso (swapHom l E b o I' g₁ G' i₂ sq hL N) := by
  let e := swapCompactification I' g₁ G' i₂ sq
  let P := SpTowerShriek.push l E b (o.geometry g₁)
  let adj := (o.openOp i₂).derivedAdjunction
  obtain ⟨m, hm⟩ := hL.bounded e ⟨N.obj, N.property.1⟩
  have hF : DerivedCategory.TStructure.t.plus ((SpTowerShriek.F l E b o e).obj N.obj) :=
    ⟨m, hm⟩
  have : ((SpTowerShriek.F l E b o e).obj ((IsGood l E b Z₁).ι.obj N)).IsGE m := hm
  have hP : DerivedCategory.TStructure.t.plus (P.obj N.obj) :=
    DerivedCategory.TStructure.t.plus.prop_of_iso
      ((swapExchangeIso l E b o I' g₁ G' i₂ sq hL).app N)
      ⟨m, (o.geometry i₂).pull.isGE_mapDerivedCategory_obj _ m⟩
  obtain ⟨m', hm'⟩ := hP
  have := hm'
  have hS : DerivedCategory.TStructure.t.plus
      ((SpTowerShriek.openD l E b (o.openOp i₂)).obj (P.obj N.obj)) :=
    ⟨m', (o.openOp i₂).extension.isGE_mapDerivedCategory_obj _ m'⟩
  refine isIso_of_isIso_pull_of_isIso_pull l E b o hL k i₂ hc hS hF _ ?_ ?_
  · have h1 : adj.homEquiv _ _ (swapHom l E b o I' g₁ G' i₂ sq hL N) =
        (swapExchangeIso l E b o I' g₁ G' i₂ sq hL).inv.app N :=
      Equiv.apply_symm_apply _ _
    rw [Adjunction.homEquiv_unit] at h1
    have := isIso_open_derivedAdjunction_unit l E b (o.openOp i₂) (P.obj N.obj)
    have : IsIso (adj.unit.app _ ≫ (SpTowerShriek.pull l E b (o.geometry i₂)).map
        (swapHom l E b o I' g₁ G' i₂ sq hL N)) := by
      rw [h1]
      infer_instance
    exact IsIso.of_isIso_comp_left (adj.unit.app _) _
  · have hdisj : Disjoint (Set.range i₂) (Set.range k) := by
      rw [hc]
      exact disjoint_compl_left
    have := Scheme.isEmpty_pullback i₂ k hdisj
    have hsrc : IsZero ((SpTowerShriek.pull l E b (o.geometry k)).obj
        ((SpTowerShriek.openD l E b (o.openOp i₂)).obj (P.obj N.obj))) := by
      refine IsZero.of_iso ?_ ((x.exchange (Limits.pullback.fst i₂ k)
        (Limits.pullback.snd i₂ k) i₂ k (IsPullback.of_hasPullback i₂ k)).app (P.obj N.obj))
      exact (SpTowerShriek.openD l E b (o.openOp _)).map_isZero (isZero_of_isEmpty l E b o hL
        ⟨(SpTowerShriek.pull l E b (o.geometry (Limits.pullback.fst i₂ k))).obj (P.obj N.obj),
          ⟨m', (o.geometry (Limits.pullback.fst i₂ k)).pull.isGE_mapDerivedCategory_obj _ m'⟩⟩)
    have hdisj' : Disjoint (Set.range (g₁ ≫ i₂)) (Set.range k) := by
      refine hdisj.mono_left ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨g₁ z, (Scheme.Hom.comp_apply g₁ i₂ z).symm⟩
    have := Scheme.isEmpty_pullback (g₁ ≫ i₂) k hdisj'
    have hiso := hL.exchange_iso (IsPullback.of_hasPullback (g₁ ≫ i₂) k) e ⟨N.obj, N.property.1⟩
      (fun n ↦ (N.property.2 n).some)
    obtain ⟨m'', hm''⟩ := N.property.1
    have : N.obj.IsGE m'' := hm''
    have htgt : IsZero ((SpTowerShriek.pull l E b (o.geometry k)).obj
        ((SpTowerShriek.F l E b o e).obj N.obj)) := by
      refine IsZero.of_iso (Y := (SpTowerShriek.F l E b o
        (e.ofIsPullback (IsPullback.of_hasPullback (g₁ ≫ i₂) k))).obj
          ((SpTowerShriek.pull l E b (o.geometry (Limits.pullback.fst (g₁ ≫ i₂) k))).obj N.obj))
        ?_ (@asIso _ _ _ _ _ hiso)
      exact (SpTowerShriek.F l E b o _).map_isZero (isZero_of_isEmpty l E b o hL
        ⟨(SpTowerShriek.pull l E b (o.geometry (Limits.pullback.fst (g₁ ≫ i₂) k))).obj N.obj,
          ⟨m'', (o.geometry (Limits.pullback.fst (g₁ ≫ i₂) k)).pull.isGE_mapDerivedCategory_obj
            _ m''⟩⟩)
    exact isIso_of_source_target_iso_zero _ hsrc.isoZero htgt.isoZero

/-- **Exchanging an open immersion and a proper morphism.** For a cartesian square
`I' ≫ G' = g₁ ≫ i₂` with `g₁`, `G'` proper and `I'`, `i₂` open immersions, `i₂` quasi-compact
with a closed complement, `i₂! g₁* ≅ G'_* I'_!` on good towers. -/
def swapIso {Zc : Scheme.{u}} (k : Zc ⟶ Z₂) [IsClosedImmersion k]
    (hc : Set.range i₂ = (Set.range k)ᶜ) {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) :
    (IsGood l E b Z₁).ι ⋙ SpTowerShriek.push l E b (o.geometry g₁) ⋙
        SpTowerShriek.openD l E b (o.openOp i₂) ≅
      (IsGood l E b Z₁).ι ⋙ SpTowerShriek.F l E b o (swapCompactification I' g₁ G' i₂ sq) :=
  NatIso.ofComponents
    (fun N ↦ haveI := isIso_swapHom l E b o I' g₁ G' i₂ sq k hc hL N
      asIso (swapHom l E b o I' g₁ G' i₂ sq hL N))
    (fun {N N'} f ↦ by
      dsimp only [asIso_hom, swapHom, Functor.comp_map]
      erw [← Adjunction.homEquiv_naturality_left_symm,
        ← Adjunction.homEquiv_naturality_right_symm]
      exact congrArg _ ((swapExchangeIso l E b o I' g₁ G' i₂ sq hL).inv.naturality f))

end Swap

/-- Good towers are closed under isomorphisms. -/
theorem IsGood.of_iso {T : Scheme.{u}} {K K' : SpTowerShriek.D l E T} (e : K ≅ K')
    (h : IsGood l E b T K) : IsGood l E b T K' :=
  ⟨DerivedCategory.TStructure.t.plus.prop_of_iso e h.1, fun n ↦
    ⟨{ level := (h.2 n).some.level
       realization := (h.2 n).some.realization ≪≫ (SpTowerShriek.Ev l E T n).mapIso e
       witness := (h.2 n).some.witness }⟩⟩

/-- The direct image along the identity is the identity. -/
def pushIdIso (X : Scheme.{u}) : SpTowerShriek.push l E b (o.geometry (𝟙 X)) ≅ 𝟭 _ :=
  pushIsoOfIso l E b o (Iso.refl X) ≪≫ pullIdIso l E b o X

/-- **Independence of the compactification.** Compact supports along two compactifications
`c`, `d` of `f` related by a refinement `c ⟶ d` whose square over `X` is cartesian agree on good
towers. -/
theorem nonempty_refinementIso {X Y : Scheme.{u}} {f : X ⟶ Y} {c d : Compactification f}
    (r : c.Refinement d) (hr : IsPullback c.i (𝟙 X) r.hom d.i) [QuasiCompact d.i]
    {x : SpTowerShriek.OpenExchange l E b o} (hL : SpTowerShriek.Laws l E b o x) :
    Nonempty ((IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o c ≅
      (IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o d) := by
  obtain ⟨Zc, k, _, hk⟩ := exists_isClosedImmersion_range_eq_compl d.i
  have hc : Set.range d.i = (Set.range k)ᶜ := by rw [hk, compl_compl]
  let σ := swapIso l E b o c.i (𝟙 X) r.hom d.i hr k hc hL
  let τ : SpTowerShriek.push l E b (o.geometry c.g) ≅
      SpTowerShriek.push l E b (o.geometry r.hom) ⋙ SpTowerShriek.push l E b (o.geometry d.g) :=
    eqToIso (congrArg (fun h ↦ SpTowerShriek.push l E b (o.geometry h)) r.hom_g.symm) ≪≫
      pushCompIso l E b o r.hom d.g
  let A : (IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o c ≅
      ((IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o
        (swapCompactification c.i (𝟙 X) r.hom d.i hr)) ⋙
        SpTowerShriek.push l E b (o.geometry d.g) :=
    Functor.isoWhiskerLeft ((IsGood l E b X).ι ⋙ SpTowerShriek.openD l E b (o.openOp c.i)) τ
  let B : ((IsGood l E b X).ι ⋙ SpTowerShriek.push l E b (o.geometry (𝟙 X)) ⋙
        SpTowerShriek.openD l E b (o.openOp d.i)) ≅
      (IsGood l E b X).ι ⋙ SpTowerShriek.openD l E b (o.openOp d.i) :=
    Functor.isoWhiskerLeft (IsGood l E b X).ι
      (Functor.isoWhiskerRight (pushIdIso l E b o X) _ ≪≫ Functor.leftUnitor _)
  exact ⟨A ≪≫ Functor.isoWhiskerRight (σ.symm ≪≫ B) _⟩

/-- The realization of a constructible tower is good. -/
theorem isGood_realization (q : Coordinates l E b) {T : Scheme.{u}}
    {M : spDerivedCoefficientTowers l E T (q.abelian T)}
    (hM : spConstructibleTorTowers l E T (q.abelian T) M) :
    IsGood l E b T ((realization l E b T (q.abelian T)).functor.obj M) :=
  ⟨exists_isGE_realization l E b q hM, nonempty_origin_realization l E b q hM⟩

/-- **Composition of compact support on constructible towers.** For separated morphisms
`f₁ : X ⟶ S` and `f₂ : S ⟶ Y` of finite type between separated schemes of finite type over a
field `k`, and compactifications `c₁`, `c₂` and `c` of `f₁`, `f₂` and `f = f₁ ≫ f₂`, there is a
natural isomorphism `Rf_{!,•} ≅ Rf_{2!,•} ∘ Rf_{1!,•}` on constructible towers on `X`. -/
theorem nonempty_compactSupport_comp_iso (k : Type u) [Field k]
    (x : SpTowerShriek.OpenExchange l E b o)
    (hL : SpTowerShriek.Laws l E b o x) (q : Coordinates l E b) {X S Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f₁ : X ⟶ S) [f₁.IsOver (Spec (.of k))] [IsSeparated f₁] [LocallyOfFiniteType f₁]
    [QuasiCompact f₁] (f₂ : S ⟶ Y) [f₂.IsOver (Spec (.of k))] [IsSeparated f₂]
    [LocallyOfFiniteType f₂] [QuasiCompact f₂] {f : X ⟶ Y} (hf : f₁ ≫ f₂ = f)
    (c₁ : Compactification f₁) (c₂ : Compactification f₂) (c : Compactification f) :
    Nonempty (inclusion l E b q X ⋙ F l E b o q c ≅
      inclusion l E b q X ⋙ F l E b o q c₁ ⋙ F l E b o q c₂) := by
  subst hf
  have : QuasiCompact c₁.i := c₁.quasiCompact_openImmersion inferInstance
  have : QuasiCompact c₂.i := c₂.quasiCompact_openImmersion inferInstance
  have : QuasiCompact c.i := c.quasiCompact_openImmersion inferInstance
  -- A dense compactification `e` of `c₁.Z ⟶ S ⟶ c₂.Z`, whose square over `S` is cartesian.
  let : c₁.Z.Over (Spec (.of k)) := ⟨c₁.g ≫ S ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (c₁.Z ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (c₁.g ≫ _))
  have : QuasiCompact (c₁.Z ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact (c₁.g ≫ _))
  let : c₂.Z.Over (Spec (.of k)) := ⟨c₂.g ≫ Y ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (c₂.Z ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (c₂.g ≫ _))
  have : QuasiCompact (c₂.Z ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact (c₂.g ≫ _))
  have := hasCompactification_of_finiteType_over_field k c₁.Z c₂.Z (c₁.g ≫ c₂.i)
  let e₀ := HasCompactification.compactification (c₁.g ≫ c₂.i)
  let e := Compactification.inf e₀ e₀
  have : IsSchemeTheoreticallyDominant e.i :=
    Compactification.isSchemeTheoreticallyDominant_inf_i _ _
  have : QuasiCompact e.i := e.quasiCompact_openImmersion inferInstance
  have sq : IsPullback e.i c₁.g e.g c₂.i :=
    (Compactification.isPullback_of_isProper_of_isSchemeTheoreticallyDominant e).flip
  obtain ⟨Zc, κ, _, hκ⟩ := exists_isClosedImmersion_range_eq_compl c₂.i
  have hc : Set.range c₂.i = (Set.range κ)ᶜ := by rw [hκ, compl_compl]
  let σ := swapIso l E b o e.i c₁.g e.g c₂.i sq κ hc hL
  -- The composite compactification `c'` of `f₁ ≫ f₂`.
  let c' : Compactification (f₁ ≫ f₂) :=
    ⟨e.Z, e.g ≫ c₂.g, c₁.i ≫ e.i, by
      rw [Category.assoc, ← Category.assoc e.i, ← e.comm, Category.assoc, ← c₂.comm,
        ← Category.assoc, ← c₁.comm], inferInstance, inferInstance⟩
  have : QuasiCompact c'.i := c'.quasiCompact_openImmersion inferInstance
  obtain ⟨ρ₁⟩ := nonempty_refinementIso l E b o (Compactification.infFst c' c)
    (Compactification.isPullback_infFst c' c) hL
  obtain ⟨ρ₂⟩ := nonempty_refinementIso l E b o (Compactification.infSnd c' c)
    (Compactification.isPullback_infSnd c' c) hL
  -- The realizations of constructible towers, and their extensions by zero, are good.
  let Φ : C l E b q X ⥤ (IsGood l E b X).FullSubcategory :=
    ObjectProperty.lift _ (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor)
      fun M ↦ isGood_realization l E b q M.property
  let Φ₁ : C l E b q X ⥤ (IsGood l E b c₁.Z).FullSubcategory :=
    ObjectProperty.lift _ (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
        SpTowerShriek.openD l E b (o.openOp c₁.i))
      fun M ↦ IsGood.of_iso l E b
        ((realization l E b c₁.Z (q.abelian c₁.Z)).counitIso.app _)
        (isGood_realization l E b q
          (spConstructibleTorTowers_openExtension l E b o q c₁.i M.property))
  let D₁ : (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor) ⋙
      SpTowerShriek.F l E b o c ≅
      (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor) ⋙
        SpTowerShriek.F l E b o c' :=
    Functor.isoWhiskerLeft Φ (ρ₂.symm ≪≫ ρ₁)
  let D₂ : (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor) ⋙
      SpTowerShriek.F l E b o c' ≅
      (Φ₁ ⋙ (IsGood l E b c₁.Z).ι ⋙ SpTowerShriek.openD l E b (o.openOp e.i) ⋙
        SpTowerShriek.push l E b (o.geometry e.g)) ⋙
        SpTowerShriek.push l E b (o.geometry c₂.g) :=
    Functor.isoWhiskerLeft (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor)
      (Functor.isoWhiskerRight (sequenceOpenComposition l E b o c₁.i e.i).symm _ ≪≫
        Functor.isoWhiskerLeft _ (pushCompIso l E b o e.g c₂.g))
  let D₃ : (Φ₁ ⋙ (IsGood l E b c₁.Z).ι ⋙ SpTowerShriek.openD l E b (o.openOp e.i) ⋙
        SpTowerShriek.push l E b (o.geometry e.g)) ⋙
        SpTowerShriek.push l E b (o.geometry c₂.g) ≅
      (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor) ⋙
        SpTowerShriek.F l E b o c₁ ⋙ SpTowerShriek.F l E b o c₂ :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft Φ₁ σ.symm) _
  exact ⟨Functor.isoWhiskerRight (D₁ ≪≫ D₂ ≪≫ D₃) (realization l E b Y (q.abelian Y)).inverse ≪≫
    (Functor.isoWhiskerLeft (inclusion l E b q X)
      (composeTransport l E b q (SpTowerShriek.F l E b o c₁) (SpTowerShriek.F l E b o c₂))).symm⟩

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
