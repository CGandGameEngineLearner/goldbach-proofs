/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerEtaleGraph
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerShriek.SmoothPurityStrictFiniteProperExchangeFace
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerGeometryAdjunctionEvaluation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ProperBaseChange.ExchangeMateCube
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.MateEqOfCounit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekBaseChange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Tactic.HEqCongr

/-!
# Levels of the tower base change map

Let `e : X ⟶ Y` be a morphism with a compactification `c = (X ⟶[j] Z ⟶[p] Y)`, and let
`q_Z : Z ×_Y X ⟶ Z`, `q : Z ×_Y X ⟶ X` be the projections. This file computes the level-`n`
evaluation of the tower base change map `e^* p_* ⟶ q_* q_Z^*`
(`AlgebraicGeometry.ProEtale.SpTowerCalculus.towerBaseChange`) as the constant-ring base change
map, and compares the latter with the pro-étale derived base change map in fixed-scalar
coordinates. By proper base change, the tower base change map is invertible on extensions by
zero `j_! K` of towers with an étale origin at every level.

## Main definitions and statements

* `CategoryTheory.mateEquiv_evaluation`: mates commute with evaluation functors, given
  comparisons of the left adjoints compatible with the squares and right-adjoint comparisons
  satisfying the counit equations.
* `AlgebraicGeometry.ProEtale.SpTowerShriek.comparisonFiniteCoordinates`: the fixed-scalar
  coordinates of the derived direct image, the mate of `comparisonFinitePull`, and
  `AlgebraicGeometry.ProEtale.SpTowerShriek.strictFiniteCoordinates`.
* `AlgebraicGeometry.ProEtale.SpTowerShriek.geometryCoordinates`: the level coordinates of the
  tower geometry adjunction.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerBaseChange_evaluation`: the level formula for
  `towerBaseChange`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_levelBaseChange_app_iff`: the constant-ring
  base change map on a realization is invertible if and only if the pro-étale derived base
  change map is.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_towerBaseChange_app`: `towerBaseChange` is
  invertible on `j_! K` for towers `K` bounded below with an étale origin at every level.

## Implementation details

The same derived categories of constant-ring modules occur with syntactically different
instances in the tower interface and in the fixed-scalar comparisons; the two are related by
the tactic `heq_congr`, which keeps the kernel from unfolding the derived categories.

The right-adjoint comparison of `ComparisonAdjunctionCoordinates.ofIsEquivalence`, the mate of the
inverse of the left-adjoint comparison, is invertible because `e` and `d` are equivalences.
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
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace CategoryTheory

section Mates

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}

/-- Precomposition with the image of `G` of the mate of a square `p : G ⋙ L₂ ⟶ L₁ ⋙ H` is the
transpose of `p` followed by `H` applied to the transpose under `L₁ ⊣ R₁`. -/
theorem map_comp_mateEquiv_app (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (p : G ⋙ L₂ ⟶ L₁ ⋙ H)
    {T : A} {K : B} (y : T ⟶ R₁.obj K) :
    G.map y ≫ (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ p)).app K =
      adj₂.homEquiv _ _ (p.app T ≫ H.map ((adj₁.homEquiv _ _).symm y)) := by
  apply (adj₂.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    Functor.map_comp, Category.assoc, mateEquiv_counit, Functor.map_comp]
  have h := p.naturality y
  dsimp only [Functor.comp_map, Functor.comp_obj] at h
  dsimp only [TwoSquare.mk, Functor.comp_obj]
  rw [← Category.assoc, h, Category.assoc]

/-- The mate of an invertible square whose vertical functors are equivalences is invertible. -/
theorem isIso_mateEquiv_app_of_isEquivalence (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [G.IsEquivalence] [H.IsEquivalence] (p : G ⋙ L₂ ≅ L₁ ⋙ H) (K : B) :
    IsIso ((mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ p.hom)).app K) := by
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ?_
  have hpre {X Y Z : C} (i : X ≅ Y) :
      Function.Bijective (fun x : Y ⟶ Z ↦ i.hom ≫ x) :=
    ⟨fun a b h ↦ by simpa using congrArg (i.inv ≫ ·) h, fun z ↦ ⟨i.inv ≫ z, by simp⟩⟩
  have hD {X Y : B} (T' : A) (i : L₁.obj T' ⟶ X) [IsIso i] :
      Function.Bijective (fun z : X ⟶ Y ↦ p.hom.app T' ≫ H.map (i ≫ z)) := by
    refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
    · have h' := (Functor.FullyFaithful.ofFullyFaithful H).map_injective
        ((cancel_epi (p.hom.app T')).1 h)
      exact (cancel_epi i).1 h'
    · obtain ⟨w, hw⟩ := (Functor.FullyFaithful.ofFullyFaithful H).map_surjective
        (p.inv.app T' ≫ z)
      exact ⟨inv i ≫ w, by simp [hw]⟩
  have hG (T' : A) : Function.Bijective
      (fun x : G.obj T' ⟶ G.obj (R₁.obj K) ↦
        x ≫ (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ p.hom)).app K) := by
    rw [← Function.Bijective.of_comp_iff _
      ((Functor.FullyFaithful.ofFullyFaithful G).map_bijective T' (R₁.obj K))]
    have hc : (fun x : G.obj T' ⟶ G.obj (R₁.obj K) ↦
        x ≫ (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ p.hom)).app K) ∘ G.map =
        (adj₂.homEquiv _ _) ∘ (fun z ↦ p.hom.app T' ≫ H.map (𝟙 _ ≫ z)) ∘
          (adj₁.homEquiv _ _).symm := by
      funext y
      simp only [Function.comp_apply, Category.id_comp]
      exact map_comp_mateEquiv_app adj₁ adj₂ p.hom y
    rw [hc]
    exact (Equiv.bijective _).comp ((hD T' (𝟙 _)).comp (Equiv.bijective _))
  have h := (hpre (G.objObjPreimageIso T).symm).comp
    ((hG (G.objPreimage T)).comp (hpre (G.objObjPreimageIso T)))
  convert h using 1
  · rfl
  · funext x
    simp

/-- **Mates commute with evaluation functors.** Let `θ` be a square of left adjoints
`F ⊣ R`, `K ⊣ S` and `θ'` a square of left adjoints `F' ⊣ R'`, `K' ⊣ S'`, related by
evaluation functors `a, b, c, d` through comparison isomorphisms of the four left adjoints
compatible with `θ` and `θ'`. Given right-adjoint comparisons `qF`, `qK` satisfying the counit
equations, the evaluation of the mate of `θ` is the mate of `θ'`, up to these comparisons. -/
theorem mateEquiv_evaluation
    {A B C D A' B' C' D' : Type*}
    [Category A] [Category B] [Category C] [Category D]
    [Category A'] [Category B'] [Category C'] [Category D']
    {F : A ⥤ B} {R : B ⥤ A} {G : A ⥤ C} {H : B ⥤ D}
    {K : C ⥤ D} {S : D ⥤ C}
    {F' : A' ⥤ B'} {R' : B' ⥤ A'} {G' : A' ⥤ C'} {H' : B' ⥤ D'}
    {K' : C' ⥤ D'} {S' : D' ⥤ C'}
    (a : A ⥤ A') (b : B ⥤ B') (c : C ⥤ C') (d : D ⥤ D')
    (adj : F ⊣ R) (adjK : K ⊣ S) (adj' : F' ⊣ R') (adjK' : K' ⊣ S')
    (pF : F ⋙ b ≅ a ⋙ F') (pG : G ⋙ c ≅ a ⋙ G')
    (pH : H ⋙ d ≅ b ⋙ H') (pK : K ⋙ d ≅ c ⋙ K')
    (qF : R ⋙ a ⟶ b ⋙ R') (qK : S ⋙ c ⟶ d ⋙ S')
    (hF : ∀ E : B, F'.map (qF.app E) ≫ adj'.counit.app (b.obj E) =
      pF.inv.app (R.obj E) ≫ b.map (adj.counit.app E))
    (hK : ∀ E : D, K'.map (qK.app E) ≫ adjK'.counit.app (d.obj E) =
      pK.inv.app (S.obj E) ≫ d.map (adjK.counit.app E))
    (θ : G ⋙ K ⟶ F ⋙ H) (θ' : G' ⋙ K' ⟶ F' ⋙ H')
    (hc : ∀ X : A,
      d.map (θ.app X) ≫ pH.hom.app (F.obj X) ≫ H'.map (pF.hom.app X) =
        pK.hom.app (G.obj X) ≫ K'.map (pG.hom.app X) ≫ θ'.app (a.obj X))
    (E : B) :
    c.map ((mateEquiv adj adjK (TwoSquare.mk _ _ _ _ θ)).app E) ≫
        qK.app (H.obj E) ≫ S'.map (pH.hom.app E) =
      pG.hom.app (R.obj E) ≫ G'.map (qF.app E) ≫
        (mateEquiv adj' adjK' (TwoSquare.mk _ _ _ _ θ')).app (b.obj E) := by
  obtain rfl := Adjunction.mateEquiv_eq_of_counit adj adj' pF.inv qF fun E ↦ (hF E).symm
  obtain rfl := Adjunction.mateEquiv_eq_of_counit adjK adjK' pK.inv qK fun E ↦ (hK E).symm
  refine exchangeMate_cube adj adjK adj' adjK' a b c d pF pG pH pK θ θ' (fun X ↦ ?_) E
  rw [← cancel_epi (pK.hom.app (G.obj X) ≫ K'.map (pG.hom.app X)), Category.assoc,
    Category.assoc, ← reassoc_of% (hc X)]
  simp

/-- In an equation `f ≫ g ≫ h = p ≫ q ≫ m` of morphisms where `g`, `h`, `p`, `q` are
invertible, `f` is invertible if and only if `m` is. -/
theorem isIso_iff_of_comp_eq_comp {C : Type*} [Category C] {W X Y Z X' Y' : C}
    {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {p : W ⟶ X'} {q : X' ⟶ Y'} {m : Y' ⟶ Z}
    (e : f ≫ g ≫ h = p ≫ q ≫ m) [IsIso g] [IsIso h] [IsIso p] [IsIso q] :
    IsIso f ↔ IsIso m := by
  rw [← isIso_comp_right_iff f (g ≫ h), e, isIso_comp_left_iff, isIso_comp_left_iff]

end Mates

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerShriek

/-- Adjunction coordinates along equivalences `e`, `d`, determined by the left-adjoint
comparison: the right-adjoint comparison is the mate of the inverse of `left`. -/
@[simps left]
def ComparisonAdjunctionCoordinates.ofIsEquivalence
    {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
    (e : C₁ ⥤ C₃) (d : C₂ ⥤ C₄) [e.IsEquivalence] [d.IsEquivalence]
    {L : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} (adj : L ⊣ G)
    {l : C₃ ⥤ C₄} {g : C₄ ⥤ C₃} (level : l ⊣ g) (left : L ⋙ d ≅ e ⋙ l) :
    ComparisonAdjunctionCoordinates e d adj level where
  left := left
  right := NatIso.ofComponents
    (fun K ↦ @asIso _ _ _ _ ((mateEquiv adj level (TwoSquare.mk _ _ _ _ left.inv)).app K)
      (isIso_mateEquiv_app_of_isEquivalence adj level left.symm K))
    (fun f ↦ (mateEquiv adj level (TwoSquare.mk _ _ _ _ left.inv)).naturality f)
  unit K := by
    simp only [NatIso.ofComponents_hom_app, asIso_hom]
    rw [← Category.assoc, unit_mateEquiv,
      Category.assoc, ← Functor.map_comp]
    simp
  counit K := by
    simp only [NatIso.ofComponents_hom_app, asIso_hom]
    rw [mateEquiv_counit]

/-- The right-adjoint comparison of `ComparisonAdjunctionCoordinates.ofIsEquivalence` is the
mate of the inverse of the left-adjoint comparison. -/
theorem ComparisonAdjunctionCoordinates.ofIsEquivalence_right_hom_app
    {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
    (e : C₁ ⥤ C₃) (d : C₂ ⥤ C₄) [e.IsEquivalence] [d.IsEquivalence]
    {L : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} (adj : L ⊣ G)
    {l : C₃ ⥤ C₄} {g : C₄ ⥤ C₃} (level : l ⊣ g) (left : L ⋙ d ≅ e ⋙ l) (K : C₂) :
    (ofIsEquivalence e d adj level left).right.hom.app K =
      (mateEquiv adj level (TwoSquare.mk _ _ _ _ left.inv)).app K :=
  rfl

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- **Push coordinates.** The fixed-scalar coordinates of the derived direct image along
`f : X ⟶ Y`: the right-adjoint comparison
`R(f_*) ⋙ Ψ_Y ≅ Ψ_X ⋙ R(f_*)` is the mate of `comparisonFinitePull`. -/
def comparisonFiniteCoordinates (b : Base l E) {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    ComparisonAdjunctionCoordinates
      (comparisonFiniteRealization l E b Y n) (comparisonFiniteRealization l E b X n)
      (derivedUpperStarLowerStarAdjunction
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))) f)
      (Adjunction.mapDerivedCategoryRightDerivedAdjunction
        (proEtaleConstantRingAdjunction (R l E n) f)) :=
  ComparisonAdjunctionCoordinates.ofIsEquivalence _ _ _ _ (comparisonFinitePull l E b f n)

/-- The strict finite coordinates, with right-adjoint comparisons the mates of the
fixed-scalar pullback comparisons. -/
def strictFiniteCoordinates (b : Base l E) : StrictFiniteCoordinates l E b :=
  ⟨fun f n ↦ comparisonFiniteCoordinates l E b f n, fun _ _ ↦ rfl⟩

/-- The level coordinates of the tower geometry adjunction, in constant-ring coordinates:
`pullEvaluation` and `pushEvaluation` satisfy the unit and counit equations. -/
def geometryCoordinates (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) :
    ComparisonAdjunctionCoordinates (Ev l E Y n) (Ev l E X n) (adjunction l E b g)
      (Adjunction.mapDerivedCategoryRightDerivedAdjunction
        (proEtaleConstantRingAdjunction (R l E n) f)) where
  left := g.pullEvaluation n
  right := g.pushEvaluation n
  unit := (geometry_adjunction_evaluation l E b g n).1
  counit := (geometry_adjunction_evaluation l E b g n).2

end AlgebraicGeometry.ProEtale.SpTowerShriek
namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

/-- Evaluation of the equality transport of tower pullbacks along an equality of morphisms. -/
theorem pull_eqToHom_evaluation {X Y : Scheme.{u}} {a a' : X ⟶ Y} (h : a = a') (n : ℕ)
    (K : SpTowerShriek.D l E Y) :
    (SpTowerShriek.Ev l E X n).map
        ((eqToHom (congrArg (fun k ↦ SpTowerShriek.pull l E b (o.geometry k)) h)).app K) ≫
      ((o.geometry a').pullEvaluation n).hom.app K =
    ((o.geometry a).pullEvaluation n).hom.app K ≫
      (eqToHom (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback
        (SpTowerShriek.R l E n) k) h)).app ((SpTowerShriek.Ev l E Y n).obj K) := by
  subst h
  simp

/-- **Level formula for the pullback-square comparison**: evaluated at level `n`, the tower
comparison `g^* f'^* ≅ f^* g'^*` of a commutative square is the constant-ring comparison
built from the pullback compositions. -/
theorem square_evaluation {X' X Y' Y : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (f : X ⟶ Y) (g : Y' ⟶ Y) (w : g' ≫ f = f' ≫ g) (n : ℕ) (K : SpTowerShriek.D l E Y) :
    (SpTowerShriek.Ev l E X' n).map
        ((SpTowerShriek.square l E b o g' f' f g w).hom.app K) ≫
      ((o.geometry g').pullEvaluation n).hom.app
        ((SpTowerShriek.pull l E b (o.geometry f)).obj K) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) g').map
        (((o.geometry f).pullEvaluation n).hom.app K) =
    ((o.geometry f').pullEvaluation n).hom.app
        ((SpTowerShriek.pull l E b (o.geometry g)).obj K) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f').map
        (((o.geometry g).pullEvaluation n).hom.app K) ≫
      (proEtaleConstantRingPullbackComposition f' g (SpTowerShriek.R l E n) ≪≫
        eqToIso (congrArg (fun a ↦
          proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) a) w.symm) ≪≫
        (proEtaleConstantRingPullbackComposition g' f (SpTowerShriek.R l E n)).symm).hom.app
          ((SpTowerShriek.Ev l E Y n).obj K) := by
  have h₁ := o.comp_evaluation f' g n K
  have h₂ := o.comp_evaluation g' f n K
  have h₃ := pull_eqToHom_evaluation l E b o w.symm n K
  rw [SpTowerShriek.square, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    Functor.map_comp, Functor.map_comp]
  have h₂' : (SpTowerShriek.Ev l E X' n).map ((o.comp g' f).inv.app K) ≫
      ((o.geometry g').pullEvaluation n).hom.app
        ((SpTowerShriek.pull l E b (o.geometry f)).obj K) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) g').map
        (((o.geometry f).pullEvaluation n).hom.app K) =
      ((o.geometry (g' ≫ f)).pullEvaluation n).hom.app K ≫
        (proEtaleConstantRingPullbackComposition g' f (SpTowerShriek.R l E n)).inv.app
          ((SpTowerShriek.Ev l E Y n).obj K) := by
    rw [← cancel_epi ((SpTowerShriek.Ev l E X' n).map ((o.comp g' f).hom.app K)),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% h₂, Iso.hom_inv_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  rw [Iso.symm_hom, Category.assoc, Category.assoc, h₂', eqToIso.hom, reassoc_of% h₃,
    reassoc_of% h₁, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    eqToIso.hom, Iso.symm_hom]

variable {X Y : Scheme.{u}} (e : X ⟶ Y) (c : Compactification e)

/-- The constant-ring base change map `e^* R(c.g)_* ⟶ R(q)_* q_Z^*` at level `n`, the mate of
the pullback-square comparison of the constant-ring pullbacks. -/
abbrev levelBaseChange (n : ℕ) :=
  mateEquiv
    (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      c.g).mapDerivedCategoryRightDerivedAdjunction
    (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      (pullback.snd c.g e)).mapDerivedCategoryRightDerivedAdjunction
    (TwoSquare.mk
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e)
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.g)
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e))
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e))
      (proEtaleConstantRingPullbackComposition (pullback.snd c.g e) e (SpTowerShriek.R l E n) ≪≫
        eqToIso (congrArg (fun a ↦
          proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) a)
            (IsPullback.of_hasPullback c.g e).w.symm) ≪≫
        (proEtaleConstantRingPullbackComposition (pullback.fst c.g e) c.g
          (SpTowerShriek.R l E n)).symm).hom)

/-- **Level formula for the tower base change map**: at level `n`, the evaluation of
`towerBaseChange` is the constant-ring base change map, through the evaluation comparisons of
the pullbacks and direct images. -/
theorem towerBaseChange_evaluation (n : ℕ) (K : SpTowerShriek.D l E c.Z) :
    (SpTowerShriek.Ev l E X n).map ((towerBaseChange l E b o e c).app K) ≫
        ((o.geometry (pullback.snd c.g e)).pushEvaluation n).hom.app
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj K) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
          (((o.geometry (pullback.fst c.g e)).pullEvaluation n).hom.app K) =
      ((o.geometry e).pullEvaluation n).hom.app
          ((SpTowerShriek.push l E b (o.geometry c.g)).obj K) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
          (((o.geometry c.g).pushEvaluation n).hom.app K) ≫
        (levelBaseChange l E e c n).app ((SpTowerShriek.Ev l E c.Z n).obj K) := by
  have H := mateEquiv_evaluation (SpTowerShriek.Ev l E Y n) (SpTowerShriek.Ev l E c.Z n)
    (SpTowerShriek.Ev l E X n) (SpTowerShriek.Ev l E (pullback c.g e) n)
    (SpTowerShriek.adjunction l E b (o.geometry c.g))
    (SpTowerShriek.adjunction l E b (o.geometry (pullback.snd c.g e)))
    (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      c.g).mapDerivedCategoryRightDerivedAdjunction
    (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      (pullback.snd c.g e)).mapDerivedCategoryRightDerivedAdjunction
    ((o.geometry c.g).pullEvaluation n) ((o.geometry e).pullEvaluation n)
    ((o.geometry (pullback.fst c.g e)).pullEvaluation n)
    ((o.geometry (pullback.snd c.g e)).pullEvaluation n)
    ((o.geometry c.g).pushEvaluation n).hom
    ((o.geometry (pullback.snd c.g e)).pushEvaluation n).hom
    (SpTowerShriek.geometry_adjunction_evaluation l E b (o.geometry c.g) n).2
    (SpTowerShriek.geometry_adjunction_evaluation l E b
      (o.geometry (pullback.snd c.g e)) n).2 _ _
    (square_evaluation l E b o (pullback.fst c.g e) (pullback.snd c.g e) c.g e
      pullback.condition n) K
  refine Eq.mp ?_ H
  heq_congr

/-- An étale origin of a tower at level `n` gives an étale origin of its extension by zero
along an open immersion, realized through the fixed-scalar coordinates. -/
theorem exists_realization_openD {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] (n : ℕ)
    (K : SpTowerShriek.D l E U) (og : SpTowerShriek.Origin l E b U n K) :
    ∃ N : DerivedCategory (Sheaf (Scheme.ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))),
      DerivedCategory.plusEtaleOrigin _ T N ∧
      Nonempty ((SpTowerShriek.comparisonFiniteRealization l E b T n).obj N ≅
        (SpTowerShriek.Ev l E T n).obj ((SpTowerShriek.openD l E b (o.openOp j)).obj K)) :=
  ⟨(openImmersionLowerShriek _ j).mapDerivedCategory.obj og.level.obj,
    plusEtaleOrigin_mapDerivedCategory_openImmersionLowerShriek j
      ((DerivedCategory.plusEtaleOrigin _ U).prop_of_iso og.witness.iso
        (DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj
          og.witness.complex.property)),
    ⟨(SpTowerShriek.comparisonFiniteOpen l E b j n).app og.level.obj ≪≫
      (sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).mapIso og.realization ≪≫
      ((SpTowerShriek.openEvaluation l E b (o.openOp j) n).app K).symm⟩⟩

/-- **Level formula for the tower base change map, invertibility form**: the evaluation at
level `n` of `towerBaseChange` at `K` is invertible if and only if the constant-ring base change
map is invertible at the evaluation of `K`. -/
theorem isIso_evaluation_towerBaseChange_app_iff (n : ℕ) (K : SpTowerShriek.D l E c.Z) :
    IsIso ((SpTowerShriek.Ev l E X n).map ((towerBaseChange l E b o e c).app K)) ↔
      IsIso ((levelBaseChange l E e c n).app ((SpTowerShriek.Ev l E c.Z n).obj K)) :=
  isIso_iff_of_comp_eq_comp (towerBaseChange_evaluation l E b o e c n K)

/-- **The constant-ring base change map in fixed-scalar coordinates**: on the realization of
`N`, the constant-ring base change map at level `n` is invertible if and only if the pro-étale
derived base change map `Le^* R(c.g)_* N ⟶ Rq_* Lq_Z^* N` is. -/
theorem isIso_levelBaseChange_app_iff (n : ℕ)
    (N : DerivedCategory (Sheaf (Scheme.ProEt.topology c.Z)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))))) :
    IsIso ((levelBaseChange l E e c n).app
        ((SpTowerShriek.comparisonFiniteRealization l E b c.Z n).obj N)) ↔
      IsIso ((derivedBaseChangeMap (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
        (IsPullback.of_hasPullback c.g e).toCommSq).app N) := by
  refine Iff.trans ?_ ((isIso_iff_of_comp_eq_comp (SpTowerShriek.strictFiniteProperExchangeFace
    l E b (SpTowerShriek.strictFiniteCoordinates l E b) (IsPullback.of_hasPullback c.g e) n
      N)).symm.trans (isIso_iff_of_reflects_iso _ _))
  refine iff_of_eq ?_
  heq_congr

/-- The constant-ring base change map at level `n` is invertible on the realization of a
complex bounded below of étale origin, by proper base change. -/
theorem isIso_levelBaseChange_app (n : ℕ)
    (N : DerivedCategory (Sheaf (Scheme.ProEt.topology c.Z)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))))
    (hN : DerivedCategory.plusEtaleOrigin _ c.Z N) :
    IsIso ((levelBaseChange l E e c n).app
      ((SpTowerShriek.comparisonFiniteRealization l E b c.Z n).obj N)) := by
  let := b.finite n
  exact (isIso_levelBaseChange_app_iff l E b e c n N).2
    (isIso_derivedBaseChangeMap_app_of_isProper (ULift.{u + 1, u} (SpTowerShriek.R l E n))
      (IsPullback.of_hasPullback c.g e) N hN)

/-- **Base change on extensions by zero.** For towers `K` bounded below with an étale origin at
every level, the tower base change map `e^* p_* ⟶ q_* q_Z^*` is invertible on `j_! K`. -/
theorem isIso_towerBaseChange_app {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) (K : SpTowerShriek.D l E X) (hK : IsGood l E b X K) :
    IsIso ((towerBaseChange l E b o e c).app
      ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K)) := by
  rw [hL.detects]
  intro n
  obtain ⟨og⟩ := hK.2 n
  obtain ⟨N, hN, ⟨α⟩⟩ := exists_realization_openD l E b o c.i n K og
  rw [isIso_evaluation_towerBaseChange_app_iff, ← NatTrans.isIso_app_iff_of_iso _ α]
  exact isIso_levelBaseChange_app l E b e c n N hN

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
