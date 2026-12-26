/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOpenLevels
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerGeometryAdjunctionEvaluation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension

/-!
# Level formulas for kernel units on towers

We compute the level `n` evaluation of the tower kernel unit `towerKernelUnit` of a diagonal kernel
`κ` on towers: if `κ` is given at level `n` by a level `n` diagonal kernel `κn`, then the level `n`
evaluation of the tower kernel unit, followed by base change, is the level `n` kernel pre-unit of
`κn`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerKernelUnitSource_evaluation`: the level formula
  for the first part of the tower kernel unit; it is the level `n` diagonal unit.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerKernelUnitTarget_evaluation`: the level formula
  for the last part of the tower kernel unit; followed by base change, it is the comparison of the
  evaluation points.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerKernelUnit_evaluation`: the level formula for
  the tower kernel unit.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelFormula_towerKernelUnit`: the same, in the
  form used for the diagonal unit of the projective line.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_levelBaseChange_app_levelOpen_of_constructible`:
  base change is invertible on level `n` extensions by zero of constructible complexes of finite
  Tor dimension.

## Implementation details

The level functors of `SpTowerShriek.Ev`, of `proEtaleDerivedCategory` and of the functors
elaborated with `SpTowerShriek` (such as `SpTowerShriek.finiteF`) carry different, definitionally
equal, abelian and derived structures, and comparing them is expensive for the kernel. We therefore
first restate every evaluation isomorphism and every level formula we use in the coordinates of
`proEtaleDerivedCategory`, through `evMap`, `pullEvaluationIso`, `pushEvaluationIso` and the
comparisons `levelComparisonIso`, `openEvaluationIso`, `levelRealizationIso`, and only then chase
the diagrams.

For the same reason `levelExtensionEvaluationIso` is a separate definition typed in
`proEtaleDerivedCategory`: inlining it into `isIso_levelBaseChange_app_levelOpen_of_constructible`
times out in the kernel.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

section

-- Reuse the inherited coefficient-universe sheafification, as `towerBaseChange` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {X Y : Scheme.{u}} {e : X ⟶ Y} (c : Compactification e)
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b)

/-- The level `n` comparison `Ev_n (R M) ≅ ev_n M` of a tower, as an isomorphism of level `n`
complexes. -/
def levelComparisonIso (n : ℕ) (M : spDerivedCoefficientTowers l E X (q.abelian X)) :
    @Iso (proEtaleDerivedCategory X (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E X n).obj ((realization l E b X (q.abelian X)).functor.obj M))
      ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) :=
  (levelComparison l E b q X n).app M

/-- Level `n` evaluation of the extension by zero of a tower, as an isomorphism of level `n`
complexes. -/
def openEvaluationIso (n : ℕ) (K : SpTowerShriek.D l E X) :
    @Iso (proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E c.Z n).obj ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K))
      ((levelOpen l E c b n).obj ((SpTowerShriek.Ev l E X n).obj K)) :=
  (SpTowerShriek.openEvaluation l E b (o.openOp c.i) n).app K

/-- The level `n` comparison `Ev_n Y ≅ ev_n (R⁻¹ Y)` for a tower `Y` in strict system
coordinates, as an isomorphism of level `n` complexes. -/
def levelRealizationIso {T : Scheme.{u}} (n : ℕ) (Y : SpTowerShriek.D l E T) :
    @Iso (proEtaleDerivedCategory T (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E T n).obj Y)
      ((spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj
        ((realization l E b T (q.abelian T)).inverse.obj Y)) :=
  (SpTowerShriek.Ev l E T n).mapIso ((realization l E b T (q.abelian T)).counitIso.app Y).symm ≪≫
    (levelComparison l E b q T n).app _

/-- Level `n` evaluation of the inverse image of a tower, as an isomorphism of level `n`
complexes. -/
def pullEvaluationIso {T T' : Scheme.{u}} (f : T' ⟶ T) (n : ℕ) (Y : SpTowerShriek.D l E T) :
    @Iso (proEtaleDerivedCategory T' (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E T' n).obj ((SpTowerShriek.pull l E b (o.geometry f)).obj Y))
      ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).obj
        ((SpTowerShriek.Ev l E T n).obj Y)) :=
  ((o.geometry f).pullEvaluation n).app Y

/-- The level `n` comparison `b^* j_! (ev_n M) ≅ ev_n (b^* j_! M)` at which the diagonal kernel
is evaluated in the tower kernel unit of `M`. -/
def towerKernelPointIso (n : ℕ) (M : spDerivedCoefficientTowers l E X (q.abelian X)) :
    @Iso (proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n)) _
      ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).obj
        ((levelOpen l E c b n).obj ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M)))
      ((spDerivedCoefficientEvaluation l E _ (q.abelian _) n).obj
        ((realization l E b _ (q.abelian _)).inverse.obj
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
            ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
              ((realization l E b X (q.abelian X)).functor.obj M))))) :=
  (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).mapIso
      ((levelOpen l E c b n).mapIso (levelComparisonIso l E b q n M).symm ≪≫
        (openEvaluationIso l E c b o n _).symm) ≪≫
    (pullEvaluationIso l E b o (pullback.fst c.g e) n _).symm ≪≫ levelRealizationIso l E b q n _

/-- Level `n` evaluation of a map of towers, as a map of level `n` complexes. -/
noncomputable def evMap {T : Scheme.{u}} (n : ℕ) {A B : SpTowerShriek.D l E T} (φ : A ⟶ B) :
    @Quiver.Hom (proEtaleDerivedCategory T (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E T n).obj A) ((SpTowerShriek.Ev l E T n).obj B) :=
  (SpTowerShriek.Ev l E T n).map φ

@[reassoc]
theorem evMap_comp {T : Scheme.{u}} (n : ℕ) {A B C : SpTowerShriek.D l E T} (φ : A ⟶ B)
    (ψ : B ⟶ C) : evMap l E n (φ ≫ ψ) = evMap l E n φ ≫ evMap l E n ψ :=
  (SpTowerShriek.Ev l E T n).map_comp φ ψ

/-- Level `n` evaluation of the direct image of a tower, as an isomorphism of level `n`
complexes. -/
noncomputable def pushEvaluationIso {T T' : Scheme.{u}} (f : T' ⟶ T) (n : ℕ)
    (N : SpTowerShriek.D l E T') :
    @Iso (proEtaleDerivedCategory T (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E T n).obj ((SpTowerShriek.push l E b (o.geometry f)).obj N))
      ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor.obj
        ((SpTowerShriek.Ev l E T' n).obj N)) :=
  ((o.geometry f).pushEvaluation n).app N

@[reassoc]
theorem pullEvaluationIso_hom_naturality {T T' : Scheme.{u}} (f : T' ⟶ T) (n : ℕ)
    {A B : SpTowerShriek.D l E T} (φ : A ⟶ B) :
    evMap l E n ((SpTowerShriek.pull l E b (o.geometry f)).map φ) ≫
        (pullEvaluationIso l E b o f n B).hom =
      (pullEvaluationIso l E b o f n A).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map (evMap l E n φ) :=
  ((o.geometry f).pullEvaluation n).hom.naturality φ

@[reassoc]
theorem pushEvaluationIso_hom_naturality {T T' : Scheme.{u}} (f : T' ⟶ T) (n : ℕ)
    {A B : SpTowerShriek.D l E T'} (φ : A ⟶ B) :
    evMap l E n ((SpTowerShriek.push l E b (o.geometry f)).map φ) ≫
        (pushEvaluationIso l E b o f n B).hom =
      (pushEvaluationIso l E b o f n A).hom ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor.map
          (evMap l E n φ) :=
  ((o.geometry f).pushEvaluation n).hom.naturality φ

@[reassoc]
theorem evMap_adjunction_unit {T T' : Scheme.{u}} (f : T' ⟶ T) (n : ℕ)
    (M : SpTowerShriek.D l E T) :
    evMap l E n ((SpTowerShriek.adjunction l E b (o.geometry f)).unit.app M) ≫
        (pushEvaluationIso l E b o f n ((SpTowerShriek.pull l E b (o.geometry f)).obj M)).hom ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor.map
          (pullEvaluationIso l E b o f n M).hom =
      (levelGeometryAdjunction l E n f).unit.app ((SpTowerShriek.Ev l E T n).obj M) :=
  (SpTowerShriek.geometry_adjunction_evaluation l E b (o.geometry f) n).1 M

@[reassoc]
theorem evMap_openUnit (n : ℕ) (K : SpTowerShriek.D l E X) :
    evMap l E n ((o.openOp c.i).derivedAdjunction.unit.app K) ≫
        (pullEvaluationIso l E b o c.i n
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K)).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).map
          (openEvaluationIso l E c b o n K).hom =
      (SpTowerShriek.comparisonLevelOpenAdjunction l E b c.i n).unit.app
        ((SpTowerShriek.Ev l E X n).obj K) :=
  ev_map_open_derivedAdjunction_unit_app l E b o c.i n K

@[reassoc]
theorem evMap_comp_hom {T₁ T₂ T₃ : Scheme.{u}} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) (n : ℕ)
    (K : SpTowerShriek.D l E T₃) :
    evMap l E n ((o.comp f g).hom.app K) ≫ (pullEvaluationIso l E b o (f ≫ g) n K).hom =
      (pullEvaluationIso l E b o f n ((SpTowerShriek.pull l E b (o.geometry g)).obj K)).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map
          (pullEvaluationIso l E b o g n K).hom ≫
        (proEtaleConstantRingPullbackComposition f g (SpTowerShriek.R l E n)).hom.app
          ((SpTowerShriek.Ev l E T₃ n).obj K) :=
  o.comp_evaluation f g n K

/-- Level formula for `pullCompOfEq`. -/
theorem evMap_pullCompOfEq_hom {T₁ T₂ T₃ : Scheme.{u}} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃)
    {h : T₁ ⟶ T₃} (w : f ≫ g = h) (n : ℕ) (K : SpTowerShriek.D l E T₃) :
    evMap l E n ((pullCompOfEq l E b o f g w).hom.app K) ≫
        (pullEvaluationIso l E b o h n K).hom =
      (pullEvaluationIso l E b o f n ((SpTowerShriek.pull l E b (o.geometry g)).obj K)).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map
          (pullEvaluationIso l E b o g n K).hom ≫
        (proEtaleConstantRingPullbackComposition f g (SpTowerShriek.R l E n) ≪≫
          eqToIso (congrArg (fun k ↦
            proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) k) w)).hom.app
          ((SpTowerShriek.Ev l E T₃ n).obj K) := by
  subst w
  simp only [pullCompOfEq, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact evMap_comp_hom l E b o f g n K

/-- The two routes `Δ ≫ a ≫ j` and `Δ ≫ b` from the diagonal agree. -/
theorem selfGraph_snd_comp_eq_selfGraph_fst :
    (c.selfGraph ≫ pullback.snd c.g e) ≫ c.i = c.selfGraph ≫ pullback.fst c.g e := by
  rw [c.selfGraph_snd, Category.id_comp, c.selfGraph_fst]

theorem levelDiagonalIso_eq (n : ℕ) : levelDiagonalIso l E c n =
    Functor.isoWhiskerLeft (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i)
        (proEtaleConstantRingPullbackComposition c.selfGraph (pullback.snd c.g e)
          (SpTowerShriek.R l E n)) ≪≫
      proEtaleConstantRingPullbackComposition (c.selfGraph ≫ pullback.snd c.g e) c.i
        (SpTowerShriek.R l E n) ≪≫
      eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) k)
        (selfGraph_snd_comp_eq_selfGraph_fst c)) ≪≫
      (proEtaleConstantRingPullbackComposition c.selfGraph (pullback.fst c.g e)
        (SpTowerShriek.R l E n)).symm := rfl

private theorem diag_aux {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    (pj : C₁ ⥤ C₂) (pa : C₂ ⥤ C₃) (pΔ : C₃ ⥤ C₂) (pb : C₁ ⥤ C₃) (pΔa : C₂ ⥤ C₂)
    {G₁ G₂ G₃ : C₁ ⥤ C₂} (α : pa ⋙ pΔ ≅ pΔa) (β : pj ⋙ pΔa ≅ G₁) (γ : pb ⋙ pΔ ≅ G₃)
    (p : G₁ = G₂) (q : G₃ = G₂) (r : G₁ = G₃) {U : C₂} {V : C₁} (f : U ⟶ pj.obj V) :
    α.hom.app U ≫ pΔa.map f ≫ (β ≪≫ eqToIso p).hom.app V ≫ (γ ≪≫ eqToIso q).inv.app V =
      pΔ.map (pa.map f) ≫
        (Functor.isoWhiskerLeft pj α ≪≫ β ≪≫ eqToIso r ≪≫
          γ.symm).hom.app V := by
  rw [← NatTrans.naturality_assoc]
  subst p r
  simp

theorem levelDiagonalIso_aux (n : ℕ) (V : proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n))
    (U : proEtaleDerivedCategory X (SpTowerShriek.R l E n))
    (f : U ⟶ (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).obj V)
    (w₁ : (c.selfGraph ≫ pullback.snd c.g e) ≫ c.i = c.i) :
    (proEtaleConstantRingPullbackComposition c.selfGraph (pullback.snd c.g e)
        (SpTowerShriek.R l E n)).hom.app U ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (c.selfGraph ≫ pullback.snd c.g e)).map f ≫
      (proEtaleConstantRingPullbackComposition (c.selfGraph ≫ pullback.snd c.g e) c.i
          (SpTowerShriek.R l E n) ≪≫
        eqToIso (congrArg (fun k ↦
          proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) k) w₁)).hom.app V ≫
      (proEtaleConstantRingPullbackComposition c.selfGraph (pullback.fst c.g e)
          (SpTowerShriek.R l E n) ≪≫
        eqToIso (congrArg (fun k ↦
          proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) k)
            c.selfGraph_fst)).inv.app V =
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e)).map f) ≫
      (levelDiagonalIso l E c n).hom.app V := by
  rw [levelDiagonalIso_eq]
  exact diag_aux (C₁ := proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n))
    (C₂ := proEtaleDerivedCategory X (SpTowerShriek.R l E n))
    (C₃ := proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n)) _ _ _ _ _ _ _ _ _ _ _ f

/-- Level formula for the tower diagonal comparison. -/
theorem evMap_towerDiagonalIso_hom (n : ℕ) (A : SpTowerShriek.D l E c.Z) :
    evMap l E n ((towerDiagonalIso l E c b o).hom.app A) ≫
        (pullEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj A)).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
          (pullEvaluationIso l E b o (pullback.fst c.g e) n A).hom =
      (pullEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e))).obj
            ((SpTowerShriek.pull l E b (o.geometry c.i)).obj A))).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
          (pullEvaluationIso l E b o (pullback.snd c.g e) n
            ((SpTowerShriek.pull l E b (o.geometry c.i)).obj A)).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
          ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).map (pullEvaluationIso l E b o c.i n A).hom) ≫
        (levelDiagonalIso l E c n).hom.app ((SpTowerShriek.Ev l E c.Z n).obj A) := by
  have w₁ : (c.selfGraph ≫ pullback.snd c.g e) ≫ c.i = c.i := by
    rw [c.selfGraph_snd, Category.id_comp]
  have h₁ := evMap_comp_hom l E b o c.selfGraph (pullback.snd c.g e) n
    ((SpTowerShriek.pull l E b (o.geometry c.i)).obj A)
  have h₂ := evMap_pullCompOfEq_hom l E b o _ _ w₁ n A
  have h₃ := evMap_pullCompOfEq_hom l E b o _ _ c.selfGraph_fst n A
  have h₃' : (pullEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj A)).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
          (pullEvaluationIso l E b o (pullback.fst c.g e) n A).hom =
      evMap l E n ((pullCompOfEq l E b o _ _ c.selfGraph_fst).hom.app A) ≫
        (pullEvaluationIso l E b o c.i n A).hom ≫
        (proEtaleConstantRingPullbackComposition c.selfGraph (pullback.fst c.g e)
            (SpTowerShriek.R l E n) ≪≫
          eqToIso (congrArg (fun k ↦
            proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) k)
              c.selfGraph_fst)).inv.app ((SpTowerShriek.Ev l E c.Z n).obj A) := by
    rw [reassoc_of% h₃, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have h₄ : (towerDiagonalIso l E c b o).hom.app A ≫
      (pullCompOfEq l E b o _ _ c.selfGraph_fst).hom.app A =
      (o.comp c.selfGraph (pullback.snd c.g e)).hom.app
          ((SpTowerShriek.pull l E b (o.geometry c.i)).obj A) ≫
        (pullCompOfEq l E b o _ _ w₁).hom.app A := by
    simp [towerDiagonalIso]
  rw [h₃', ← Category.assoc, ← evMap_comp, h₄, evMap_comp, Category.assoc, reassoc_of% h₂,
    reassoc_of% h₁, levelDiagonalIso_aux l E c n _ _ _ w₁]


/-- The inner part of the level formula of the tower kernel pre-unit: the unit along `Δ`
followed by the diagonal comparison. -/
theorem evMap_towerKernelPreUnit_inner (n : ℕ) (A : SpTowerShriek.D l E c.Z) :
    evMap l E n ((SpTowerShriek.adjunction l E b (o.geometry c.selfGraph)).unit.app
        ((SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e))).obj
          ((SpTowerShriek.pull l E b (o.geometry c.i)).obj A))) ≫
      evMap l E n ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).map
        ((towerDiagonalIso l E c b o).hom.app A)) ≫
      (pushEvaluationIso l E b o c.selfGraph n
        ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj A))).hom ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor.map
        (pullEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj A)).hom =
    (levelGeometryAdjunction l E n c.selfGraph).unit.app
        ((SpTowerShriek.Ev l E (pullback c.g e) n).obj ((SpTowerShriek.pull l E b
          (o.geometry (pullback.snd c.g e))).obj ((SpTowerShriek.pull l E b
            (o.geometry c.i)).obj A))) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor.map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
          ((pullEvaluationIso l E b o (pullback.snd c.g e) n
            ((SpTowerShriek.pull l E b (o.geometry c.i)).obj A)).hom ≫
          (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).map (pullEvaluationIso l E b o c.i n A).hom) ≫
        (levelDiagonalIso l E c n).hom.app ((SpTowerShriek.Ev l E c.Z n).obj A) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
          (pullEvaluationIso l E b o (pullback.fst c.g e) n A).inv) := by
  have hd := evMap_towerDiagonalIso_hom l E c b o n A
  have hd' : evMap l E n ((towerDiagonalIso l E c b o).hom.app A) ≫
      (pullEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj A)).hom =
      (pullEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e))).obj
            ((SpTowerShriek.pull l E b (o.geometry c.i)).obj A))).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
          ((pullEvaluationIso l E b o (pullback.snd c.g e) n
            ((SpTowerShriek.pull l E b (o.geometry c.i)).obj A)).hom ≫
          (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).map (pullEvaluationIso l E b o c.i n A).hom) ≫
        (levelDiagonalIso l E c n).hom.app ((SpTowerShriek.Ev l E c.Z n).obj A) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
          (pullEvaluationIso l E b o (pullback.fst c.g e) n A).inv := by
    rw [← cancel_mono ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
      c.selfGraph).map (pullEvaluationIso l E b o (pullback.fst c.g e) n A).hom)]
    simp only [Category.assoc]
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    rw [Functor.map_comp, Category.assoc]
    exact hd
  erw [pushEvaluationIso_hom_naturality_assoc]
  rw [← Functor.map_comp, hd', Functor.map_comp]
  erw [evMap_adjunction_unit_assoc]
  rfl


theorem levelDiagonalUnit_eq (n : ℕ) : levelDiagonalUnit l E c b n =
    (SpTowerShriek.comparisonLevelOpenAdjunction l E b c.i n).unit ≫
    Functor.whiskerLeft (levelOpen l E c b n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i)
      (levelGeometryAdjunction l E n (pullback.snd c.g e)).unit ≫
    Functor.whiskerLeft (levelOpen l E c b n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e))
      (Functor.whiskerRight (levelGeometryAdjunction l E n c.selfGraph).unit
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor) ≫
    Functor.whiskerLeft (levelOpen l E c b n)
      (Functor.whiskerRight (levelDiagonalIso l E c n).hom
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor ⋙
          (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor)) := rfl

private theorem map_unit_naturality_assoc {C D B : Type*} [Category* C]
    [Category* D] [Category* B] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (F : C ⥤ B) {X Y : C}
    (f : X ⟶ Y) {Z : B} (h : F.obj (R.obj (L.obj Y)) ⟶ Z) :
    F.map (adj.unit.app X) ≫ F.map (R.map (L.map f)) ≫ h =
      F.map f ≫ F.map (adj.unit.app Y) ≫ h := by
  have hf := adj.unit.naturality f
  simp only [Functor.id_map, Functor.comp_map] at hf
  rw [← Functor.map_comp_assoc, ← hf, Functor.map_comp_assoc]

/-- The part of the level diagonal unit after the open unit. -/
noncomputable def levelDiagonalUnitTail (n : ℕ) :
    proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i ⟶
      proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e) ⋙
        levelKernelSource l E c n :=
  Functor.whiskerLeft (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i)
      (levelGeometryAdjunction l E n (pullback.snd c.g e)).unit ≫
    Functor.whiskerLeft (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e))
      (Functor.whiskerRight (levelGeometryAdjunction l E n c.selfGraph).unit
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor) ≫
    Functor.whiskerRight (levelDiagonalIso l E c n).hom
      ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor ⋙
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor)

theorem levelDiagonalUnitTail_eq (n : ℕ) : levelDiagonalUnitTail l E c n =
    Functor.whiskerLeft (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i)
      (levelGeometryAdjunction l E n (pullback.snd c.g e)).unit ≫
    Functor.whiskerLeft (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e))
      (Functor.whiskerRight (levelGeometryAdjunction l E n c.selfGraph).unit
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor) ≫
    Functor.whiskerRight (levelDiagonalIso l E c n).hom
      ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor ⋙
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor) := rfl

theorem levelDiagonalUnitTail_app (n : ℕ)
    (V : proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n)) :
    (levelDiagonalUnitTail l E c n).app V =
      (levelGeometryAdjunction l E n (pullback.snd c.g e)).unit.app
          ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).obj V) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          ((levelGeometryAdjunction l E n c.selfGraph).unit.app
            ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e)).obj
              ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).obj V))) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              c.selfGraph).rightDerivedFunctor.map
            ((levelDiagonalIso l E c n).hom.app V)) := by
  rw [levelDiagonalUnitTail_eq]
  rfl

@[reassoc]
theorem levelDiagonalUnitTail_naturality (n : ℕ)
    {V V' : proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n)} (f : V ⟶ V') :
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).map f ≫
      (levelGeometryAdjunction l E n (pullback.snd c.g e)).unit.app
          ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).obj V') ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          ((levelGeometryAdjunction l E n c.selfGraph).unit.app
            ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e)).obj
              ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).obj V'))) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              c.selfGraph).rightDerivedFunctor.map
            ((levelDiagonalIso l E c n).hom.app V')) =
    (levelGeometryAdjunction l E n (pullback.snd c.g e)).unit.app
          ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).obj V) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          ((levelGeometryAdjunction l E n c.selfGraph).unit.app
            ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e)).obj
              ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).obj V))) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              c.selfGraph).rightDerivedFunctor.map
            ((levelDiagonalIso l E c n).hom.app V)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              c.selfGraph).rightDerivedFunctor.map
            ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
              ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
                  (pullback.fst c.g e)).map f))) := by
  have h := (levelDiagonalUnitTail l E c n).naturality f
  rw [levelDiagonalUnitTail_app, levelDiagonalUnitTail_app] at h
  simpa only [Functor.comp_map, Category.assoc] using h

/-- **Level formula for the tower kernel pre-unit.** -/
@[reassoc]
theorem evMap_towerKernelPreUnit (n : ℕ) (K : SpTowerShriek.D l E X) :
    evMap l E n ((towerKernelPreUnit l E c b o).app K) ≫
      (pushEvaluationIso l E b o (pullback.snd c.g e) n
        ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
            ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K))))).hom ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((pushEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
            ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K)))).hom ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            c.selfGraph).rightDerivedFunctor.map
          (pullEvaluationIso l E b o c.selfGraph n
            ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K))).hom) =
    (levelDiagonalUnit l E c b n).app ((SpTowerShriek.Ev l E X n).obj K) ≫
      (levelKernelSource l E c n).map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).map
            (openEvaluationIso l E c b o n K).inv ≫
          (pullEvaluationIso l E b o (pullback.fst c.g e) n
            ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K)).inv) := by
  simp only [towerKernelPreUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.comp_obj, Functor.id_obj, evMap_comp,
    Category.assoc]
  erw [pushEvaluationIso_hom_naturality_assoc l E b o (pullback.snd c.g e) n
    ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).map
      ((towerDiagonalIso l E c b o).hom.app ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K))),
    pushEvaluationIso_hom_naturality_assoc l E b o (pullback.snd c.g e) n
    ((SpTowerShriek.adjunction l E b (o.geometry c.selfGraph)).unit.app
      ((SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e))).obj
        ((SpTowerShriek.pull l E b (o.geometry c.i)).obj
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K))))]
  rw [← Functor.map_comp, ← Functor.map_comp]
  erw [evMap_towerKernelPreUnit_inner l E c b o n
    ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K)]
  rw [levelDiagonalUnit_eq]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.map_comp, Category.assoc]
  have hO : evMap l E n (B := (SpTowerShriek.pull l E b (o.geometry c.i)).obj
        ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K))
        ((o.openOp c.i).derivedAdjunction.unit.app K) ≫
      (pullEvaluationIso l E b o c.i n ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K)).hom =
      (SpTowerShriek.comparisonLevelOpenAdjunction l E b c.i n).unit.app
          ((SpTowerShriek.Ev l E X n).obj K) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).map
          (openEvaluationIso l E c b o n K).inv := by
    rw [← cancel_mono ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i).map
      (openEvaluationIso l E c b o n K).hom), Category.assoc, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    exact evMap_openUnit l E c b o n K
  rw [map_unit_naturality_assoc (levelGeometryAdjunction l E n c.selfGraph)
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor,
    map_unit_naturality_assoc (levelGeometryAdjunction l E n c.selfGraph)
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor]
  erw [evMap_adjunction_unit_assoc l E b o (pullback.snd c.g e) n
    ((SpTowerShriek.pull l E b (o.geometry c.i)).obj
      ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K))]
  rw [(levelGeometryAdjunction l E n (pullback.snd c.g e)).unit_naturality_assoc]
  simp only [reassoc_of% hO]
  congr 1
  exact levelDiagonalUnitTail_naturality_assoc l E c n (openEvaluationIso l E c b o n K).inv _


theorem realizationConjugateEvaluationIso_eq {T T' : Scheme.{u}} (n : ℕ)
    {Φ : SpTowerShriek.D l E T' ⥤ SpTowerShriek.D l E T}
    {φ : proEtaleDerivedCategory T' (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory T (SpTowerShriek.R l E n)}
    (e : Φ ⋙ SpTowerShriek.Ev l E T n ≅ SpTowerShriek.Ev l E T' n ⋙ φ) :
    realizationConjugateEvaluationIso l E b q n e =
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (levelComparison l E b q T n).symm ≪≫
            (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (realization l E b T (q.abelian T)).counitIso _ ≪≫
            Functor.leftUnitor _) ≪≫ e) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (levelComparison l E b q T' n) φ := rfl

theorem evMap_eq {T : Scheme.{u}} (n : ℕ) {A B : SpTowerShriek.D l E T} (φ : A ⟶ B) :
    evMap l E n φ = (SpTowerShriek.Ev l E T n).map φ := rfl

theorem pushEvaluationIso_hom {T T' : Scheme.{u}} (f : T' ⟶ T) (n : ℕ)
    (N : SpTowerShriek.D l E T') :
    (pushEvaluationIso l E b o f n N).hom = ((o.geometry f).pushEvaluation n).hom.app N := rfl

theorem pullEvaluationIso_hom {T T' : Scheme.{u}} (f : T' ⟶ T) (n : ℕ)
    (N : SpTowerShriek.D l E T) :
    (pullEvaluationIso l E b o f n N).hom = ((o.geometry f).pullEvaluation n).hom.app N := rfl

theorem levelComparisonIso_hom {T : Scheme.{u}} (n : ℕ)
    (M : spDerivedCoefficientTowers l E T (q.abelian T)) :
    (levelComparisonIso l E b q n M).hom = (levelComparison l E b q T n).hom.app M := rfl

theorem levelComparisonIso_inv {T : Scheme.{u}} (n : ℕ)
    (M : spDerivedCoefficientTowers l E T (q.abelian T)) :
    (levelComparisonIso l E b q n M).inv = (levelComparison l E b q T n).inv.app M := rfl

theorem towerKernelSourceEvaluationIso_hom_app (n : ℕ)
    (P : spDerivedCoefficientTowers l E (pullback c.g e) (q.abelian _)) :
    (towerKernelSourceEvaluationIso l E c b o q n).hom.app P =
      (levelComparisonIso l E b q n ((towerKernelSource l E c b o q).obj P)).inv ≫
        evMap l E n ((realization l E b X (q.abelian X)).counitIso.hom.app
          ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
            ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj
              ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
                ((realization l E b _ (q.abelian _)).functor.obj P))))) ≫
        (pushEvaluationIso l E b o (pullback.snd c.g e) n
          ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj
            ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
              ((realization l E b _ (q.abelian _)).functor.obj P)))).hom ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          ((pushEvaluationIso l E b o c.selfGraph n
            ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
              ((realization l E b _ (q.abelian _)).functor.obj P))).hom ≫
          (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              c.selfGraph).rightDerivedFunctor.map
            (pullEvaluationIso l E b o c.selfGraph n
              ((realization l E b _ (q.abelian _)).functor.obj P)).hom) ≫
        (levelKernelSource l E c n).map (levelComparisonIso l E b q n P).hom := by
  rw [towerKernelSourceEvaluationIso, realizationConjugateEvaluationIso_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Iso.symm_hom,
    Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.id_comp]
  simp only [evMap_eq, pushEvaluationIso_hom, pullEvaluationIso_hom, levelComparisonIso_hom,
    levelComparisonIso_inv, Functor.map_comp, Functor.comp_map, Functor.comp_obj, Category.assoc]

/-- Level `n` evaluation of a map of towers through the level comparisons. -/
theorem spDerivedCoefficientEvaluation_map_eq {T : Scheme.{u}} (n : ℕ)
    {M N : spDerivedCoefficientTowers l E T (q.abelian T)} (φ : M ⟶ N) :
    (spDerivedCoefficientEvaluation l E T (q.abelian T) n).map φ =
      (levelComparisonIso l E b q n M).inv ≫
        evMap l E n ((realization l E b T (q.abelian T)).functor.map φ) ≫
        (levelComparisonIso l E b q n N).hom := by
  have h := (levelComparison l E b q T n).hom.naturality φ
  rw [levelComparisonIso_inv, levelComparisonIso_hom, evMap_eq]
  erw [h]
  rw [Iso.inv_hom_id_app_assoc]

/-- The realization of the first part of the tower kernel unit. -/
theorem realization_map_towerKernelUnitSource_app
    (M : (spConstructibleTorTowers l E X (q.abelian X)).FullSubcategory) :
    (realization l E b X (q.abelian X)).functor.map ((towerKernelUnitSource l E c b o q).app M) =
      (towerKernelPreUnit l E c b o).app ((realization l E b X (q.abelian X)).functor.obj M.obj) ≫
        (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).map
          ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).map
            ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).map
              ((realization l E b _ (q.abelian _)).counitIso.inv.app
                ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
                  ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
                    ((realization l E b X (q.abelian X)).functor.obj M.obj)))))) ≫
        (realization l E b X (q.abelian X)).counitIso.inv.app _ := by
  simp only [towerKernelUnitSource, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.map_comp, Equivalence.fun_inv_map,
    Functor.comp_obj, Functor.id_obj, Category.assoc, Equivalence.functor_unit_comp_assoc,
    Equivalence.counitIso_inv_hom_id_app_assoc]
  rfl

theorem evMap_id {T : Scheme.{u}} (n : ℕ) (A : SpTowerShriek.D l E T) :
    evMap l E n (𝟙 A) = 𝟙 _ :=
  (SpTowerShriek.Ev l E T n).map_id A

@[reassoc]
theorem evMap_inv_hom_id_app {T : Scheme.{u}} (n : ℕ) {C : Type*} [Category* C]
    {F G : C ⥤ SpTowerShriek.D l E T} (α : F ≅ G) (Z : C) :
    evMap l E n (α.inv.app Z) ≫ evMap l E n (α.hom.app Z) = 𝟙 _ := by
  rw [← evMap_comp, Iso.inv_hom_id_app, evMap_id]

/-- Naturality of the level `n` evaluation of the source of a diagonal kernel. -/
@[reassoc]
theorem towerKernelSourceLevel_naturality (n : ℕ) {A B : SpTowerShriek.D l E (pullback c.g e)}
    (g : A ⟶ B) :
    evMap l E n ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).map
        ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).map
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).map g))) ≫
      (pushEvaluationIso l E b o (pullback.snd c.g e) n
        ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj B))).hom ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((pushEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj B)).hom ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            c.selfGraph).rightDerivedFunctor.map
          (pullEvaluationIso l E b o c.selfGraph n B).hom) =
    (pushEvaluationIso l E b o (pullback.snd c.g e) n
        ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj A))).hom ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((pushEvaluationIso l E b o c.selfGraph n
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj A)).hom ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            c.selfGraph).rightDerivedFunctor.map
          (pullEvaluationIso l E b o c.selfGraph n A).hom) ≫
      (levelKernelSource l E c n).map (evMap l E n g) := by
  rw [pushEvaluationIso_hom_naturality_assoc, ← Functor.map_comp,
    pushEvaluationIso_hom_naturality_assoc, ← Functor.map_comp,
    pullEvaluationIso_hom_naturality]
  simp only [Functor.map_comp, Functor.comp_map, Category.assoc]

theorem towerKernelPointIso_hom (n : ℕ) (M : spDerivedCoefficientTowers l E X (q.abelian X)) :
    (towerKernelPointIso l E c b o q n M).hom =
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).map
          ((levelOpen l E c b n).map (levelComparisonIso l E b q n M).inv ≫
            (openEvaluationIso l E c b o n _).inv) ≫
        (pullEvaluationIso l E b o (pullback.fst c.g e) n _).inv ≫
        evMap l E n ((realization l E b _ (q.abelian _)).counitIso.inv.app _) ≫
        (levelComparisonIso l E b q n _).hom := by
  simp only [towerKernelPointIso, levelRealizationIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_inv, Iso.app_hom, evMap_eq, levelComparisonIso_hom]

@[reassoc]
theorem levelDiagonalUnit_naturality (n : ℕ)
    {V V' : proEtaleDerivedCategory X (SpTowerShriek.R l E n)} (f : V ⟶ V') :
    f ≫ (levelDiagonalUnit l E c b n).app V' =
      (levelDiagonalUnit l E c b n).app V ≫
        (levelKernelSource l E c n).map
          ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).map
            ((levelOpen l E c b n).map f)) :=
  (levelDiagonalUnit l E c b n).naturality f

theorem towerKernelUnitSource_evaluation (n : ℕ)
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerKernelUnitSource l E c b o q).app ⟨M, hM⟩) ≫
      (towerKernelSourceEvaluationIso l E c b o q n).hom.app _ =
    (levelDiagonalUnit l E c b n).app
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) ≫
      (levelKernelSource l E c n).map (towerKernelPointIso l E c b o q n M).hom := by
  rw [spDerivedCoefficientEvaluation_map_eq, towerKernelSourceEvaluationIso_hom_app,
    realization_map_towerKernelUnitSource_app, towerKernelPointIso_hom]
  simp only [ObjectProperty.ι_obj, Functor.comp_obj, Category.assoc, Iso.hom_inv_id_assoc,
    evMap_comp]
  erw [evMap_inv_hom_id_app_assoc]
  rw [towerKernelSourceLevel_naturality_assoc, evMap_towerKernelPreUnit_assoc,
    levelDiagonalUnit_naturality_assoc]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]

theorem realizationConjugateEvaluationIso_hom_app {T T' : Scheme.{u}} (n : ℕ)
    {Φ : SpTowerShriek.D l E T' ⥤ SpTowerShriek.D l E T}
    {φ : proEtaleDerivedCategory T' (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory T (SpTowerShriek.R l E n)}
    (e : Φ ⋙ SpTowerShriek.Ev l E T n ≅ SpTowerShriek.Ev l E T' n ⋙ φ)
    (P : spDerivedCoefficientTowers l E T' (q.abelian T')) :
    (realizationConjugateEvaluationIso l E b q n e).hom.app P =
      (levelComparisonIso l E b q n ((realization l E b T (q.abelian T)).inverse.obj
          (Φ.obj ((realization l E b T' (q.abelian T')).functor.obj P)))).inv ≫
        evMap l E n ((realization l E b T (q.abelian T)).counitIso.hom.app
          (Φ.obj ((realization l E b T' (q.abelian T')).functor.obj P))) ≫
        e.hom.app ((realization l E b T' (q.abelian T')).functor.obj P) ≫
        φ.map (levelComparisonIso l E b q n P).hom := by
  rw [realizationConjugateEvaluationIso_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app, Iso.symm_hom,
    Category.id_comp, Category.assoc]
  erw [Category.id_comp]
  simp only [evMap_eq, levelComparisonIso_hom, levelComparisonIso_inv, Functor.comp_obj]

theorem Fcomparison_hom_app (n : ℕ) (K : SpTowerShriek.D l E X) :
    (SpTowerShriek.Fcomparison l E b o c n).hom.app K =
      (pushEvaluationIso l E b o c.g n ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K)).hom ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
          (openEvaluationIso l E c b o n K).hom := by
  simp only [SpTowerShriek.Fcomparison, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp]
  erw [Category.comp_id]
  rfl

@[reassoc]
theorem evMap_towerBaseChange (n : ℕ) (K : SpTowerShriek.D l E c.Z) :
    evMap l E n ((towerBaseChange l E b o e c).app K) ≫
        (pushEvaluationIso l E b o (pullback.snd c.g e) n
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj K)).hom ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
          (pullEvaluationIso l E b o (pullback.fst c.g e) n K).hom =
      (pullEvaluationIso l E b o e n ((SpTowerShriek.push l E b (o.geometry c.g)).obj K)).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
          (pushEvaluationIso l E b o c.g n K).hom ≫
        (levelBaseChange l E e c n).app ((SpTowerShriek.Ev l E c.Z n).obj K) :=
  towerBaseChange_evaluation l E b o e c n K

theorem towerBaseChangeOpenIso_hom_app (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (towerBaseChangeOpenIso l E c b o q).hom.app ⟨M, hM⟩ =
      (towerBaseChange l E b o e c).app ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
        ((realization l E b X (q.abelian X)).functor.obj M)) := rfl

/-- The realization of the last part of the tower kernel unit. -/
theorem realization_map_towerKernelUnitTarget_app
    (M : (spConstructibleTorTowers l E X (q.abelian X)).FullSubcategory) :
    (realization l E b X (q.abelian X)).functor.map ((towerKernelUnitTarget l E c b o q).app M) =
      (realization l E b X (q.abelian X)).counitIso.hom.app
          ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
            ((realization l E b _ (q.abelian _)).functor.obj
              ((realization l E b _ (q.abelian _)).inverse.obj
                ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
                  ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
                    ((realization l E b X (q.abelian X)).functor.obj M.obj)))))) ≫
        (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).map
          ((realization l E b _ (q.abelian _)).counitIso.hom.app
            ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
                ((realization l E b X (q.abelian X)).functor.obj M.obj)))) ≫
        (towerBaseChangeOpenIso l E c b o q).inv.app M ≫
        (SpTowerShriek.pull l E b (o.geometry e)).map
          ((realization l E b Y (q.abelian Y)).counitIso.inv.app
            ((SpTowerShriek.push l E b (o.geometry c.g)).obj
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
                ((realization l E b X (q.abelian X)).functor.obj M.obj)))) ≫
        (realization l E b X (q.abelian X)).counitIso.inv.app
          ((SpTowerShriek.pull l E b (o.geometry e)).obj
            ((realization l E b Y (q.abelian Y)).functor.obj
              ((realization l E b Y (q.abelian Y)).inverse.obj
                ((SpTowerShriek.push l E b (o.geometry c.g)).obj
                  ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
                    ((realization l E b X (q.abelian X)).functor.obj M.obj)))))) := by
  simp only [towerKernelUnitTarget, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.map_comp, Equivalence.fun_inv_map,
    Functor.comp_obj, Functor.id_obj, ObjectProperty.ι_obj, Category.assoc,
    Equivalence.counitIso_inv_hom_id_app_assoc]

theorem towerKernelPointIso_inv (n : ℕ) (M : spDerivedCoefficientTowers l E X (q.abelian X)) :
    (towerKernelPointIso l E c b o q n M).inv =
      (levelComparisonIso l E b q n _).inv ≫
        evMap l E n ((realization l E b _ (q.abelian _)).counitIso.hom.app _) ≫
        (pullEvaluationIso l E b o (pullback.fst c.g e) n _).hom ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).map
          ((openEvaluationIso l E c b o n _).hom ≫
            (levelOpen l E c b n).map (levelComparisonIso l E b q n M).hom) := by
  simp only [towerKernelPointIso, levelRealizationIso, Iso.trans_inv, Functor.mapIso_inv,
    Iso.symm_inv, Iso.app_inv, Iso.app_hom, evMap_eq, levelComparisonIso_inv, Category.assoc]

/-- The étale pullback of a tower, unfolded through the realization equivalences. -/
theorem etalePullback_obj' {U T : Scheme.{u}} (f : U ⟶ T)
    (N : spDerivedCoefficientTowers l E T (q.abelian T)) :
    (etalePullback l E b o q f).obj N = (realization l E b U (q.abelian U)).inverse.obj
      ((SpTowerShriek.pull l E b (o.geometry f)).obj
        ((realization l E b T (q.abelian T)).functor.obj N)) := rfl

/-- The compactly supported direct image of a tower, unfolded through the realization
equivalences. -/
theorem F_obj' (M : spDerivedCoefficientTowers l E X (q.abelian X)) :
    (F l E b o q c).obj M = (realization l E b Y (q.abelian Y)).inverse.obj
      ((SpTowerShriek.push l E b (o.geometry c.g)).obj
        ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
          ((realization l E b X (q.abelian X)).functor.obj M))) := rfl

@[reassoc]
theorem map_evMap_inv_hom_id_app {T : Scheme.{u}} (n : ℕ) {C : Type*} [Category* C]
    {F G : C ⥤ SpTowerShriek.D l E T} (α : F ≅ G) (Z : C) {D' : Type*} [Category* D']
    (H : proEtaleDerivedCategory T (SpTowerShriek.R l E n) ⥤ D') :
    H.map (evMap l E n (α.inv.app Z)) ≫ H.map (evMap l E n (α.hom.app Z)) = 𝟙 _ := by
  rw [← Functor.map_comp, evMap_inv_hom_id_app, CategoryTheory.Functor.map_id]

@[reassoc]
theorem evMap_towerBaseChangeOpenIso_inv (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) (n : ℕ) :
    evMap l E n ((towerBaseChangeOpenIso l E c b o q).inv.app ⟨M, hM⟩) ≫
      (pullEvaluationIso l E b o e n ((SpTowerShriek.push l E b (o.geometry c.g)).obj
        ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
          ((realization l E b X (q.abelian X)).functor.obj M)))).hom ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
        (pushEvaluationIso l E b o c.g n ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
          ((realization l E b X (q.abelian X)).functor.obj M))).hom ≫
      (levelBaseChange l E e c n).app ((SpTowerShriek.Ev l E c.Z n).obj
        ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
          ((realization l E b X (q.abelian X)).functor.obj M))) =
    (pushEvaluationIso l E b o (pullback.snd c.g e) n
        ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
            ((realization l E b X (q.abelian X)).functor.obj M)))).hom ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (pullback.snd c.g e)).rightDerivedFunctor.map
        (pullEvaluationIso l E b o (pullback.fst c.g e) n
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
            ((realization l E b X (q.abelian X)).functor.obj M))).hom := by
  rw [← evMap_towerBaseChange, ← towerBaseChangeOpenIso_hom_app l E c b o q M hM,
    ← evMap_comp_assoc, Iso.inv_hom_id_app, evMap_id]
  exact Category.id_comp _

/-- The level `n` compactly supported direct image of a map is `g_*` of its extension by zero. -/
theorem finiteF_map (n : ℕ)
    {V V' : proEtaleDerivedCategory X (SpTowerShriek.R l E n)} (f : V ⟶ V') :
    (SpTowerShriek.finiteF l E b c n).map f =
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
        ((levelOpen l E c b n).map f) := rfl

@[reassoc]
theorem levelBaseChange_naturality₂ (n : ℕ)
    {V V' V'' : proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n)} (f : V ⟶ V') (g : V' ⟶ V'') :
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map f) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map g) ≫
      (levelBaseChange l E e c n).app V'' =
    (levelBaseChange l E e c n).app V ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).map f) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
            (pullback.fst c.g e)).map g) := by
  have h := (levelBaseChange l E e c n).naturality (f ≫ g)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h
  exact h

/-- Level formula for the last part of the tower kernel unit, before the twist. -/
theorem towerKernelUnitTarget_evaluation_untwisted (n : ℕ)
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerKernelUnitTarget l E c b o q).app ⟨M, hM⟩) ≫
      (etalePullbackEvaluationNatIso l E b o q e n).hom.app ((F l E b o q c).obj M) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
        ((compactSupportEvaluationIso l E b o q c n).hom.app M) ≫
      (levelBaseChange l E e c n).app
        ((levelOpen l E c b n).obj ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M)) =
    (realizationConjugateEvaluationIso l E b q n
        ((o.geometry (pullback.snd c.g e)).pushEvaluation n)).hom.app
        ((realization l E b _ (q.abelian _)).inverse.obj
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
            ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
              ((realization l E b X (q.abelian X)).functor.obj M)))) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        (towerKernelPointIso l E c b o q n M).inv := by
  simp only [spDerivedCoefficientEvaluation_map_eq, realization_map_towerKernelUnitTarget_app,
    etalePullbackEvaluationNatIso, compactSupportEvaluationIso,
    realizationConjugateEvaluationIso_hom_app, towerKernelPointIso_inv, Fcomparison_hom_app]
  simp only [etalePullback_obj', F_obj', ObjectProperty.ι_obj, Functor.comp_obj, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_map_assoc, evMap_comp, Functor.map_comp,
    ← pullEvaluationIso_hom, ← pushEvaluationIso_hom]
  simp only [evMap_inv_hom_id_app_assoc, pullEvaluationIso_hom_naturality_assoc,
    map_evMap_inv_hom_id_app_assoc, finiteF_map, levelBaseChange_naturality₂,
    evMap_towerBaseChangeOpenIso_inv_assoc]
  erw [pushEvaluationIso_hom_naturality_assoc l E b o (pullback.snd c.g e) n
    ((realization l E b _ (q.abelian _)).counitIso.hom.app
      ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
        ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
          ((realization l E b X (q.abelian X)).functor.obj M))))]
  rfl

/-- Level `n` evaluation of the Tate twist followed by the shift by two. -/
noncomputable def towerTwistShiftEvaluationIso (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X}
    (t : Twisting l E ch) (n : ℕ) :
    (towerTwist l E b q t ⋙ shiftFunctor _ (2 : ℤ)) ⋙
        spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E X (q.abelian X) n ⋙ levelTwistShift l E hX ch n :=
  letI := (levelTwist_exact l E hX ch n).1
  letI := (levelTwist_exact l E hX ch n).2.1
  letI := (levelTwist_exact l E hX ch n).2.2
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).commShiftIso (2 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (towerTwistEvaluationIso l E b q hX t n) _ ≪≫
    Functor.associator _ _ _

theorem twistedPullbackEvaluationIso_hom_app (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X}
    (t : Twisting l E ch) (n : ℕ) (N : spDerivedCoefficientTowers l E Y (q.abelian Y)) :
    (twistedPullbackEvaluationIso l E b o q e hX t n).hom.app N =
      (towerTwistShiftEvaluationIso l E b q hX t n).hom.app ((etalePullback l E b o q e).obj N) ≫
        (levelTwistShift l E hX ch n).map
          ((etalePullbackEvaluationNatIso l E b o q e n).hom.app N) := by
  simp only [twistedPullbackEvaluationIso, towerTwistShiftEvaluationIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.id_comp]
  rfl

theorem towerKernelTargetEvaluationIso_hom_app (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X}
    (t : Twisting l E ch) (n : ℕ)
    (P : spDerivedCoefficientTowers l E _ (q.abelian (pullback c.g e))) :
    (towerKernelTargetEvaluationIso l E c b o q hX t n).hom.app P =
      (towerTwistShiftEvaluationIso l E b q hX t n).hom.app
          ((realization l E b X (q.abelian X)).inverse.obj
            ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
              ((realization l E b _ (q.abelian _)).functor.obj P))) ≫
        (levelTwistShift l E hX ch n).map ((realizationConjugateEvaluationIso l E b q n
          ((o.geometry (pullback.snd c.g e)).pushEvaluation n)).hom.app P) := by
  simp only [towerKernelTargetEvaluationIso, towerTwistShiftEvaluationIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id, Category.assoc]
  rfl

theorem levelTwistedPullback_map (hX : IsUnit (l : Γ(X, ⊤))) (ch : Chern l E X) (n : ℕ)
    {V V' : proEtaleDerivedCategory Y (SpTowerShriek.R l E n)} (f : V ⟶ V') :
    (levelTwistedPullback l E e hX ch n).map f =
      (levelTwistShift l E hX ch n).map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map f) := rfl

theorem towerKernelUnitTarget_evaluation (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X}
    (t : Twisting l E ch) (n : ℕ)
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerTwist l E b q t ⋙ shiftFunctor _ (2 : ℤ)).map
          ((towerKernelUnitTarget l E c b o q).app ⟨M, hM⟩)) ≫
      (twistedPullbackEvaluationIso l E b o q e hX t n).hom.app ((F l E b o q c).obj M) ≫
      (levelTwistedPullback l E e hX ch n).map
        ((compactSupportEvaluationIso l E b o q c n).hom.app M) ≫
      (levelTwistShift l E hX ch n).map ((levelBaseChange l E e c n).app
        ((levelOpen l E c b n).obj
          ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M))) =
    (towerKernelTargetEvaluationIso l E c b o q hX t n).hom.app _ ≫
      (levelKernelTarget l E c hX ch n).map (towerKernelPointIso l E c b o q n M).inv := by
  simp only [twistedPullbackEvaluationIso_hom_app, towerKernelTargetEvaluationIso_hom_app,
    levelTwistedPullback_map]
  have h : (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerTwist l E b q t ⋙ shiftFunctor _ (2 : ℤ)).map
          ((towerKernelUnitTarget l E c b o q).app ⟨M, hM⟩)) ≫
      (towerTwistShiftEvaluationIso l E b q hX t n).hom.app
        ((etalePullback l E b o q e).obj ((F l E b o q c).obj M)) =
      (towerTwistShiftEvaluationIso l E b q hX t n).hom.app _ ≫
        (levelTwistShift l E hX ch n).map
          ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
            ((towerKernelUnitTarget l E c b o q).app ⟨M, hM⟩)) :=
    (towerTwistShiftEvaluationIso l E b q hX t n).hom.naturality
      ((towerKernelUnitTarget l E c b o q).app ⟨M, hM⟩)
  simp only [Category.assoc]
  have h' := fun {Z} (k : _ ⟶ Z) ↦ congrArg (· ≫ k) h
  simp only [Category.assoc] at h'
  rw [h']
  simp only [← Functor.map_comp]
  erw [towerKernelUnitTarget_evaluation_untwisted l E c b o q n M hM]
  rw [Functor.map_comp]
  rfl

/-- Composing three commutative squares. -/
private theorem comp_eq_of_squares {C : Type*} [Category* C]
    {A B B' Cc C' P Q : C} (S : A ⟶ B) (K : B ⟶ Cc) (T : Cc ⟶ Q) (s : B ⟶ B') (t : Cc ⟶ C')
    (D : A ⟶ P) (ks : P ⟶ B') (kn' : B' ⟶ C') (kn : P ⟶ Q) (kt : Q ⟶ C') (kti : C' ⟶ Q)
    (h₁ : S ≫ s = D ≫ ks) (h₂ : T = t ≫ kti) (h₃ : K ≫ t = s ≫ kn') (h₄ : ks ≫ kn' = kn ≫ kt)
    (h₅ : kt ≫ kti = 𝟙 _) : S ≫ K ≫ T = D ≫ kn := by
  rw [h₂, reassoc_of% h₃, reassoc_of% h₁, reassoc_of% h₄, h₅, Category.comp_id]

/-- **Level formula for the tower kernel unit.** If the diagonal kernel `κ` on towers is given at
level `n` by the level `n` diagonal kernel `κn`, then the level `n` evaluation of the tower kernel
unit, followed by base change, is the level `n` kernel pre-unit of `κn`. -/
theorem towerKernelUnit_evaluation (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X}
    (t : Twisting l E ch) (κ : towerKernelSource l E c b o q ⟶ towerKernelTarget l E c b o q t)
    (n : ℕ) (κn : levelKernelSource l E c n ⟶ levelKernelTarget l E c hX ch n)
    (hκ : ∀ N, (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map (κ.app N) ≫
        (towerKernelTargetEvaluationIso l E c b o q hX t n).hom.app N =
      (towerKernelSourceEvaluationIso l E c b o q n).hom.app N ≫
        κn.app ((spDerivedCoefficientEvaluation l E _ (q.abelian _) n).obj N))
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerKernelUnit l E c b o q t κ).app ⟨M, hM⟩) ≫
      (twistedPullbackEvaluationIso l E b o q e hX t n).hom.app ((F l E b o q c).obj M) ≫
      (levelTwistedPullback l E e hX ch n).map
        ((compactSupportEvaluationIso l E b o q c n).hom.app M) ≫
      (levelTwistShift l E hX ch n).map ((levelBaseChange l E e c n).app
        ((levelOpen l E c b n).obj
          ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M))) =
    levelKernelPreUnit l E c b hX ch n κn
      ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) := by
  have h₁ := towerKernelUnitSource_evaluation l E c b o q n M hM
  have h₂ := towerKernelUnitTarget_evaluation l E c b o q hX t n M hM
  have h₃ := hκ (((realization l E b _ (q.abelian _)).inverse.obj
    ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
      ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
        ((realization l E b X (q.abelian X)).functor.obj M)))))
  have h₄ := κn.naturality (towerKernelPointIso l E c b o q n M).hom
  simp only [towerKernelUnit, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, Category.assoc]
  exact comp_eq_of_squares _ _ _ _ _ _ _ _ _ _ _ h₁ (by simpa only [Category.assoc] using h₂) h₃ h₄
    (by rw [← Functor.map_comp, Iso.hom_inv_id]; exact CategoryTheory.Functor.map_id _ _)

/-- Invertibility of the level `n` base change map on level `n` extensions by zero transports
along isomorphisms. -/
theorem isIso_levelBaseChange_app_levelOpen_of_iso (n : ℕ)
    {A B : proEtaleDerivedCategory X (SpTowerShriek.R l E n)} (f : A ≅ B)
    (h : IsIso ((levelBaseChange l E e c n).app ((levelOpen l E c b n).obj A))) :
    IsIso ((levelBaseChange l E e c n).app ((levelOpen l E c b n).obj B)) :=
  (NatTrans.isIso_app_iff_of_iso _ ((levelOpen l E c b n).mapIso f)).1 h

include o in
/-- The level `n` base change map is invertible on the level `n` extension by zero of the level
`n` evaluation of a constructible tower. -/
theorem isIso_levelBaseChange_app_levelOpen (n : ℕ)
    {M : spDerivedCoefficientTowers l E X (q.abelian X)}
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    IsIso ((levelBaseChange l E e c n).app
      ((levelOpen l E c b n).obj
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M))) := by
  refine isIso_levelBaseChange_app_levelOpen_of_iso l E c b n (levelComparisonIso l E b q n M) ?_
  refine (NatTrans.isIso_app_iff_of_iso _ (openEvaluationIso l E c b o n _)).1 ?_
  have := isIso_towerBaseChange_app_openD l E c b o q hM
  exact (isIso_evaluation_towerBaseChange_app_iff l E b o e c n _).1 inferInstance

/-- The unit `ev_n (L_n K) ≅ K` of the extension from level `n`, as an isomorphism of level `n`
complexes. -/
def levelExtensionEvaluationIso {T : Scheme.{u}} (n : ℕ)
    (K : proEtaleDerivedCategory T (SpTowerShriek.R l E n)) :
    @Iso (proEtaleDerivedCategory T (SpTowerShriek.R l E n)) _
      ((spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj
        ((spDerivedCoefficientLevelExtension l E T (q.abelian T) n).obj K)) K :=
  (spDerivedCoefficientLevelExtensionCompEvaluationIso l E T (q.abelian T) n).app K

include o q in
/-- The level `n` base change map is invertible on the level `n` extension by zero of every
constructible complex of finite Tor dimension. -/
theorem isIso_levelBaseChange_app_levelOpen_of_constructible (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] (n : ℕ)
    {K : proEtaleDerivedCategory X (SpTowerShriek.R l E n)}
    (hK : spFiniteConstructibleTor X (SpTowerShriek.R l E n) K) :
    IsIso ((levelBaseChange l E e c n).app ((levelOpen l E c b n).obj K)) :=
  isIso_levelBaseChange_app_levelOpen_of_iso l E c b n (levelExtensionEvaluationIso l E b q n K)
    (isIso_levelBaseChange_app_levelOpen l E c b o q n
      (spConstructibleTorTowers_levelExtension_obj l E (q.abelian X) k n K hK))

/-- **Level formula for the kernel unit, unit form.** If the level `n` kernel pre-unit of a level
`n` diagonal kernel realizing `κ` is `U` followed by base change, then the level `n` evaluation of
the tower kernel unit of `κ` (with the twisted pullback formed along any `f = e`) is `U`. -/
theorem levelFormula_towerKernelUnit {f : X ⟶ Y} (h : e = f) (hX : IsUnit (l : Γ(X, ⊤)))
    {ch : Chern l E X} (t : Twisting l E ch)
    (κ : towerKernelSource l E c b o q ⟶ towerKernelTarget l E c b o q t)
    (n : ℕ) (κn : levelKernelSource l E c n ⟶ levelKernelTarget l E c hX ch n)
    (hκ : ∀ N, (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map (κ.app N) ≫
        (towerKernelTargetEvaluationIso l E c b o q hX t n).hom.app N =
      (towerKernelSourceEvaluationIso l E c b o q n).hom.app N ≫
        κn.app ((spDerivedCoefficientEvaluation l E _ (q.abelian _) n).obj N))
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M)
    (U : (spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M ⟶
      (levelTwistedPullback l E f hX ch n).obj ((SpTowerShriek.finiteF l E b c n).obj
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M)))
    (hU : levelKernelPreUnit l E c b hX ch n κn
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) =
      U ≫ (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hX ch n) h.symm)).app _ ≫
        (levelTwistShift l E hX ch n).map ((levelBaseChange l E e c n).app
          ((levelOpen l E c b n).obj
            ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M)))) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerKernelUnit l E c b o q t κ ≫
          Functor.whiskerLeft (inclusion l E b q X ⋙ F l E b o q c)
          (eqToHom (congrArg (fun f ↦ twistedPullback l E b o q f t) h))).app ⟨M, hM⟩) ≫
      (twistedPullbackEvaluationIso l E b o q f hX t n).hom.app ((F l E b o q c).obj M) ≫
      (levelTwistedPullback l E f hX ch n).map
        ((compactSupportEvaluationIso l E b o q c n).hom.app M) = U := by
  subst h
  have := isIso_levelBaseChange_app_levelOpen l E c b o q n hM
  have key := towerKernelUnit_evaluation l E c b o q hX t κ n κn hκ M hM
  rw [hU] at key
  simp only [eqToHom_refl, NatTrans.id_app, Category.id_comp] at key
  simp only [← Category.assoc] at key
  rw [cancel_mono] at key
  simpa using key

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
