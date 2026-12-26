/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SemilinearDerivedCalculus
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerClasses.TensorCoordinates.TowerClassTensorComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTwisting
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersOpen
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.SiteTensorPureTensors
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Tate.TateTwistFiniteLocallyFree
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Coefficient.CoefficientTwistsDetailed
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Finite.FiniteLineTensorConditions

/-!
# Levels of Tate twists of coefficient towers

The Tate twist of coefficient towers on a scheme `T` is the derived functor of the tensor
product with the Tate line on the vertical sequence site. Evaluation at level `n` commutes with
site tensor products, so the level `n` evaluation of a twisted tower is the tensor product of the
level `n` evaluation with the level `n` Tate line. When `ℓ` is invertible on `T`, this line is
locally free of rank one, hence tensoring with it is exact and preserves constructibility and
Tor amplitude. Therefore the Tate twist preserves constructible finite-Tor towers.

## Main definitions

* `WeilConjectures.SemilinearSections.evaluationSiteTensorRightIso`: level evaluation of a site
  tensor product of systems is the site tensor product of the level evaluations.
* `AlgebraicGeometry.ProEtale.SpTowerClasses.levelTwist`: tensor with the level `n` Tate line.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistLevelIso`: the level `n` evaluation of a
  twisted tower is the level `n` twist of its level `n` evaluation.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.lineModule_evaluation_isFiniteLocallyFreeOfRank_one`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.spConstructibleTorTowers_realization_twist`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe c v r m u

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.SemilinearSections

open AlgebraicGeometry.ProEtale.SpTowerClasses

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  [EssentiallySmall.{max c v r} C]
  (B : ℕ → Sheaf J CommRingCat.{max c v r}) (τ : ∀ n : ℕ, B (n + 1) ⟶ B n)

/-- Evaluation at level `n` of the site tensor product of two systems is the site tensor
product of their evaluations. -/
def evaluationSiteTensorIso (n : ℕ) (N M : Systems.{c, v, max c v r} J B τ) :
    (evaluation.{c, v, max c v r} J B τ n).obj
        ((SheafOfModules.siteSheafTensorRight (A := systemRing.{c, v, max c v r} J B τ) N).obj
          M) ≅
      (SheafOfModules.siteSheafTensorRight (A := B n)
        ((evaluation.{c, v, max c v r} J B τ n).obj N)).obj
          ((evaluation.{c, v, max c v r} J B τ n).obj M) :=
  (evaluation.{c, v, max c v r} J B τ n).mapIso
      ((TensorCoordinates.siteTensorIso.{c, v, r} (coefficientSequenceTopology J)
        (systemRing.{c, v, max c v r} J B τ) N).app M) ≪≫
    ordinaryEvaluationTensor.{c, v, r} J B τ n M N ≪≫
    ((TensorCoordinates.siteTensorIso.{c, v, r} J (B n)
      ((evaluation.{c, v, max c v r} J B τ n).obj N)).app
        ((evaluation.{c, v, max c v r} J B τ n).obj M)).symm

/-- `evaluationSiteTensorIso` is the identity on local pure tensors. -/
theorem evaluationSiteTensorIso_hom_tmul (n : ℕ) (N M : Systems.{c, v, max c v r} J B τ)
    (U : Cᵒᵖ) (x : M.val.obj (op (n, U.unop))) (y : N.val.obj (op (n, U.unop))) :
    (evaluationSiteTensorIso.{c, v, r} J B τ n N M).hom.val.app U
        (SheafOfModules.siteSheafTensorTmul M N (op (n, U.unop)) x y) =
      SheafOfModules.siteSheafTensorTmul ((evaluation.{c, v, max c v r} J B τ n).obj M)
        ((evaluation.{c, v, max c v r} J B τ n).obj N) U x y := by
  have h₁ := TensorCoordinates.siteTensorIso_pure.{c, v, r} (coefficientSequenceTopology J)
    (systemRing.{c, v, max c v r} J B τ) M N (op (n, U.unop)) x y
  have h₂ := (ordinaryEvaluationTensor_existsUnique.{c, v, r} J B τ n).exists.choose_spec M N U
    x y x y _ HEq.rfl HEq.rfl HEq.rfl
  have h₃ := TensorCoordinates.siteTensorIso_pure.{c, v, r} J (B n)
    ((evaluation.{c, v, max c v r} J B τ n).obj M)
    ((evaluation.{c, v, max c v r} J B τ n).obj N) U x y
  have h₄ := congrArg (fun k ↦ k.val.app U
      (SheafOfModules.siteSheafTensorTmul ((evaluation.{c, v, max c v r} J B τ n).obj M)
        ((evaluation.{c, v, max c v r} J B τ n).obj N) U x y))
    ((TensorCoordinates.siteTensorIso.{c, v, r} J (B n)
      ((evaluation.{c, v, max c v r} J B τ n).obj N)).app
        ((evaluation.{c, v, max c v r} J B τ n).obj M)).hom_inv_id
  dsimp only at h₄
  exact (congrArg (fun z ↦ ((TensorCoordinates.siteTensorIso.{c, v, r} J (B n)
    ((evaluation.{c, v, max c v r} J B τ n).obj N)).app
      ((evaluation.{c, v, max c v r} J B τ n).obj M)).inv.val.app U
        ((ordinaryEvaluationTensor.{c, v, r} J B τ n M N).hom.val.app U z)) h₁).trans
    ((congrArg (fun z ↦ ((TensorCoordinates.siteTensorIso.{c, v, r} J (B n)
      ((evaluation.{c, v, max c v r} J B τ n).obj N)).app
        ((evaluation.{c, v, max c v r} J B τ n).obj M)).inv.val.app U z)
      (h₂.trans h₃.symm)).trans h₄)

/-- Evaluation at level `n` intertwines the site tensor product by a system with the site tensor
product by its evaluation. -/
def evaluationSiteTensorRightIso (n : ℕ) (N : Systems.{c, v, max c v r} J B τ) :
    SheafOfModules.siteSheafTensorRight (A := systemRing.{c, v, max c v r} J B τ) N ⋙
        evaluation.{c, v, max c v r} J B τ n ≅
      evaluation.{c, v, max c v r} J B τ n ⋙
        SheafOfModules.siteSheafTensorRight (A := B n)
          ((evaluation.{c, v, max c v r} J B τ n).obj N) :=
  NatIso.ofComponents (evaluationSiteTensorIso.{c, v, r} J B τ n N) fun {M M'} f ↦ by
    rw [← cancel_epi (evaluationSiteTensorIso.{c, v, r} J B τ n N M).inv, Iso.inv_hom_id_assoc]
    apply SheafOfModules.siteSheafTensorRight_obj_hom_ext
    intro U x y
    have e₁ := evaluationSiteTensorIso_hom_tmul.{c, v, r} J B τ n N M U x y
    have e₂ := congrArg (fun k ↦ k.val.app U
        (SheafOfModules.siteSheafTensorTmul M N (op (n, U.unop)) x y))
      (evaluationSiteTensorIso.{c, v, r} J B τ n N M).hom_inv_id
    have e₃ := SheafOfModules.siteSheafTensorRight_map_tmul N f (op (n, U.unop)) x y
    have e₄ := evaluationSiteTensorIso_hom_tmul.{c, v, r} J B τ n N M' U
      (f.val.app (op (n, U.unop)) x) y
    have e₅ := SheafOfModules.siteSheafTensorRight_map_tmul
      ((evaluation.{c, v, max c v r} J B τ n).obj N)
      ((evaluation.{c, v, max c v r} J B τ n).map f) U x y
    dsimp only at e₂
    exact (congrArg (fun t ↦ (evaluationSiteTensorIso.{c, v, r} J B τ n N M').hom.val.app U
        (((evaluation.{c, v, max c v r} J B τ n).map
          ((SheafOfModules.siteSheafTensorRight N).map f)).val.app U t))
      ((congrArg (fun t ↦ (evaluationSiteTensorIso.{c, v, r} J B τ n N M).inv.val.app U t)
        e₁.symm).trans e₂)).trans
      ((congrArg (fun t ↦ (evaluationSiteTensorIso.{c, v, r} J B τ n N M').hom.val.app U t)
        e₃).trans (e₄.trans e₅.symm))

end WeilConjectures.SemilinearSections

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- If `ℓ` is invertible on `T`, every level of the Tate line of Chern data on `T` is locally
free of rank one. -/
theorem lineModule_evaluation_isFiniteLocallyFreeOfRank_one {T : Scheme.{u}}
    (hT : IsUnit (l : Γ(T, ⊤))) (c : Chern l E T) (n : ℕ) :
    ((SpTowerShriek.ev l E T n).obj (lineModule l E c)).IsFiniteLocallyFreeOfRank 1 := by
  have hres (x : T) : IsUnit (l : T.residueField x) := by
    simpa using hT.map (T.presheaf.germ ⊤ x trivial ≫ T.residue x).hom
  let (x : T) : Invertible (l : T.residueField x) := (hres x).invertible
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := Scheme.tateTwist_finite_locallyFree T l
  obtain ⟨a, -, hL, -⟩ := h (FiniteRing l E n) n fun z ↦ by
    apply ULift.down_injective
    have h := coefficient_annihilates l E n
    simp only [Nat.cast_pow] at h
    simp [nsmul_eq_mul, h]
  obtain rfl : a = finiteScalar l E n := Subsingleton.elim _ _
  exact SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso (lineEvaluation l E c n).symm

/-- Tensor product with the level `n` Tate line of Chern data, on module sheaves over the level
`n` coefficient ring. -/
abbrev levelTwist {T : Scheme.{u}} (c : Chern l E T) (n : ℕ) :
    Scheme.proEtaleRingModules T (SpTowerShriek.B l E T n) ⥤
      Scheme.proEtaleRingModules T (SpTowerShriek.B l E T n) :=
  SheafOfModules.siteSheafTensorRight (A := SpTowerShriek.B l E T n)
    ((SpTowerShriek.ev l E T n).obj (lineModule l E c))

/-- If `ℓ` is invertible on `T`, tensor product with the level `n` Tate line is exact. -/
theorem levelTwist_exact {T : Scheme.{u}} (hT : IsUnit (l : Γ(T, ⊤))) (c : Chern l E T)
    (n : ℕ) :
    (levelTwist l E c n).Additive ∧ PreservesFiniteLimits (levelTwist l E c n) ∧
      PreservesFiniteColimits (levelTwist l E c n) :=
  have := lineModule_evaluation_isFiniteLocallyFreeOfRank_one l E hT c n
  WeilConjectures.coefficientTwistLine_exact T
    ((SpTowerShriek.ev l E T n).obj (lineModule l E c)) 1

/-- Evaluation at level `n` intertwines the line twist of systems with the level `n`
line twist. -/
def twistEvaluationIso {T : Scheme.{u}} {c : Chern l E T} (t : Twisting l E c) (n : ℕ) :
    t.equivalence.functor ⋙ SpTowerShriek.ev l E T n ≅
      SpTowerShriek.ev l E T n ⋙ levelTwist l E c n :=
  Functor.isoWhiskerRight (eqToIso t.forward) _ ≪≫
    WeilConjectures.SemilinearSections.evaluationSiteTensorRightIso.{u + 1, u, u + 1}
      (Scheme.ProEt.topology T) (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T) n
      (lineModule l E c)

end AlgebraicGeometry.ProEtale.SpTowerClasses

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The level `n` evaluation of the Tate twist of a tower is the tensor product of the level `n`
evaluation with the level `n` Tate line. -/
def twistLevelIso (b : SpTowerShriek.Base l E) (q : Coordinates l E b) {T : Scheme.{u}}
    (hT : IsUnit (l : Γ(T, ⊤))) {c : Chern l E T} (t : Twisting l E c) (n : ℕ)
    (K : spDerivedCoefficientTowers l E T (q.abelian T)) :
    letI := (levelTwist_exact l E hT c n).1
    letI := (levelTwist_exact l E hT c n).2.1
    letI := (levelTwist_exact l E hT c n).2.2
    (spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj
        ((realization l E b T (q.abelian T)).inverse.obj
          ((t.T l E).obj ((realization l E b T (q.abelian T)).functor.obj K))) ≅
      (levelTwist l E c n).mapDerivedCategory.obj
        ((spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj K) :=
  letI := (levelTwist_exact l E hT c n).1
  letI := (levelTwist_exact l E hT c n).2.1
  letI := (levelTwist_exact l E hT c n).2.2
  ((levelComparison l E b q T n).app _).symm ≪≫
    (SpTowerShriek.Ev l E T n).mapIso ((realization l E b T (q.abelian T)).counitIso.app _) ≪≫
    ((Functor.mapDerivedCategoryCompIso t.equivalence.functor (SpTowerShriek.ev l E T n) ≪≫
      Functor.mapDerivedCategoryNatIso (twistEvaluationIso l E t n) ≪≫
      (Functor.mapDerivedCategoryCompIso (SpTowerShriek.ev l E T n)
        (levelTwist l E c n)).symm).app _) ≪≫
    (levelTwist l E c n).mapDerivedCategory.mapIso ((levelComparison l E b q T n).app K)

/-- If `ℓ` is invertible on `T`, the Tate twist of coefficient towers preserves constructible
finite-Tor towers, with the same uniform cohomological and Tor intervals. -/
theorem spConstructibleTorTowers_realization_twist (b : SpTowerShriek.Base l E)
    (q : Coordinates l E b) {T : Scheme.{u}} (hT : IsUnit (l : Γ(T, ⊤)))
    {c : SpTowerClasses.Chern l E T} (t : SpTowerClasses.Twisting l E c)
    {K : spDerivedCoefficientTowers l E T (q.abelian T)}
    (hK : spConstructibleTorTowers l E T (q.abelian T) K) :
    spConstructibleTorTowers l E T (q.abelian T)
      ((realization l E b T (q.abelian T)).inverse.obj
        ((t.T l E).obj ((realization l E b T (q.abelian T)).functor.obj K))) := by
  obtain ⟨hlev, a₁, a₂, c₁, d₁, ha, hcd, hbd⟩ := hK
  refine ⟨fun n ↦ ?_, a₁, a₂, c₁, d₁, ha, hcd, fun n ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  all_goals
    let := (levelTwist_exact l E hT c n).1
    let := (levelTwist_exact l E hT c n).2.1
    let := (levelTwist_exact l E hT c n).2.2
    have := lineModule_evaluation_isFiniteLocallyFreeOfRank_one l E hT c n
  · exact spFiniteConstructibleTor_of_iso _ (twistLevelIso l E b q hT t n K).symm
      (spFiniteConstructibleTor_mapDerivedCategory (levelTwist l E c n)
        (WeilConjectures.finiteLineTensor_conditions T _ _).2.1
        (WeilConjectures.finiteLineTensor_conditions T _ _).2.2 (hlev n))
  · exact (Functor.isZero_homologyFunctor_mapDerivedCategory_obj
      (levelTwist l E c n) ((hbd n).1 i hi)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (twistLevelIso l E b q hT t n K))
  · exact ((WeilConjectures.finiteLineTensor_conditions T _ _).2.2 _ _ _ (hbd n).2).of_iso
      (twistLevelIso l E b q hT t n K).symm

end AlgebraicGeometry.ProEtale.SpTowerCalculus
