/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwist
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistLevels
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOrigin
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Reduction.ReductionCtfProperAdjoint
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityOpenFiniteTor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersPullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.ProjectiveSpace
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Finite.FiniteLineTensorConditions

/-!
# Levels of the twisted pullback and of compact support for the projective line

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible, and `G = q^*(-)(1)[2]` the twisted pullback of towers
(`AlgebraicGeometry.ProEtale.SpTowerCalculus.twistedPullback`). We identify the level `n`
evaluations of `G` and of compact support `Rq_{*,•}` with the corresponding finite functors on
pro-étale complexes of `O_E/ℓ^{n+1}`-modules, and restrict these to constructible complexes of
finite Tor dimension.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelwiseConstructibleTowers`: the towers whose
  levels are constructible of finite Tor dimension.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistedPullback`: level `n` of `G`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistedPullbackEvaluationIso`: level `n`
  evaluation of `G` is level `n` of `G` applied to the level `n` evaluation.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.compactSupportEvaluationIso`: the same for
  compact support on towers.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.projectiveLineLevelSupport`,
  `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistedPullbackCtf`: the level `n` functors
  on constructible complexes of finite Tor dimension.

The trace counit `Rq_{*,•} (G K) ⟶ K` and the diagonal unit `M ⟶ G (Rq_{*,•} M)`, computed level
by level by adjunctions of these finite functors, are
`AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_projectiveLine` in
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTraceCounit` and
`AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_diagonalUnit_projectiveLine` in
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnit`.

## Implementation details

The functors on constructible complexes are built with `ObjectProperty.lift`: level `n` compact
support preserves them by `spFiniteConstructibleTor_reductionCompactSupport_of_isProper`, and the
level `n` twisted pullback since the level `n` Tate line is locally free of rank one.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- A functor on towers conjugated by the realization equivalences commutes with level `n`
evaluation as soon as the conjugated functor on strict systems does. -/
def realizationConjugateEvaluationIso (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    {X Y : Scheme.{u}} (n : ℕ) {Φ : SpTowerShriek.D l E Y ⥤ SpTowerShriek.D l E X}
    {φ : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory X (SpTowerShriek.R l E n)}
    (e : Φ ⋙ SpTowerShriek.Ev l E X n ≅ SpTowerShriek.Ev l E Y n ⋙ φ) :
    ((realization l E b Y (q.abelian Y)).functor ⋙ Φ ⋙
        (realization l E b X (q.abelian X)).inverse) ⋙
      spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E Y (q.abelian Y) n ⋙ φ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (levelComparison l E b q X n).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (realization l E b X (q.abelian X)).counitIso _ ≪≫
        Functor.leftUnitor _) ≪≫ e) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (levelComparison l E b q Y n) φ

/-- Level `n` of the twisted pullback `f^*(-)(1)[2]`: derived pullback of complexes of
`O_E/ℓ^{n+1}`-modules on the pro-étale site, followed by the tensor product with the level `n`
Tate line of Chern data `c` on `X` and the shift by two. -/
def levelTwistedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : IsUnit (l : Γ(X, ⊤)))
    (c : Chern l E X) (n : ℕ) :
    proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory X (SpTowerShriek.R l E n) :=
  letI := (levelTwist_exact l E hX c n).1
  letI := (levelTwist_exact l E hX c n).2.1
  letI := (levelTwist_exact l E hX c n).2.2
  proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f ⋙
    (levelTwist l E c n).mapDerivedCategory ⋙ shiftFunctor _ (2 : ℤ)

/-- Level `n` evaluation of the Tate twist of towers is the tensor product with the level `n`
Tate line. -/
def towerTwistEvaluationIso (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    {T : Scheme.{u}} (hT : IsUnit (l : Γ(T, ⊤))) {c : Chern l E T} (t : Twisting l E c)
    (n : ℕ) :
    letI := (levelTwist_exact l E hT c n).1
    letI := (levelTwist_exact l E hT c n).2.1
    letI := (levelTwist_exact l E hT c n).2.2
    towerTwist l E b q t ⋙ spDerivedCoefficientEvaluation l E T (q.abelian T) n ≅
      spDerivedCoefficientEvaluation l E T (q.abelian T) n ⋙
        (levelTwist l E c n).mapDerivedCategory :=
  letI := (levelTwist_exact l E hT c n).1
  letI := (levelTwist_exact l E hT c n).2.1
  letI := (levelTwist_exact l E hT c n).2.2
  realizationConjugateEvaluationIso l E b q n
    (Functor.mapDerivedCategoryCompIso t.equivalence.functor (SpTowerShriek.ev l E T n) ≪≫
      Functor.mapDerivedCategoryNatIso (twistEvaluationIso l E t n) ≪≫
      (Functor.mapDerivedCategoryCompIso (SpTowerShriek.ev l E T n)
        (levelTwist l E c n)).symm)

/-- Level `n` evaluation of the pullback of towers is the derived pullback of the level `n`
evaluation. -/
def etalePullbackEvaluationNatIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    etalePullback l E b o q f ⋙ spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E Y (q.abelian Y) n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f :=
  realizationConjugateEvaluationIso l E b q n ((o.geometry f).pullEvaluation n)

/-- Level `n` evaluation of the twisted pullback `f^*(-)(1)[2]` of towers is the level `n`
twisted pullback of the level `n` evaluation. -/
def twistedPullbackEvaluationIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ) :
    twistedPullback l E b o q f t ⋙ spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E Y (q.abelian Y) n ⋙ levelTwistedPullback l E f hX c n :=
  letI := (levelTwist_exact l E hX c n).1
  letI := (levelTwist_exact l E hX c n).2.1
  letI := (levelTwist_exact l E hX c n).2.2
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).commShiftIso (2 : ℤ)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (towerTwistEvaluationIso l E b q hX t n) _ ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etalePullbackEvaluationNatIso l E b o q f n) _ ≪≫
    Functor.associator _ _ _

/-- Level `n` evaluation of compact support on towers is finite compact support of the level
`n` evaluation. -/
def compactSupportEvaluationIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (c : Compactification f) (n : ℕ) :
    F l E b o q c ⋙ spDerivedCoefficientEvaluation l E Y (q.abelian Y) n ≅
      spDerivedCoefficientEvaluation l E X (q.abelian X) n ⋙ SpTowerShriek.finiteF l E b c n :=
  realizationConjugateEvaluationIso l E b q n (SpTowerShriek.Fcomparison l E b o c n)

/-- The towers on `T` whose evaluation at every level `n` is constructible of finite Tor
dimension. -/
def levelwiseConstructibleTowers (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    (T : Scheme.{u}) : ObjectProperty (spDerivedCoefficientTowers l E T (q.abelian T)) :=
  fun K ↦ ∀ n : ℕ, spFiniteConstructibleTor T (SpTowerShriek.R l E n)
    ((spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj K)

/-- Constructible towers are levelwise constructible. -/
theorem levelwiseConstructibleTowers_of_constructible (b : SpTowerShriek.Base l E)
    (q : Coordinates l E b) {T : Scheme.{u}} {K : spDerivedCoefficientTowers l E T (q.abelian T)}
    (hK : spConstructibleTorTowers l E T (q.abelian T) K) :
    levelwiseConstructibleTowers l E b q T K :=
  hK.1

/-- If `ℓ` is invertible on `X`, the level `n` twisted pullback preserves constructible complexes
of finite Tor dimension. -/
theorem spFiniteConstructibleTor_levelTwistedPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hX : IsUnit (l : Γ(X, ⊤))) (c : Chern l E X) (n : ℕ)
    {K : proEtaleDerivedCategory Y (SpTowerShriek.R l E n)}
    (hK : spFiniteConstructibleTor Y (SpTowerShriek.R l E n) K) :
    spFiniteConstructibleTor X (SpTowerShriek.R l E n)
      ((levelTwistedPullback l E f hX c n).obj K) := by
  let := (levelTwist_exact l E hX c n).1
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  have := lineModule_evaluation_isFiniteLocallyFreeOfRank_one l E hX c n
  exact spFiniteConstructibleTor_shift (spFiniteConstructibleTor_mapDerivedCategory
    (levelTwist l E c n) (WeilConjectures.finiteLineTensor_conditions X _ _).2.1
    (WeilConjectures.finiteLineTensor_conditions X _ _).2.2
    (spFiniteConstructibleTor_derivedPullback f hK)) 2

/-- The level `n` twisted pullback on constructible complexes of finite Tor dimension. -/
def levelTwistedPullbackCtf {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : IsUnit (l : Γ(X, ⊤)))
    (c : Chern l E X) (n : ℕ) :
    spFiniteConstructibleTorCategory Y (SpTowerShriek.R l E n) ⥤
      spFiniteConstructibleTorCategory X (SpTowerShriek.R l E n) :=
  ObjectProperty.lift _ ((spFiniteConstructibleTor Y _).ι ⋙ levelTwistedPullback l E f hX c n)
    fun K ↦ spFiniteConstructibleTor_levelTwistedPullback l E f hX c n K.property

section ProjectiveLine

variable (S : Scheme.{u})

/-- The compactification `(𝟙, ℙ¹_S ⟶ S)` of the projective line over `S`. -/
abbrev projectiveLineCompactification :
    Compactification (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S) ≫ ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) :=
  ⟨ℙ(Option (ULift.{u} (Fin 1)); S), ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S, 𝟙 _, rfl,
    inferInstance, inferInstance⟩

/-- Level `n` compact support for the projective line over a separated scheme of finite type
over a field in which `ℓ` is invertible preserves constructible complexes of finite Tor
dimension. -/
theorem spFiniteConstructibleTor_finiteF_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))] (n : ℕ)
    {M : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n)}
    (hM : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) M) :
    spFiniteConstructibleTor S (SpTowerShriek.R l E n)
      ((SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).obj M) := by
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let : P.Over (Spec (.of k)) := ⟨P ↘ S ≫ S ↘ Spec (.of k)⟩
  have : (P ↘ S).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (P ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (P ↘ S ≫ S ↘ Spec (.of k)))
  have : QuasiCompact (P ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (P ↘ S ≫ S ↘ Spec (.of k)))
  exact spFiniteConstructibleTor_reductionCompactSupport_of_isProper k _ (P ↘ S) hM

/-- Level `n` compact support for the projective line, on constructible complexes of finite
Tor dimension. -/
def projectiveLineLevelSupport (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))] (n : ℕ) :
    spFiniteConstructibleTorCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) ⥤
      spFiniteConstructibleTorCategory S (SpTowerShriek.R l E n) :=
  ObjectProperty.lift _ ((spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) _).ι ⋙
      SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n)
    fun M ↦ spFiniteConstructibleTor_finiteF_projectiveLine l E S k b n M.property

/-- The compact support along the projective line of a levelwise constructible tower is levelwise
constructible. -/
theorem levelwiseConstructibleTowers_compactSupport_projectiveLine (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    {M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
      (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S))}
    (hM : levelwiseConstructibleTowers l E b q ℙ(Option (ULift.{u} (Fin 1)); S) M) :
    levelwiseConstructibleTowers l E b q S
      ((F l E b o q (projectiveLineCompactification S)).obj M) := fun n ↦
  spFiniteConstructibleTor_of_iso _
    ((compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).app M).symm
    (spFiniteConstructibleTor_finiteF_projectiveLine l E S k b n (hM n))

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
