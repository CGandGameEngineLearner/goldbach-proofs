/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineLevels
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerBaseChangeLevels

/-!
# Base change on towers for the square of the projective line

Let `q : P = ℙ¹_S ⟶ S` be the projective line and `W = P ×_S P` with its two projections. The
tower base change map `q^* q_* ⟶ a_* b^*` of this square
(`AlgebraicGeometry.ProEtale.SpTowerCalculus.towerBaseChange`) is invertible on constructible
towers. This is the base change step of the construction of the diagonal unit of `P` on towers.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_of_forall_isIso_ev`: a morphism of towers is
  invertible as soon as all its level evaluations are.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_towerBaseChange_app_of_origin`: the tower
  base change map is invertible on towers with an étale origin at every level.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_towerBaseChange_projectiveLine`: the tower
  base change map of the square of the projective line is invertible on constructible towers.

## Implementation details

Invertibility is checked level by level: the level `n` evaluation of the tower base change map is
the constant-ring base change map (`towerBaseChange_evaluation`), which is invertible on complexes
of étale origin by proper base change (`isIso_levelBaseChange_app`). Levels detect isomorphisms
of towers through the realization equivalence and `spDerivedCoefficientEvaluation_isIso_iff`, so
no `SpTowerShriek.Laws` are needed.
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

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- A morphism of towers in the strict system coordinates is an isomorphism as soon as its level
`n` evaluations are isomorphisms for all `n`. -/
theorem isIso_of_forall_isIso_ev (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    {T : Scheme.{u}} {K L : SpTowerShriek.D l E T} (f : K ⟶ L)
    (h : ∀ n : ℕ, IsIso ((SpTowerShriek.Ev l E T n).map f)) : IsIso f := by
  let R := realization l E b T (q.abelian T)
  let e (n : ℕ) : R.inverse ⋙ spDerivedCoefficientEvaluation l E T (q.abelian T) n ≅
      SpTowerShriek.Ev l E T n :=
    Functor.isoWhiskerLeft R.inverse (levelComparison l E b q T n).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight R.counitIso _ ≪≫ Functor.leftUnitor _
  have : IsIso (R.inverse.map f) :=
    (spDerivedCoefficientEvaluation_isIso_iff l E T (q.abelian T) _).2
      fun n ↦ (NatIso.isIso_map_iff (e n) f).2 (h n)
  exact isIso_of_reflects_iso f R.inverse

variable (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

/-- An étale origin of a tower at level `n` is the realization, in fixed-scalar coordinates, of a
complex bounded below of étale origin. -/
theorem exists_realization_of_origin {T : Scheme.{u}} (n : ℕ) (K : SpTowerShriek.D l E T)
    (og : SpTowerShriek.Origin l E b T n K) :
    ∃ N : DerivedCategory (Sheaf (Scheme.ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))),
      DerivedCategory.plusEtaleOrigin _ T N ∧
      Nonempty ((SpTowerShriek.comparisonFiniteRealization l E b T n).obj N ≅
        (SpTowerShriek.Ev l E T n).obj K) :=
  ⟨og.level.obj, (DerivedCategory.plusEtaleOrigin _ T).prop_of_iso og.witness.iso
      (DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj og.witness.complex.property),
    ⟨og.realization⟩⟩

/-- The tower base change map `e^* p_* ⟶ q_* q_Z^*` is invertible on towers with an étale origin
at every level. -/
theorem isIso_towerBaseChange_app_of_origin (q : Coordinates l E b) {X Y : Scheme.{u}}
    (e : X ⟶ Y) (c : Compactification e) (K : SpTowerShriek.D l E c.Z)
    (hK : ∀ n : ℕ, Nonempty (SpTowerShriek.Origin l E b c.Z n K)) :
    IsIso ((towerBaseChange l E b o e c).app K) := by
  refine isIso_of_forall_isIso_ev l E b q _ fun n ↦ ?_
  obtain ⟨og⟩ := hK n
  obtain ⟨N, hN, ⟨α⟩⟩ := exists_realization_of_origin l E b n K og
  rw [isIso_evaluation_towerBaseChange_app_iff, ← NatTrans.isIso_app_iff_of_iso _ α]
  exact isIso_levelBaseChange_app l E b e c n N hN

/-- The tower base change map `q^* q_* ⟶ a_* b^*` of the square `P ×_S P ⟶ P` of the projective
line `q : P ⟶ S` is invertible on constructible towers on `P`. -/
theorem isIso_towerBaseChange_projectiveLine (S : Scheme.{u}) (q : Coordinates l E b)
    (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
      (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)))
    (hM : spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
      (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M) :
    IsIso ((towerBaseChange l E b o _ (projectiveLineCompactification S)).app
      ((realization l E b ℙ(Option (ULift.{u} (Fin 1)); S)
        (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S))).functor.obj M)) :=
  isIso_towerBaseChange_app_of_origin l E b o q _ _ _
    (nonempty_origin_realization l E b q hM)

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
