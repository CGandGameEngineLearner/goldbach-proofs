import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.AdicSystem
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.ClosedDerived
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Adjunction.Additive


/-
Adapted from WeilConjectures 0475f6c2 (Apache 2.0).
Copyright (c) 2026 Nailin Guan, Christian Merten, Weil conjectures project.
Small-site continuity, upper/lower star, étale lower shriek and étale exchange.
The small coefficient universe here requires a change of site before Kan extension.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite AlgebraicGeometry
open LFInfra.StratifiedSixFunctors.EtaleSheaves
namespace LFInfra.StratifiedSixFunctors.EtaleOps
open scoped LFInfra.StratifiedSixFunctors.EtaleSheaves
variable {X Y U V : Scheme.{0}} (R : Type) [Ring R] [Finite R]

set_option maxHeartbeats 1100000 in
abbrev site (f : Y ⟶ X) := MorphismProperty.Over.pullback etaleProperty ⊤ f

set_option maxHeartbeats 1100000 in
lemma cartesian {C : Type*} [Category C] {P : MorphismProperty C} {S T : C}
    (f : S ⟶ T) [P.HasPullbacksAlong f] [P.IsStableUnderBaseChangeAlong f]
    {A B : P.Over ⊤ T} (φ : A ⟶ B) :
    IsPullback (pullback.fst A.hom f) ((MorphismProperty.Over.pullback P ⊤ f).map φ).left
      φ.left (pullback.fst B.hom f) := by
  refine IsPullback.of_bot ?_ (by exact (pullback.lift_fst _ _ _).symm) (IsPullback.of_hasPullback B.hom f)
  have e : ((MorphismProperty.Over.pullback P ⊤ f).map φ).left ≫ pullback.snd B.hom f =
      pullback.snd A.hom f := pullback.lift_snd _ _ _
  erw [e, MorphismProperty.Over.w φ]
  exact IsPullback.of_hasPullback A.hom f

set_option maxHeartbeats 1100000 in
/-- Base change preserves the covers of the small étale topology. -/
lemma covers (f : Y ⟶ X) :
    CoverPreserving X.smallEtaleTopology Y.smallEtaleTopology (site f) where
  cover_preserve {B S} hS := by
    change S ∈ X.smallGrothendieckTopology etaleProperty B at hS
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X
      (le_refl etaleProperty)] at hS
    change _ ∈ Y.smallGrothendieckTopology etaleProperty _
    rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology Y
      (le_refl etaleProperty)]
    replace hS := (Scheme.mem_toGrothendieck_smallPretopology _ _).mp hS
    refine (Scheme.mem_toGrothendieck_smallPretopology _ _).mpr fun x => ?_
    obtain ⟨A, φ, w, hs, he, hw⟩ := hS (pullback.fst B.hom f x)
    have h := cartesian f φ
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback h w x hw
    exact ⟨_, (site f).map φ, z, ⟨A, φ, 𝟙 _, hs, (Category.id_comp _).symm⟩,
      etaleProperty.of_isPullback h he, hz⟩

set_option maxHeartbeats 1100000 in
scoped instance continuousSite (f : Y ⟶ X) :
    (site f).IsContinuous X.smallEtaleTopology Y.smallEtaleTopology :=
  letI := flat_of_preservesFiniteLimits (site f)
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _) (covers f)

omit [Finite R] in
set_option maxHeartbeats 1100000 in
lemma siteAdjoint (G : X.Etale ⥤ Y.Etale)
    [hc : G.IsContinuous X.smallEtaleTopology Y.smallEtaleTopology] :
    (G.sheafPushforwardContinuous (ModuleCat.{0} R)
      X.smallEtaleTopology Y.smallEtaleTopology).IsRightAdjoint := by
  let A := Scheme.AffineEtale.Spec X
  let J := Scheme.AffineEtale.topology X
  let E := A.sheafPushforwardContinuous (ModuleCat.{0} R) J X.smallEtaleTopology
  let F := G.sheafPushforwardContinuous (ModuleCat.{0} R) X.smallEtaleTopology Y.smallEtaleTopology
  have : ∀ P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} R,
      (A ⋙ G).op.HasPointwiseLeftKanExtension P := by
    intro P B
    have : HasColimitsOfShape (CostructuredArrow (A ⋙ G).op B) (ModuleCat.{0} R) :=
      hasColimitsOfShape_of_essentiallySmall.{0} _ _
    infer_instance
  have := Functor.isContinuous_comp A G J X.smallEtaleTopology Y.smallEtaleTopology
  have : (F ⋙ E).IsRightAdjoint := Functor.isRightAdjoint_of_iso
    (Functor.sheafPushforwardContinuousComp A G (ModuleCat.{0} R) J
      X.smallEtaleTopology Y.smallEtaleTopology).symm
  exact Functor.isRightAdjoint_of_iso
    (Functor.associator F E E.inv ≪≫ isoWhiskerLeft F E.asEquivalence.unitIso.symm ≪≫
      F.rightUnitor)

set_option maxHeartbeats 1100000 in
def push (f : Y ⟶ X) : EtSh R Y ⥤ EtSh R X :=
  (site f).sheafPushforwardContinuous (ModuleCat.{0} R) X.smallEtaleTopology Y.smallEtaleTopology

set_option maxHeartbeats 1100000 in
scoped instance starRight (f : Y ⟶ X) : (push R f).IsRightAdjoint := siteAdjoint (X := X) (Y := Y) R (site f) (hc := continuousSite f)

set_option maxHeartbeats 1100000 in
abbrev pull (f : Y ⟶ X) := (push R f).leftAdjoint

set_option maxHeartbeats 1100000 in
def starAdj (f : Y ⟶ X) : pull R f ⊣ push R f := Adjunction.ofIsRightAdjoint _

variable (j : U ⟶ X) [hj : Etale j]

set_option maxHeartbeats 1100000 in
def resAdj : res R j ⊣ push R j :=
  (MorphismProperty.Over.mapPullbackAdj etaleProperty ⊤ j hj trivial).sheafPushforwardContinuous
    U.smallEtaleTopology X.smallEtaleTopology

set_option maxHeartbeats 1100000 in
def pullRestriction : pull R j ≅ res R j := (starAdj R j).leftAdjointUniq (resAdj R j)

set_option maxHeartbeats 1100000 in
scoped instance resRight : (res R j).IsRightAdjoint :=
  siteAdjoint (X := U) (Y := X) R (MorphismProperty.Over.map (P := etaleProperty) ⊤ hj) (hc := siteContinuous j)

set_option maxHeartbeats 1100000 in
def etaleOps : SixFunctors.Operations (EtSh R U) (EtSh R X) where
  pull := res R j
  push := push R j
  shriek := (res R j).leftAdjoint
  exceptional := res R j
  starAdj := resAdj R j
  bangAdj := Adjunction.ofIsRightAdjoint _

section Comparison
open MorphismProperty
variable {T : Type*} [Category T] [HasPullbacks T] {P : MorphismProperty T}
variable [P.IsStableUnderComposition] {U' U Z' Z : T} {g' : U' ⟶ U} {j' : U' ⟶ Z'}
  {j : U ⟶ Z} {g'' : Z' ⟶ Z} (hj : P j) (hj' : P j')
  [P.IsStableUnderBaseChangeAlong g']
  [P.IsStableUnderBaseChangeAlong g'']
set_option maxHeartbeats 1100000 in
noncomputable def comparison (sq : CommSq g' j' j g'') :
    MorphismProperty.Over.pullback P ⊤ g' ⋙ MorphismProperty.Over.map ⊤ hj' ⟶ MorphismProperty.Over.map ⊤ hj ⋙ MorphismProperty.Over.pullback P ⊤ g'' where
  app b := MorphismProperty.Over.homMk
    (pullback.lift (f := ((MorphismProperty.Over.map ⊤ hj).obj b).hom) (g := g'') (pullback.fst b.hom g')
      (pullback.snd b.hom g' ≫ j') (by
        change _ ≫ b.hom ≫ j = _
        erw [pullback.condition_assoc, sq.w, Category.assoc]
        rfl))
    (pullback.lift_snd _ _ _) trivial
  naturality b b' f := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · dsimp
      erw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · dsimp
      erw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        pullback.lift_snd, pullback.lift_snd]

set_option maxHeartbeats 1100000 in
/-- For a cartesian square, the Beck–Chevalley comparison
`MorphismProperty.Over.pullback g' ⋙ MorphismProperty.Over.map j' ⟶ MorphismProperty.Over.map j ⋙ MorphismProperty.Over.pullback g''` is an isomorphism:
pasting the cartesian square of `T ×_U U'` with the given one identifies `T ×_U U'` with
`T ×_Z Z'`. -/
lemma comparisonIso
    (hsq : IsPullback g' j' j g'') :
    IsIso (comparison hj hj' hsq.toCommSq) := by
  have (b : P.Over ⊤ U) : IsIso ((comparison hj hj' hsq.toCommSq).app b) := by
    have h : IsPullback (pullback.fst b.hom g') (pullback.snd b.hom g' ≫ j')
        ((MorphismProperty.Over.map ⊤ hj).obj b).hom g'' :=
      (IsPullback.of_hasPullback b.hom g').paste_vert hsq
    have hleft : ((comparison hj hj' hsq.toCommSq).app b).left =
        h.isoPullback.hom := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans (IsPullback.isoPullback_hom_fst h).symm
      · exact (pullback.lift_snd _ _ _).trans (IsPullback.isoPullback_hom_snd h).symm
    rw [← isIso_iff_of_reflects_iso _ (MorphismProperty.Over.forget P ⊤ Z' ⋙ CategoryTheory.Over.forget Z'),
      MorphismProperty.Over.forget_comp_forget_map, hleft]
    exact h.isoPullback.isIso_hom
  exact NatIso.isIso_of_isIso_app _

end Comparison

variable {j} {g : Y ⟶ X} {j' : V ⟶ Y} [hj' : Etale j'] {g' : V ⟶ U}

set_option maxHeartbeats 1100000 in
/-- Proper direct image commutes with étale restriction, in fact even without
properness. The isomorphism is induced by the canonical map of fibre products. -/
def etaleExchange (sq : IsPullback g' j' j g) :
    push R g ⋙ res R j ≅ res R j' ⋙ push R g' := by
  let a := MorphismProperty.Over.map (P := etaleProperty) ⊤ hj
  let b := MorphismProperty.Over.map (P := etaleProperty) ⊤ hj'
  let A := ModuleCat.{0} R
  have := Functor.isContinuous_comp a (site g) U.smallEtaleTopology X.smallEtaleTopology
    Y.smallEtaleTopology
  have := Functor.isContinuous_comp (site g') b U.smallEtaleTopology V.smallEtaleTopology
    Y.smallEtaleTopology
  have := comparisonIso (P := etaleProperty) hj hj' sq
  let e : site g' ⋙ b ≅ a ⋙ site g := asIso (comparison (P := etaleProperty) hj hj' sq.toCommSq)
  exact Functor.sheafPushforwardContinuousComp a (site g) A U.smallEtaleTopology
    X.smallEtaleTopology Y.smallEtaleTopology ≪≫
    Functor.sheafPushforwardContinuousIso e.symm A U.smallEtaleTopology Y.smallEtaleTopology ≪≫
    (Functor.sheafPushforwardContinuousComp (site g') b A U.smallEtaleTopology
      V.smallEtaleTopology Y.smallEtaleTopology).symm

set_option maxHeartbeats 1100000 in
def properEtaleBaseChange (sq : IsPullback g' j' j g) [IsProper g] :
    push R g ⋙ pull R j ≅ pull R j' ⋙ push R g' :=
  isoWhiskerLeft _ (pullRestriction R j) ≪≫ etaleExchange R sq ≪≫
    isoWhiskerRight (pullRestriction R j').symm _

open LAdic
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1100000 in
def etaleLevelExchange (sq : IsPullback g' j' j g) [IsProper g]
    (A : AdicSystem p Y) (m : ℕ) :
    (pull (coeff p m) j).obj ((push (coeff p m) g).obj (A.level m)) ≅
      (push (coeff p m) g').obj ((pull (coeff p m) j').obj (A.level m)) :=
  (properEtaleBaseChange (coeff p m) sq).app (A.level m)

end LFInfra.StratifiedSixFunctors.EtaleOps
