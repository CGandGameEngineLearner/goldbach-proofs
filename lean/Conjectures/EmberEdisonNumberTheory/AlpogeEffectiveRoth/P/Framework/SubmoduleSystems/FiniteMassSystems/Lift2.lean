module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.TransitionMap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace AppSubTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section LaxHom
variable (d : LaxHom M N)
theorem subSubmoduleSystemEq [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.app κ (A.map t) = (d.app ι A).map t := by
  refine (aEqB_4 (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.rank_app, subInfBotEq (comapSubmoduleEqBot h), subInfBotEq (comapSubmoduleEqBot h), d.rank_app]

theorem submoduleSystemIdentity_15 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.app (ι × J) (Sub.pi A) = Sub.pi fun j => d.app ι (A j) := by
  refine aEqB_4 (fun x hx => Sub.submoduleSystemIff.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.pi A ≤ (A j).comap (selImpl R fun i => (i, j)) := fun y hy => comapSubmoduleIff_2.2 (Sub.submoduleSystemIff.1 hy j)
    exact comapSubmoduleIff_2.1 (d.le_comap _ _ ((d.app _).mono le hx))
  · simp only [d.rank_app, submoduleSystemEqSum]

end LaxHom

section leIffLe_2
variable {b a : M.Sub Unit} {h : b ≤ a}
def aevalEqZero_3 (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : M.Sub ι := transitionMapImpl (CompleteMeasuredSubmoduleSystem.lift X)

theorem aboveIdentity_2 (X Y : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 (X ⊓ Y) = aevalEqZero_3 X ⊓ aevalEqZero_3 Y :=
  (congrArg transitionMapImpl (CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank X Y)).trans (transitionMapIdentity_2 _ _)

theorem aboveIdentity (X Y : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 (X ⊔ Y) = aevalEqZero_3 X ⊔ aevalEqZero_3 Y :=
  (congrArg transitionMapImpl (CompleteMeasuredSubmoduleSystem.liftIdentity_3 X Y)).trans (transitionMapIdentity_3 _ _)

theorem subEqCastSucc : aevalEqZero_3 (⊤ : (M.relDistinctSubmoduleSystem b a h).Sub ι) = a.pow ι := (congrArg transitionMapImpl CompleteMeasuredSubmoduleSystem.liftEqCastSucc).trans (transitionMapIdentity_5 a)

theorem aboveEqLow : aevalEqZero_3 (⊥ : (M.relDistinctSubmoduleSystem b a h).Sub ι) = b.pow ι := (congrArg transitionMapImpl CompleteMeasuredSubmoduleSystem.liftEqSucc).trans (transitionMapIdentity_5 b)

theorem subIdentity_7 (t : Matrix κ ι R) (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) :
    aevalEqZero_3 (X.map t : (M.relDistinctSubmoduleSystem b a h).Sub κ) = (aevalEqZero_3 X).map t ⊔ b.pow κ :=
  (congrArg transitionMapImpl (liftIdentity t X)).trans (by rw [transitionMapIdentity_3, transitionMapIdentity, transitionMapIdentity_5, aevalEqZero_3])

theorem comapIdentity_8 (t : Matrix κ ι R) (X : (M.relDistinctSubmoduleSystem b a h).Sub κ) :
    aevalEqZero_3 (X.comap t : (M.relDistinctSubmoduleSystem b a h).Sub ι) = (aevalEqZero_3 X).comap t ⊓ a.pow ι :=
  (congrArg transitionMapImpl (liftIdentity_6 t X)).trans (by rw [transitionMapIdentity_2, transitionMapIdentity_4, transitionMapIdentity_5, aevalEqZero_3])

theorem leIffLeLiftIdentityLe_2 (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : b.pow ι ≤ aevalEqZero_3 X :=
  (transitionMapIdentity_5 b).symm.trans_le (transitionMapBound (liftBound_5 X))

theorem leIffLeLiftIdentityLe (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 X ≤ a.pow ι :=
  (transitionMapBound (liftBound_4 X)).trans_eq (transitionMapIdentity_5 a)

theorem subIdentity_47 (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : rank X = rank (aevalEqZero_3 X) - rank (M := M) (b.pow ι) := by
  rw [aevalEqZero_3, tendstoBound_4, ← transitionMapIdentity_5, tendstoBound_4]
  exact liftRelIdentityEq X

theorem symmApplyEqSubEq (S : M.Sub ι) : aevalEqZero_3 (subInProof_31 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg transitionMapImpl (CompleteMeasuredSubmoduleSystem.liftIdentity_4 _)).trans (by rw [transitionMapIdentity_3, transitionMapIdentity_2, transitionMapEqS, transitionMapIdentity_5, transitionMapIdentity_5])
end leIffLe_2

variable (C : M.SubAntiAntitoneCastSuccLeSuccData)
theorem coeffLeCard (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def iteratedPreimage (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.grImpl.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteMeasuredSubmoduleSystem.lift X

variable {C} in
theorem liftIff {X Y : C.grImpl.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := CompleteMeasuredSubmoduleSystem.liftIff

variable {C} in
theorem hom_extImpl {X Y : C.grImpl.Sub ι} (h : lift C X = lift C Y) : X = Y := CompleteMeasuredSubmoduleSystem.injectiveGtCommute h

theorem infinitePlaceEqFinrank (X Y : C.grImpl.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank X Y

theorem liftIdentity_3 (X Y : C.grImpl.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := CompleteMeasuredSubmoduleSystem.liftIdentity_3 X Y

theorem liftEqCastSucc : lift C (⊤ : C.grImpl.Sub ι) = detEqFromCols fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  CompleteMeasuredSubmoduleSystem.liftEqCastSucc.trans (subIdentity_29 _)

theorem liftEqSucc : lift C (⊥ : C.grImpl.Sub ι) = detEqFromCols fun j : Fin C.n => (C.c j.succ).pow ι :=
  CompleteMeasuredSubmoduleSystem.liftEqSucc.trans (subIdentity_29 _)

theorem liftIdentity_12 (S : M.Sub ι) : lift C (C.subInProof_32 ι S) = detEqFromCols (iteratedPreimage C S) :=
  aEqB fun x => (C.liftIffSubmoduleSystem S x).trans iffIffSubSub.symm

theorem sumIdentity_169 {X : C.grImpl.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = detEqFromCols Y) :
    rank X = ∑ j, (rank (Y j) - rank (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← equivRefl_6, ← equivRefl_6, ← h, ← subIdentity_29]
  exact liftRelIdentityEq X

theorem iteratedPreimageIdentity_4 (S T : M.Sub ι) : rank (C.subInProof_32 ι S ⊓ C.subInProof_32 ι T) =
    ∑ j, (rank (iteratedPreimage C S j ⊓ iteratedPreimage C T j) - rank (M := M) ((C.c j.succ).pow ι)) :=
  sumIdentity_169 C (by rw [infinitePlaceEqFinrank, liftIdentity_12, liftIdentity_12, subGt_2])

theorem mulOneAIdentityEq (S T : M.Sub ι) : rank (C.subInProof_32 ι S ⊓ C.subInProof_32 ι T) =
    ∑ j, rank (subInProof_31 (coeffLeCard C j) ι S ⊓ subInProof_31 (coeffLeCard C j) ι T) := by
  rw [iteratedPreimageIdentity_4]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [subIdentity_47, aboveIdentity_2, symmApplyEqSubEq, symmApplyEqSubEq, iteratedPreimage, iteratedPreimage]

theorem subEqApp {G : Type} [Group G] (a : FiniteMassSubmoduleSystem.ClosedAppSubAppData G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : FiniteMassSubmoduleSystem.ClosedAppSubAppData G C.grImpl, C.valueNonnegPolynomialLe.SubAppCondition_2 a b ∧
      ∀ g ι [Fintype ι] S, CompleteMeasuredSubmoduleSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteMeasuredSubmoduleSystem.lift S) := by
  obtain ⟨b, hb⟩ := a.toAction.tagEqMul C.submoduleSystemBound (fun g => by simp only [Hom.appEqSub, h])
    (fun g => by simp only [Hom.appEqSub, h])
  refine ⟨⟨b, fun g => coneSub fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.coneStep g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine hom_extImpl ((liftIdentity_12 C _).trans (Eq.trans ?_ (hb g ι (C.subInProof_32 ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.subInProof_32 ι S))
  rw [liftIdentity_12, appIdentity_21]
  simp only [iteratedPreimage, Hom.appIdentity_3, Hom.appIdentity, Hom.appIdentity_11, h]
  rfl

theorem botLe (S : M.Sub ι) : rank (C.subInProof_32 ι S) = rank S := C.valueNonnegPolynomialLe.rank_app ι S

theorem isComplInProof_3 {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.subInProof_32 Unit X) (C.subInProof_32 Unit Y) := by
  have sup : C.subInProof_32 Unit X ⊔ C.subInProof_32 Unit Y = ⊤ := by
    refine top_unique (liftIff.1 ?_)
    rw [liftEqCastSucc, liftIdentity_3, liftIdentity_12, liftIdentity_12, ← leAntisymmSupLeGt]
    refine monotoneSubLe fun j => ?_
    simp only [iteratedPreimage, nIdentity]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (CompleteRankLattice.aEqBot ?_), codisjoint_iff.2 sup⟩
  have h₁ := rank_sup_add_rank_inf (C.subInProof_32 Unit X) (C.subInProof_32 Unit Y)
  have h₂ := rank_sup_add_rank_inf X Y
  have h₃ : rank (⊤ : C.grImpl.Sub Unit) = rank (⊤ : M.Sub Unit) :=
    (congrArg rank (C.valueNonnegPolynomialLe.app_top _)).symm.trans (botLe C ⊤)
  rw [sup, botLe, botLe] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, FiniteMassSubmoduleSystem.rank_bot] at h₂
  rw [subCardEq]
  linarith

theorem stepCondition_8 {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hc : ∀ j, L2Filtration.PairingsCancelAt n n' (C.c j)) :
    L2Filtration.IsOpposite (C.stepCondition_4 n) (C.stepCondition_4 n') := by
  have atoms : {a : ℝ | 0 < n.rankMeasure {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.rankMeasure) measurable_id
  refine L2Filtration.matrixInProof_166 (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.rankMeasure {a} = 0 := by simpa using ha
  exact isComplInProof_3 C (h.isComplLinearMap ha) fun j => (h.sEqStep_2 _).1 (hc j) a ha
end AppSubTheory

end ArithmeticProofFramework
