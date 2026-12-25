module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LipschitzWith

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem uIdentity_22 (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => aevalMemSubmodule_3.trans ⟨fun h => h (), fun h _ => h⟩

def detEqFromCols (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.pi T).comap (selImpl R fun p : ι × J => (p.1, (), p.2))

theorem iffIffSubSub {T : J → M.Sub ι} {x} : x ∈ (detEqFromCols T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  comapSubmoduleIff_2.trans submoduleSystemIff

theorem subGt_2 (S T : J → M.Sub ι) : detEqFromCols S ⊓ detEqFromCols T = detEqFromCols fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [subMatrixEq, Submodule.mem_inf, iffIffSubSub, forall_and]

theorem monotoneSubLe {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : detEqFromCols S ≤ detEqFromCols T := monotoneSetoid _ (subBound_5 h)

theorem leAntisymmSupLeGt (S T : J → M.Sub ι) : detEqFromCols S ⊔ detEqFromCols T = detEqFromCols fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (monotoneSubLe fun _ => le_sup_left) (monotoneSubLe fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (iffIffSubSub.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, iffIffSubSub.2 ha, fun p => b p.2.2 p.1, iffIffSubSub.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem subIdentity_29 (U : J → M.Sub Unit) : (Sub.pi U).mvPolynomialIffEval ι = detEqFromCols fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [subIff_7, submoduleSystemIff, iffIffSubSub, aevalMemSubmodule_3]
    exact forall_comm

theorem _root_.ArithmeticProofFramework.SubmoduleSystem.Hom.appIdentity_21 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (detEqFromCols T) = detEqFromCols fun j => φ.app ι (T j) := by
  rw [detEqFromCols, φ.app_comap, φ.appEqSub, detEqFromCols]
end SubmoduleSystem.Sub

namespace CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] {M : CompleteMeasuredSubmoduleSystem.{u} R} {κ : Type} [Fintype κ] {A B : M.toSubmoduleSystem.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem liftIff_3 (U : (M.sNeMass A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.sNeMass A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, SubmoduleSystem.Sub.aevalMemSubmodule_3.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), SubmoduleSystem.Sub.aevalMemSubmodule_3.2 fun i => (hx i).2⟩⟩
end CompleteMeasuredSubmoduleSystem

namespace FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι]
open SubmoduleSystem.Sub RadialMetricAction

def aevalEqZero_3 (S : C.grImpl.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteMeasuredSubmoduleSystem.lift S
theorem valuationLeOne_8 {S T : C.grImpl.Sub ι} : C.aevalEqZero_3 S ≤ C.aevalEqZero_3 T ↔ S ≤ T := CompleteMeasuredSubmoduleSystem.liftIff
theorem injectiveSub : Function.Injective (C.aevalEqZero_3 (ι := ι)) := CompleteMeasuredSubmoduleSystem.injectiveGtCommute
theorem aboveIdentity_2 (S T : C.grImpl.Sub ι) : C.aevalEqZero_3 (S ⊓ T) = C.aevalEqZero_3 S ⊓ C.aevalEqZero_3 T := CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank S T
theorem aboveIdentity (S T : C.grImpl.Sub ι) : C.aevalEqZero_3 (S ⊔ T) = C.aevalEqZero_3 S ⊔ C.aevalEqZero_3 T := CompleteMeasuredSubmoduleSystem.liftIdentity_3 S T

theorem castSuccIdentity_5 (S : M.Sub ι) :
    C.aevalEqZero_3 (C.subInProof_32 ι S) = detEqFromCols fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  SubmoduleSystem.Sub.ext fun x => (C.liftIffSubmoduleSystem S x).trans iffIffSubSub.symm

theorem succLeCastSucc_2 (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := spanBound_2 (C.coeffLeCard j)

theorem injectiveSubAboveIdentityEq_2 {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.subInProof_32 ι (S ⊓ T) = C.subInProof_32 ι S ⊓ C.subInProof_32 ι T := by
  refine C.injectiveSub ?_
  rw [aboveIdentity_2, castSuccIdentity_5, castSuccIdentity_5, castSuccIdentity_5, subGt_2]
  refine congrArg detEqFromCols (funext fun j => ?_)
  have l := C.succLeCastSucc_2 (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem measureIdentity_43 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    L2Filtration.jointRankMeasure (C.stepCondition_4 x) (C.stepCondition_4 y) = L2Filtration.jointRankMeasure x y :=
  L2Filtration.measureIdentity _ _ fun a b => by
    rw [L2Filtration.jointRankMeasure_Ici_prod_Ici]
    exact (C.valueNonnegPolynomialLe.rank_app Unit _).symm.trans
      (congrArg rank (C.injectiveSubAboveIdentityEq_2 fun j => by rw [uIdentity_22]; exact h j b))

theorem matrixIdentity_335 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    conePairing (C.stepCondition_4 x) (C.stepCondition_4 y) = conePairing x y := by rw [L2Filtration.lowIdentity, L2Filtration.lowIdentity, C.measureIdentity_43 x h]

open Classical in
def subInProof_92 (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem succBound (p) (j : Fin C.n) : C.c j.succ ≤ C.subInProof_92 p j := by
  rw [subInProof_92]; split_ifs; exacts [C.coeffLeCard j, le_rfl]
theorem castSuccBound_2 (p) (j : Fin C.n) : C.subInProof_92 p j ≤ C.c j.castSucc := by
  rw [subInProof_92]; split_ifs; exacts [le_rfl, C.coeffLeCard j]
theorem castSuccIdentity_7 {p} {j : Fin C.n} (h : p j) : C.subInProof_92 p j = C.c j.castSucc := ite_eq_left h
theorem succIdentity_16 {p} {j : Fin C.n} (h : ¬p j) : C.subInProof_92 p j = C.c j.succ := ite_eq_right h

def zMemRange (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.grImpl.Sub ι :=
  CompleteMeasuredSubmoduleSystem.finrankBound C.submoduleSystemBound (relDistinct _ _) (detEqFromCols fun j => (C.subInProof_92 p j).pow ι)

theorem subEqCastSucc : C.aevalEqZero_3 (⊤ : C.grImpl.Sub ι) = detEqFromCols fun j => (C.c j.castSucc).pow ι :=
  CompleteMeasuredSubmoduleSystem.liftEqCastSucc.trans (subIdentity_29 _)
theorem aboveEqLow : C.aevalEqZero_3 (⊥ : C.grImpl.Sub ι) = detEqFromCols fun j => (C.c j.succ).pow ι :=
  CompleteMeasuredSubmoduleSystem.liftEqSucc.trans (subIdentity_29 _)

theorem liftIdentitySubIdentityGt (p : Fin C.n → Prop) : C.aevalEqZero_3 (C.zMemRange ι p) = detEqFromCols fun j => (C.subInProof_92 p j).pow ι := by
  refine (CompleteMeasuredSubmoduleSystem.liftIdentity_4 _).trans ?_
  rw [subIdentity_29, subIdentity_29, inf_eq_left.2 (monotoneSubLe fun j => spanBound_2 (C.castSuccBound_2 p j)),
    sup_eq_left.2 (monotoneSubLe fun j => spanBound_2 (C.succBound p j))]

theorem injectiveSubSubmoduleSystemEq (p : Fin C.n → Prop) : (C.zMemRange Unit p).pow ι = C.zMemRange ι p := by
  refine C.injectiveSub (SubmoduleSystem.Sub.ext fun x => (CompleteMeasuredSubmoduleSystem.liftIff_3 _ x).trans ?_)
  change (∀ i, _ ∈ (C.aevalEqZero_3 (C.zMemRange Unit p)).1) ↔ _
  simp only [liftIdentitySubIdentityGt, iffIffSubSub, aevalMemSubmodule_3, forall_const]
  exact forall_comm

theorem leAntisymmSupLeEq_2 (p q : Fin C.n → Prop) : C.zMemRange ι p ⊔ C.zMemRange ι q = C.zMemRange ι fun j => p j ∨ q j := by
  refine C.injectiveSub ?_
  rw [aboveIdentity, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, leAntisymmSupLeGt]
  refine congrArg detEqFromCols (funext fun j => ?_)
  rw [← leAntisymmSupLeEq]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [subInProof_92, hp, hq, C.coeffLeCard j]

theorem injectiveSubAboveIdentityGt (p q : Fin C.n → Prop) : C.zMemRange ι p ⊓ C.zMemRange ι q = C.zMemRange ι fun j => p j ∧ q j := by
  refine C.injectiveSub ?_
  rw [aboveIdentity_2, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, subGt_2]
  refine congrArg detEqFromCols (funext fun j => ?_)
  rw [← subSubmoduleEq]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [subInProof_92, hp, hq, C.coeffLeCard j]

theorem topIdentity_52 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.zMemRange ι p = ⊤ :=
  C.injectiveSub (by simp only [liftIdentitySubIdentityGt, subEqCastSucc, C.castSuccIdentity_7 (h _)])
theorem botIdentity_39 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.zMemRange ι p = ⊥ :=
  C.injectiveSub (by simp only [liftIdentitySubIdentityGt, aboveEqLow, C.succIdentity_16 (h _)])

theorem inductionOnEmptyMem_3 (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.zMemRange ι (· = j) = C.zMemRange ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.botIdentity_39]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, leAntisymmSupLeEq_2]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem leAntisymmSupLeEq_5 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.subInProof_32 ι S = C.subInProof_32 ι S ⊓ C.zMemRange ι p ⊔ C.subInProof_32 ι S ⊓ C.zMemRange ι q := by
  refine le_antisymm (C.valuationLeOne_8.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [aboveIdentity, aboveIdentity_2, aboveIdentity_2, castSuccIdentity_5, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, subGt_2, subGt_2, leAntisymmSupLeGt]
  refine monotoneSubLe fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.succLeCastSucc_2 j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.castSuccIdentity_7 e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.castSuccIdentity_7 e]))

def univTopIdentity (v : Fin C.n → ℝ) : C.grImpl.F := L2Filtration.algebraicIndependentAlgebraic Finset.univ (fun j => C.zMemRange Unit (· = j)) v (by
  simpa [C.topIdentity_52] using C.inductionOnEmptyMem_3 (ι := Unit) Finset.univ fun _ => True)

theorem stepIdentity_81 (v : Fin C.n → ℝ) (a : ℝ) : (C.univTopIdentity v).step a = C.zMemRange Unit fun j => a ≤ v j := by
  rw [univTopIdentity, L2Filtration.stepIdentity_50, inductionOnEmptyMem_3]; simp

theorem stepIdentity_62 (v : Fin C.n → ℝ) (a : ℝ) : (subInProof_49 ι (C.univTopIdentity v)).step a = C.zMemRange ι fun j => a ≤ v j := by
  rw [stepIdentity_9, stepIdentity_81, injectiveSubSubmoduleSystemEq]

theorem isComplGt {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.zMemRange ι fun j => a ≤ v j) (C.zMemRange ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, injectiveSubAboveIdentityGt]
    exact C.botIdentity_39 fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, leAntisymmSupLeEq_2]
    exact C.topIdentity_52 fun j => (le_total a (v j)).imp_right neg_le_neg

theorem matrixFiniteRangeGt (v : Fin C.n → ℝ) : L2Filtration.IsOpposite (C.univTopIdentity v) (C.univTopIdentity fun j => -v j) :=
  L2Filtration.matrixInProof_166 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [stepIdentity_81, stepIdentity_81]; exact C.isComplGt ha

theorem matrixFiniteRangeGt_2 (v : Fin C.n → ℝ) : L2Filtration.IsOpposite (subInProof_49 ι (C.univTopIdentity v)) (subInProof_49 ι (C.univTopIdentity fun j => -v j)) :=
  L2Filtration.matrixInProof_166 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [stepIdentity_62, stepIdentity_62]; exact C.isComplGt ha

theorem stepIdentityLeTotalGt_2 (v : Fin C.n → ℝ) (S : M.Sub ι) :
    L2Filtration.PairingsCancelAt (subInProof_49 ι (C.univTopIdentity v)) (subInProof_49 ι (C.univTopIdentity fun j => -v j)) (C.subInProof_32 ι S) :=
  ((C.matrixFiniteRangeGt_2 v).sEqStep_2 _).2 fun a _ => by
    rw [stepIdentity_62, stepIdentity_62]
    exact C.leAntisymmSupLeEq_5 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem stepIdentityLeTotalGt (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    L2Filtration.PairingsCancelAt (C.univTopIdentity v) (C.univTopIdentity fun j => -v j) (C.subInProof_32 Unit S) :=
  ((C.matrixFiniteRangeGt v).sEqStep_2 _).2 fun a _ => by
    rw [stepIdentity_81, stepIdentity_81]
    exact C.leAntisymmSupLeEq_5 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem stepConditionIdentity_4 {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.stepCondition_4 V = C.univTopIdentity v := by
  refine L2Filtration.ext (funext fun a => C.injectiveSub ?_)
  rw [stepIdentity_81, liftIdentitySubIdentityGt]
  refine (C.castSuccIdentity_5 _).trans (congrArg detEqFromCols (funext fun j => ?_))
  simp only [uIdentity_22]
  rcases le_or_gt a (v j) with e | e
  · rw [C.castSuccIdentity_7 e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.coeffLeCard j)]
  · rw [C.succIdentity_16 e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem injectiveSubAppEq {G : Type} [Group G] {a : ClosedAppSubAppData G M} {b : ClosedAppSubAppData G C.grImpl}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, CompleteMeasuredSubmoduleSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteMeasuredSubmoduleSystem.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.linearMapIff g (C.univTopIdentity v) = C.univTopIdentity v := by
  refine L2Filtration.ext (funext fun t => C.injectiveSub ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.aevalEqZero_3 _) = C.aevalEqZero_3 _
  rw [stepIdentity_81, liftIdentitySubIdentityGt, SubmoduleSystem.Hom.appIdentity_21]
  refine congrArg detEqFromCols (funext fun j => ?_)
  rw [SubmoduleSystem.Hom.appIdentity_11, subInProof_92, apply_ite ((a.hom g).app Unit), ha, ha]
end FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData

end ArithmeticProofFramework
