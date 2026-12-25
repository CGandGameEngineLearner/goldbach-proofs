module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.GaussianRealReal
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagInfLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.LeLengthAppendOfLengthEqZero

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagIioAeEqIicTheory

variable {C R J : Type}

def tagInProof_7 (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem tagIdentity_9 (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : tagInProof_7 p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem lowIdentity_4 [Preorder C] [Preorder R] {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [PreorderSubMonotoneTagData.low]

theorem pullIdentity_22 {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (tagInProof_7 pc) (tagInProof_7 pr)).aevalEqRange ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.aevalEqRange ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have heightConjectureIffRoot_2 : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have ballContinuousAt := ρ.isGLBEqMul ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [heightConjectureIffRoot_2] at ballContinuousAt
  exact (PreorderSubMonotoneTagData.isGLBEqMul _ _ _ _ _).unique ballContinuousAt

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def etaleCoordinates_10 (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure EtaleCoordinates (r : CardMonoCondition C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : CardMonoCondition E E) (ξ : J → E) :
    Prop where
  tagInProof_2 : TagMatrixIccData r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (tagInProof_7 pr ∘ b) (tagInProof_7 pc ∘ a) m =
      r'.N (tagInProof_7 (etaleCoordinates_10 ξ) ∘ b) (tagInProof_7 (etaleCoordinates_10 ξ) ∘ a) m

variable {r : CardMonoCondition C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : CardMonoCondition E E} {ξ : J → E}

def ReadCondition (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases (ρ.pull (tagInProof_7 pc) (tagInProof_7 pr)) (ρ'.pull (tagInProof_7 (etaleCoordinates_10 ξ)) (tagInProof_7 (etaleCoordinates_10 ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace EtaleCoordinates
variable (h : EtaleCoordinates r pc pr c₀ r₀ r' ξ)
include h

theorem ackMembershipEqExp (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.ackMembership ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.tagInProof_2.ackMembershipEqExp _ _ c d)

theorem matrixEqMul_13 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.matrixInProof_112 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tagInProof_7 _), tagIdentity_9, etaleCoordinates_10, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.tagInProof_2.matrixEqMul_13 _ β β')

theorem matrixEqMul_16 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.matrixInProof_112 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      expMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tagInProof_7 _), tagIdentity_9, etaleCoordinates_10, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.tagInProof_2.matrixEqMul_16 _ β β')

variable (j₀ : J) (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r')

theorem idealIdentity_5 {j₀ : J} {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : ReadCondition pc pr ξ j₀ ρ ρ' A A') (hB : ReadCondition pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.idealIdentity_5 (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem readConditionTag {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    ReadCondition pc pr ξ j₀ ρ ρ' (ρ.high (tagInProof_7 pc ∘ a) ⊓ ρ.low (tagInProof_7 pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (tagInProof_7 (etaleCoordinates_10 ξ) ∘ a) ⊓ ρ'.low (tagInProof_7 (etaleCoordinates_10 ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := IsModularLatticeSupLeSupRightTheory.lowInProof_5 (ρ.pull (tagInProof_7 pc) (tagInProof_7 pr)) (ρ'.pull (tagInProof_7 (etaleCoordinates_10 ξ)) (tagInProof_7 (etaleCoordinates_10 ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [lowIdentity_4, lowIdentity_4] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem readCondition_8 : ReadCondition pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [PreorderSubMonotoneTagData.high] using h.readConditionTag j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem readCondition_7 (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    ReadCondition pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, tagIdentity_9, etaleCoordinates_10] using
    h.readConditionTag j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem readCondition_5 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    ReadCondition pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, tagIdentity_9, etaleCoordinates_10, h.hc] using
    h.readConditionTag j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem readCondition_6 (j : J) (c b : ℝ) :
    ReadCondition pc pr ξ j₀ ρ ρ' (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b) (ρ'.zMemRange (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (tagInProof_7 pc) (tagInProof_7 pr)).readGt (ρ'.pull (tagInProof_7 (etaleCoordinates_10 ξ)) (tagInProof_7 (etaleCoordinates_10 ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : etaleCoordinates_10 ξ j = mvPolynomialEqLam 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [pullIdentity_22, pullIdentity_22, h.hr, e, etaleCoordinates_10, zero_smul] at cut

theorem readConditionSup_2 {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, ReadCondition pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    ReadCondition pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.readCondition_8 j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.sup (hA b) ih

theorem relEqENNReal_8 (j : J) (c b : ℝ) : ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianRealReal_2 ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.hcolsMatrix
  rw [h.idealIdentity_5 (h.readCondition_6 j ρ ρ' j c b) (h.readCondition_8 j ρ ρ'), h.tagInProof_2.relEqENNReal_17, h.tagInProof_2.relEqENNReal_18,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem relEqENNReal_10 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTail p q s a b) := by
  obtain ⟨ρ'⟩ := r'.hcolsMatrix
  exact (h.idealIdentity_5 (PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.inf (h.readCondition_6 j ρ ρ' j 0 a) (h.readCondition_6 j ρ ρ' j' 0 b)) (h.readCondition_8 j ρ ρ')).trans
    (h.tagInProof_2.relEqENNReal_21 ρ' _ _ hp hq hs a b)

theorem relBound_25 (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.hcolsMatrix
  obtain ⟨B, hB⟩ := h.tagInProof_2.relBound_32 ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.relBound_3 (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.idealIdentity_5 (h.readCondition_7 j ρ ρ' j hy.le c) (h.readConditionSup_2 j ρ ρ' _ fun b => h.readCondition_6 j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (IciInnerProductSpaceTheory.relBound_12 _ _ _).trans ?_
  rw [ρ'.M.rel_eq_zero_of_le le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← IciInnerProductSpaceTheory.powIdentity_32 ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem atTopGt_4 (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.CondSuccCondition atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.hcolsMatrix
  have isOpenMemTarget := MeasuredSubmoduleSystem.CondSuccCondition.degBoundInProof (h.tagInProof_2.tendstoGtRel_8 ρ' (ξ j) c hb)
    (.lamInProof_2 (.of_forall fun _ => IciInnerProductSpaceTheory.leSupRightLe ρ' (ξ j) b ⟨0, c⟩))
  refine isOpenMemTarget.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.idealIdentity_5 (h.readCondition_5 j ρ ρ' j hy c _) (h.readCondition_6 j ρ ρ' j c b)).symm

end EtaleCoordinates
end ArithmeticProofFramework.FlatRealization.TagIioAeEqIicTheory
