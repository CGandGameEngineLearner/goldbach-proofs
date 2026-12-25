module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ClosedSubPurePureData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework

theorem L2Filtration.addIdentity_607 {L : Type*} [CompleteRankLattice L] (y y' : L2Filtration L) :
    (y ⊔ y').firstMoment + (y ⊓ y').firstMoment = y.firstMoment + y'.firstMoment := by
  simp only [L2Filtration.stepIdentity_7]
  rw [← integral_add (L2Filtration.integrableGtStep_5 _) (L2Filtration.integrableGtStep_5 _),
    ← integral_add (L2Filtration.integrableGtStep_5 _) (L2Filtration.integrableGtStep_5 _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [L2Filtration.stepIdentity_23, L2Filtration.stepIdentity_11]
  linarith [RealValuedLattice.val_sup_add_val_inf (y.step a) (y'.step a)]

theorem L2Filtration.stepIdentityEq_4 {L : Type*} [CompleteRankLattice L] (y y' : L2Filtration L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [L2Filtration.stepIdentity_23, L2Filtration.stepIdentity_11, L2Filtration.stepEqBot]
  split_ifs <;> simp

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem SubSubConditionCondition.isomorphicImpl {s : Set (T.Sub ι)} (h : T.SubSubConditionCondition s S) (h' : T.SubSubConditionCondition s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem addIdentity_78 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toLatticeSystem.logIndex (S ⊔ S') + T.toLatticeSystem.logIndex (S ⊓ S') = T.toLatticeSystem.logIndex S + T.toLatticeSystem.logIndex S' :=
  LatticeSystem.addIdentity_78 ⟨S, hS⟩ ⟨S', hS'⟩
end ClosedSubmoduleSystem

namespace ClosedSubPurePureData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T)

def RangeStepCondition_3 (y : M.F) (n : T.Sub Unit) : Prop := T.SubSubConditionCondition (Set.range fun β => T.scale (-β) (b.grpOver (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem mvPolynomialNeIsHomogeneous (S : M.Sub Unit) : b.grpOver S ∈ T.C Unit := (b.pure S).1.1

theorem RangeStepCondition_3.le (h : b.RangeStepCondition_3 y n) (β : ℝ) : T.scale (-β) (b.grpOver (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem RangeStepCondition_3.stepLeN (h : b.RangeStepCondition_3 y n) : b.grpOver (y.step 0) ≤ n := by
  simpa only [neg_zero, ClosedSubmoduleSystem.sIdentity (mvPolynomialNeIsHomogeneous _)] using h.le 0

theorem RangeStepCondition_3.mono (h : b.RangeStepCondition_3 y n) (h' : b.RangeStepCondition_3 y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((ClosedSubmoduleSystem.monotoneInProof _ (mvPolynomialNeIsHomogeneous _) (mvPolynomialNeIsHomogeneous _)).2 (b.grpOver.mono (le β))).trans (h'.le β)

theorem RangeStepCondition_3.natAbsInProof (h : b.RangeStepCondition_3 y n) (c : ℝ) : b.RangeStepCondition_3 (y.shift c) (T.scale (-c) n) := by
  have term : ∀ β, T.scale (-(β + c)) (b.grpOver ((y.shift c).step (β + c))) =
      T.scale (-c) (T.scale (-β) (b.grpOver (y.step β))) := fun β => by
    rw [L2Filtration.natAbsEqStep, add_sub_cancel_right, ← ClosedSubmoduleSystem.singleEqMul _ _ (mvPolynomialNeIsHomogeneous _), neg_add, add_comm]
  refine ⟨T.scale_mem_C _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (ClosedSubmoduleSystem.monotoneInProof _ (T.scale_mem_C _ _ (mvPolynomialNeIsHomogeneous _)) h.1).2 (h.le β)
  · have back : B = T.scale (-c) (T.scale c B) := by rw [← ClosedSubmoduleSystem.singleEqMul _ _ hB, neg_add_cancel, ClosedSubmoduleSystem.sIdentity hB]
    have hCBound_2 := T.scale_mem_C c B hB
    rw [back, ClosedSubmoduleSystem.monotoneInProof _ h.1 hCBound_2]
    refine h.2.2 _ hCBound_2 (Set.forall_mem_range.2 fun    β => ?_)
    rw [← ClosedSubmoduleSystem.monotoneInProof (-c) (T.scale_mem_C _ _ (mvPolynomialNeIsHomogeneous    _)) hCBound_2, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.mass = 1)
include hm

theorem stepInProof_7 : b.RangeStepCondition_3 0 T.o := by
  have ho : T.o ∈ T.C Unit := SubmoduleSystem.Sub.nIdentity T.o ▸ ClosedSubmoduleSystem.hSSIdentityMem
  have top : b.grpOver (⊤ : M.Sub Unit) = T.o := (b.subIdentity_2 hm).trans (SubmoduleSystem.Sub.nIdentity _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [L2Filtration.stepEqBot]
    split_ifs with hβ
    · rw [top]
      exact T.scale_le _ (neg_nonneg.2 hβ) _ ho
    · rw [b.subEqBot, ClosedSubmoduleSystem.subEqBot_4]
      exact bot_le
  · simpa only [L2Filtration.stepEqBot, le_refl, ite_true, top, neg_zero, ClosedSubmoduleSystem.sIdentity ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem existsMassSub (y : M.F) : ∃ n ∈ T.L Unit, b.RangeStepCondition_3 y n ∧ T.toLatticeSystem.logIndex n = y.firstMoment := by
  have mass : totalRank (M.Sub Unit) = 1 := hm
  have e : (fun β => T.localRank (b.grpOver (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then ArithmeticProofFramework.totalRank (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, FiniteMassSubmoduleSystem.subCardEq]
  rw [L2Filtration.stepIdentity_7, ← e]
  exact ClosedSubmoduleSystem.rangeEqCard (fun β => (b.pure _).1) (fun _ _ le => b.grpOver.mono (y.anti le))
    (e ▸ L2Filtration.integrableGtStep_5 y)

theorem RangeStepCondition_3.zModIff (h : b.RangeStepCondition_3 y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.existsMassSub hm y
  ClosedSubmoduleSystem.SubSubConditionCondition.isomorphicImpl h' h ▸ mem

theorem RangeStepCondition_3.integralIdentity (h : b.RangeStepCondition_3 y n) : T.toLatticeSystem.logIndex n = y.firstMoment :=
  let ⟨_, _, h', integralIdentity⟩ := b.existsMassSub hm y
  ClosedSubmoduleSystem.SubSubConditionCondition.isomorphicImpl h' h ▸ integralIdentity

theorem RangeStepCondition_3.stepLeAntisymm (h : b.RangeStepCondition_3 y n) : b.RangeStepCondition_3 (y ⊔ 0) (n ⊔ T.o) := by
  have zero := stepInProof_7 (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.existsMassSub hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [L2Filtration.stepEqBot] at term
  rw [L2Filtration.stepIdentity_23, L2Filtration.stepEqBot]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem RangeStepCondition_3.integralIdentityIdentity_30 (h : b.RangeStepCondition_3 y n) : T.toLatticeSystem.logIndex (n ⊓ T.o) = (y ⊓ 0).firstMoment := by
  have zero := stepInProof_7 (b := b) hm
  have e := ClosedSubmoduleSystem.addIdentity_78 (h.zModIff hm) (zero.zModIff hm)
  rw [(h.stepLeAntisymm hm).integralIdentity hm, h.integralIdentity hm, zero.integralIdentity hm] at e
  linarith [L2Filtration.addIdentity_607 y 0]

theorem RangeStepCondition_3.degreeOfLeN (h : b.RangeStepCondition_3 y n) (h' : b.RangeStepCondition_3 y' n') (e : (y ⊔ y').firstMoment ≤ T.toLatticeSystem.logIndex (n ⊔ n')) :
    b.RangeStepCondition_3 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', integralIdentity⟩ := b.existsMassSub hm (y ⊓ y')
  refine ClosedSubmoduleSystem.sIdentity_17 mem ((T.L _).inf_mem (h.zModIff hm) (h'.zModIff hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have cNePow := ClosedSubmoduleSystem.addIdentity_78 (h.zModIff hm) (h'.zModIff hm)
  rw [h.integralIdentity hm, h'.integralIdentity hm] at cNePow
  linarith [L2Filtration.addIdentity_607 y y']

theorem RangeStepCondition_3.stepBoundInProof_15 (h : b.RangeStepCondition_3 y n) (h' : b.RangeStepCondition_3 y' n')
    (e : (y ⊔ y').firstMoment ≤ T.toLatticeSystem.logIndex (n ⊔ n')) : b.grpOver (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (stepInProof_7 (b := b) hm).zModIff hm
  have hn := (T.L _).inf_mem (h.zModIff hm) ho
  have hn' := (T.L _).inf_mem (h'.zModIff hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.existsMassSub hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine ClosedSubmoduleSystem.sIdentity_17 ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have cNePow := ClosedSubmoduleSystem.addIdentity_78 hn hn'
    have hAddIdentityIdentity_7 := L2Filtration.addIdentity_607 (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.integralIdentityIdentity_30 hm, h'.integralIdentityIdentity_30 hm, (h.degreeOfLeN hm h' e).integralIdentityIdentity_30 hm] at cNePow
    rw [← inf_inf_distrib_right, ← L2Filtration.stepIdentityEq_4] at hAddIdentityIdentity_7
    rw [hN.integralIdentityIdentity_30 hm]
    linarith
  rw [eq]
  exact le_inf hN.stepLeN ((b.pure _).1.2.1.trans (SubmoduleSystem.Sub.nIdentity _).le)
end ClosedSubPurePureData

end ArithmeticProofFramework
