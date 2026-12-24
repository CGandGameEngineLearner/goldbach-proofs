import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLiminf
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import Conjectures.YesMetaSetTheory.StackingLimitLocalEvaluations.CertifiedLimitSchedule
import Conjectures.YesMetaSetTheory.StackingLimitLocalEvaluations.RegularCoveringLocalEvaluation

theorem Conjectures.YesMetaSetTheory.StackingLimitLocalEvaluations :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let cut := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let archivePrefix := YesMetaZFC.SetTheory.InnerModel.Ra_archive_prefix_d (M := M)
  let liminf := YesMetaZFC.SetTheory.InnerModel.Ra_liminf_d (M := M)
  let orders := YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d (M := M)
  let evaluates := YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d K
  ∀ {ξ F θ N E η heights stages S γ L : M.Domain} {n : Nat},
    M.IsSetFunction I F →
    jensen E θ N →
    M.IsCofinalOrdinalSequence I heights η θ →
    M.IsCofinalOrdinalSequence I stages η ξ →
    (∀ i b k X A, entry i b heights → entry i k stages →
      jensen E b X → cut E X A →
      ∀ j, M.mem j ξ → (k = j ∨ M.mem k j) → archivePrefix F j b X A) →
    (∀ i i' b k X A, M.mem i' η → M.SuccessorOf i' i →
      entry i' b heights → entry i k stages →
      jensen E b X → cut E X A → ¬ archivePrefix F k b X A) →
    M.IsOrdinal γ → orders E γ N L → M.IsCofinalSubset S η →
    ∀ (marked : List M.Domain), (∀ x, x ∈ marked → M.mem x N) →
    ∀ (param form slot args value : Fin n → M.Domain),
    (∀ j, M.mem (value j) N ∧ M.mem (param j) N ∧ M.mem (form j) N ∧
      M.mem (slot j) N ∧ M.mem (args j) N) →
    (∀ j, evaluates E N L (param j) (form j) (slot j) (args j) (value j)) →
    ∃ P i b D g W k A,
      cut E N P ∧ liminf ξ F θ N P ∧ M.mem i S ∧ entry i b heights ∧
      entry i k stages ∧ M.mem k ξ ∧ M.mem b θ ∧ jensen E b D ∧
      M.IsOrdinal g ∧ orders E g D W ∧ cut E D A ∧ archivePrefix F k b D A ∧
      (∀ x, x ∈ marked → M.mem x D) ∧
      ∀ j, M.mem (value j) D ∧ M.mem (param j) D ∧ M.mem (form j) D ∧
        M.mem (slot j) D ∧ M.mem (args j) D ∧
        evaluates E D W (param j) (form j) (slot j) (args j) (value j) := by
  intro M Z
  dsimp only
  intro ξ F θ N E η heights stages S γ L n
  intro functional target heightSequence stageSequence retained nextAbsent
  intro oγ order selected marked markedN param form slot args value inputs values
  obtain ⟨P, targetCut, hLimit⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_certified_limit_from_schedule_l Z
      functional target heightSequence stageSequence retained nextAbsent
  obtain ⟨i, b, D, g, W, iS, ib, bθ, level, og, localOrder, marks, reads⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_covering_cofinal_local_evaluations_l Z
      target oγ order heightSequence selected marked markedN param form slot args value inputs values
  have iη := selected.2.1 i iS
  obtain ⟨k, ik⟩ := (stageSequence.isIncreasing.1.1.2.2 i).mp iη
  have kξ := stageSequence.value_mem iη ik
  obtain ⟨A, trace⟩ := YesMetaZFC.SetTheory.InnerModel.ra_cut_exists_l
    (YesMetaZFC.SetTheory.ZF.modelsKP Z) E D
  exact ⟨P, i, b, D, g, W, k, A, targetCut, hLimit, iS, ib, ik, kξ, bθ, level,
    og, localOrder, trace, retained i b k D A ib ik level trace k kξ (Or.inl rfl), marks, reads⟩
