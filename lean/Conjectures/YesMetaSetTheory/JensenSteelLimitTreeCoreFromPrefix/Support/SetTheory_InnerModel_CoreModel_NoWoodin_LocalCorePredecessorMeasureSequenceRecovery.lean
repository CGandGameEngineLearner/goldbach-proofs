import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreDifferentOwnerNondropMeasureReturn
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex


/-! # 不同拥有者非下降步的前驱序列恢复

沿原活动边把同一测度族读回较早前驱。拥有者的实际序列行若位于首次
序列分歧以下，可以在前驱自身的序列中读回同一行，从而触发 4.8 的稳定性条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- Transfer the original selected row below the first disagreement to the
predecessor's sequence, keeping the original measure family. -/
theoremₛ js_local_core_predecessor_measure_sequence_recovery_of_agreement_l
    {ω T Q G E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
      O R P V Kowner Kparent Seq H U cut B : M.Domain}
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (nondrop : ¬ M.mem s D)
    (actualArrow : b₀ = b → ¬ M.mem s D →
      ∃ j, It_map_d G k s j ∧ It_active_d (ZFC.models_zf_l ZC) ω c b₀ d j p)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c O R)
    (ownerTrans : M.TransitiveSet O)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b P V)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Kowner O R)
    (parentSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Kparent P V)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (ownerMeasure : Js_owner_measure_d (ZFC.models_zf_l ZC) ω O κ ℓ F H U)
    (measureP : Js_phalanx_normal_measure_d P κ U)
    (predecessorSequence : Rd_entry_d k B Seq)
    (sequenceAgreement : ∀ A, Rd_entry_d i A Seq →
      Js_cover_first_disagreement_d A B cut)
    (ownerIndexBelowCut : ∀ A ν row, Rd_entry_d i A Seq →
      M.mem row A → Rd_triple_d row ν κ F → M.mem ν cut) :
    ∃ A ν row, Rd_entry_d k A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
      Em_source_d ω κ ℓ P F ∧ Js_owner_measure_d (ZFC.models_zf_l ZC) ω P κ ℓ F H U := by
  obtain_dep ⟨A, ν, row, ownerSequence, rowMem, triple, familyP, ownerMeasureP⟩ :=
    js_local_core_nonroot_different_owner_nondrop_measure_return_l ZC step nondrop
      actualArrow owner ownerTrans predecessor ownerSource parentSource sequenceMoves
      ownerMeasure measureP
  have νcut : M.mem ν cut := ownerIndexBelowCut A ν row ownerSequence rowMem triple
  have rowB : M.mem row B :=
    ((sequenceAgreement A ownerSequence).below ν row κ F νcut triple).mp rowMem
  exact ⟨B, ν, row, predecessorSequence, rowB, triple, familyP, ownerMeasureP⟩

/-- 4.8 条款 (2) 的直接消费者：前驱自身的序列登记与同一测度族立即违反
    原稳定性禁止项。该结论对应 `PhalanxOverflowStability` 中不同拥有者
    分支的 `excludesReturned`，不经过前驱活动操作。 -/
theoremₛ js_local_core_predecessor_measure_sequence_conflict_l
    {ω Ω T Q G E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
      O R P V Kowner Kparent Seq H U cut B γ : M.Domain}
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (nondrop : ¬ M.mem s D)
    (actualArrow : b₀ = b → ¬ M.mem s D →
      ∃ j, It_map_d G k s j ∧ It_active_d (ZFC.models_zf_l ZC) ω c b₀ d j p)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c O R)
    (ownerTrans : M.TransitiveSet O)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b P V)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Kowner O R)
    (parentSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Kparent P V)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (ownerMeasure : Js_owner_measure_d (ZFC.models_zf_l ZC) ω O κ ℓ F H U)
    (measureP : Js_phalanx_normal_measure_d P κ U)
    (predecessorSequence : Rd_entry_d k B Seq)
    (sequenceAgreement : ∀ A, Rd_entry_d i A Seq →
      Js_cover_first_disagreement_d A B cut)
    (ownerIndexBelowCut : ∀ A ν row, Rd_entry_d i A Seq →
      M.mem row A → Rd_triple_d row ν κ F → M.mem ν cut)
    (height : Ra_height_d Ω P)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l ZC) P γ)
    (cofinality : Js_internal_cofinality_d P κ γ)
    (stable : Js_phalanx_sequence_stable_at_d (ZFC.models_zf_l ZC) ω Ω Q Seq k) : False := by
  obtain_dep ⟨A, ν, row, sequenceRow, rowMem, triple, familyP, _⟩ :=
    js_local_core_predecessor_measure_sequence_recovery_of_agreement_l ZC
      step nondrop actualArrow owner ownerTrans predecessor ownerSource parentSource
      sequenceMoves ownerMeasure measureP predecessorSequence sequenceAgreement ownerIndexBelowCut
  exact stable step.predecessor_row predecessor.1.1 sequenceRow height largest cofinality
    ⟨ν, row, ℓ, F, rowMem, triple, familyP⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
