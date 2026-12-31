import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreNonrootMeasureGeneratedPower


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 非下降的实际后继把拥有者的原测度读回严格较早的前驱，不需要提前给定
    前驱相对幂集。原序列登记仍在拥有者行上，使用同一步的原行码与原载荷。 -/
theoremₛ js_local_core_nonroot_different_owner_nondrop_measure_return_l
    {ω T Q G E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
      O R P V Kowner Kparent Seq H U : M.Domain}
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
    (measureP : Js_phalanx_normal_measure_d P κ U) :
    ∃ A ν row, Rd_entry_d i A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
      Em_source_d ω κ ℓ P F ∧ Js_owner_measure_d (ZFC.models_zf_l ZC) ω P κ ℓ F H U := by
  obtain_dep ⟨loc, agree, _, K₀, K₁, earlyκ, ownerκ⟩ :=
    js_local_core_nonroot_original_move_agreement_l (ZFC.models_zf_l ZC) step nondrop actualArrow
      owner ownerTrans predecessor ownerSource parentSource
  obtain_dep ⟨familyP, ownerMeasureP⟩ :=
    js_local_core_nonroot_owner_measure_generated_power_l ZC ownerSource ownerκ earlyκ
      loc agree ownerMeasure measureP
  obtain_dep ⟨A, ν, row, seqRow, rowMem, triple⟩ :=
    sequenceMoves step.owner_row owner.1.1 step.operation_row step.payload
  exact ⟨A, ν, row, seqRow, rowMem, triple, familyP, ownerMeasureP⟩

/-- 若前驱原行另有一个同载荷 `(κ, ℓ, F)` 的实际操作，则把上面的读返结果
    登记到前驱行，直接给出 4.8 下游 absorption 所需的固定 extender 与 `U`。
    该同载荷操作的存在是本声明的独立实质前提，不从前驱相对幂集推出。 -/
theoremₛ js_local_core_nonroot_different_owner_absorption_of_predecessor_payload_l
    {ω T Q G E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
      O R P V Kowner Kparent Seq H U : M.Domain}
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
    (predecessorPayload : ∃ p₀, Rd_entry_d k p₀ E ∧ It_payload_d p₀ κ ℓ F) :
    ∃ A ν row, Rd_entry_d k A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
      Em_source_d ω κ ℓ P F ∧ Js_owner_measure_d (ZFC.models_zf_l ZC) ω P κ ℓ F H U := by
  obtain_dep ⟨_, _, _, _, _, _, familyP, ownerMeasureP⟩ :=
    js_local_core_nonroot_different_owner_nondrop_measure_return_l ZC step nondrop
      actualArrow owner ownerTrans predecessor ownerSource parentSource sequenceMoves
      ownerMeasure measureP
  obtain_dep ⟨p₀, move₀, payload₀⟩ := predecessorPayload
  obtain_dep ⟨A, ν, row, seqRow, rowMem, triple⟩ :=
    sequenceMoves step.predecessor_row predecessor.1.1 move₀ payload₀
  exact ⟨A, ν, row, seqRow, rowMem, triple, familyP, ownerMeasureP⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
