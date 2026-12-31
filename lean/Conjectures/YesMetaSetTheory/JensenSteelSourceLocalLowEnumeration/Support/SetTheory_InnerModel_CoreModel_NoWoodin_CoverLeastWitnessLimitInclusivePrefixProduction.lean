import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitActualPrefixCoherence

/-!
# Claim 5.4：保留标记列的 inclusive initialSegment 生产

本叶从同一原 phalanx 树和标记列 `η` 的实际前驱数据出发，取高度 `η` 的
序数后继，并用 `Js_phalanx_tables_d.prefix_l` 产生精确限制。由于标记列
属于该高度，原前驱列、模型行以及从原前驱到 `η` 的实际映射都保留在前缀中。
随后只把这个真实前缀交给既有的 inclusive-restrictions 恢复接口。

这里不证明原树中真正选定的前驱存在，也不在严格高度 `η` 的前缀上使用
`top_sync`。因此本叶是 Claim 5.4 的局部生产与消费证明，不是整个极限步。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe v
variable {Target : Structure.{v}}

/-- 极限序数中任一标记列的序数后继仍属于该极限序数。 -/
theoremₛ js_least_witness_limit_successor_mem_of_member_l
    (modelZF : Target.Models ZF)
    {limit η next : Target.Domain}
    (limitOrdinal : Target.IsLimitOrdinal limit)
    (member : Target.mem η limit)
    (successor : Target.SuccessorOf next η) :
    Target.mem next limit := by
  have ηOrdinal : Target.IsOrdinal η := limitOrdinal.1.mem member
  have nextOrdinal : Target.IsOrdinal next :=
    KP.successor_isOrdinal (ZF.modelsKP modelZF) ηOrdinal successor
  obtain ⟨larger, largerMem, ηLarger⟩ := limitOrdinal.2.2 η member
  have largerOrdinal : Target.IsOrdinal larger := limitOrdinal.1.mem largerMem
  have below : Target.MemberSubset next larger := by
    intro value valueNext
    rcases (successor value).mp valueNext with valueη | same
    · exact largerOrdinal.transitive η ηLarger value valueη
    · have valueEq : value = η := modelZF.1.eq_of_same_members value η same
      exact valueEq ▸ ηLarger
  exact KP.ordinal_mem_transitive_of_subset_l (ZF.modelsKP modelZF)
    nextOrdinal largerOrdinal below limitOrdinal.1.transitive largerMem

/-- 从原树、标记列和给定原前驱生产高度 `η+1` 的精确 inclusive initialSegment。
    输出同时保留标记列、原前驱、模型行、进入标记列的实际映射及顶列同步。 -/
theoremₛ js_least_witness_limit_inclusive_prefix_data_l
    (modelZF : Target.Models ZF)
    {ω root limit η next diagramHeight order models maps moves applied degrees nus lambdas drops
      : Target.Domain}
    (tree : Js_phalanx_tables_d modelZF root limit order models maps moves applied
      degrees nus lambdas drops)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP modelZF)) ω diagramHeight order models maps)
    (limitOrdinal : Target.IsLimitOrdinal limit)
    (member : Target.mem η limit)
    (successor : Target.SuccessorOf next η)
    (afterRoots : Target.mem root next)
    {predecessor model : Target.Domain}
    (predecessorColumn : It_pred_d order predecessor η)
    (modelRow : Rd_entry_d predecessor model models) :
    ∃ U Q' G' E' A' K' N' L' D' incoming,
      Js_phalanx_tables_d modelZF root next U Q' G' E' A' K' N' L' D' ∧
      Js_phalanx_restriction_d next order models maps moves applied degrees nus
        lambdas drops U Q' G' E' A' K' N' L' D' ∧
      Target.mem η next ∧
      Target.mem predecessor next ∧
      It_pred_d U predecessor η ∧
      Rd_entry_d predecessor model Q' ∧
      It_map_d G' predecessor η incoming ∧
      (∀ index, Rd_entry_d index η U ↔ Rd_entry_d index η order) := by
  have nextMem : Target.mem next limit :=
    js_least_witness_limit_successor_mem_of_member_l modelZF limitOrdinal member successor
  obtain_dep ⟨U, Q', G', E', A', K', N', L', D', prefixTree, cut⟩ :=
    tree.prefix_l modelZF nextMem afterRoots
  have ηNext : Target.mem η next := successor.predecessor_mem
  have ηOrdinal : Target.IsOrdinal η := limitOrdinal.1.mem member
  have nextOrdinal : Target.IsOrdinal next :=
    KP.successor_isOrdinal (ZF.modelsKP modelZF) ηOrdinal successor
  have predecessorNext : Target.mem predecessor next :=
    nextOrdinal.transitive η ηNext predecessor predecessorColumn.1
  have prefixPredecessor : It_pred_d U predecessor η :=
    (js_least_witness_limit_prefix_pred_iff_of_restriction_l
      cut nextOrdinal ηNext).mpr predecessorColumn
  have prefixRow : Rd_entry_d predecessor model Q' :=
    (cut.model predecessor model).mpr ⟨predecessorNext, modelRow⟩
  have predecessorLimit : Target.mem predecessor limit :=
    limitOrdinal.1.transitive η member predecessor predecessorColumn.1
  have predecessorEdge : Rd_entry_d predecessor η order :=
    (predecessorColumn.2 predecessor).mpr
      (Or.inr (tree.order.refl predecessor predecessorLimit))
  obtain_dep ⟨incoming, incomingMap⟩ := diagram.map_l modelZF predecessorEdge
  have prefixIncoming : It_map_d G' predecessor η incoming :=
    (cut.map predecessor η incoming).mpr ⟨ηNext, incomingMap⟩
  refine ⟨U, Q', G', E', A', K', N', L', D', incoming, prefixTree, cut,
    ηNext, predecessorNext, prefixPredecessor, prefixRow, prefixIncoming, ?_⟩
  intro index
  exact (cut.order index η).trans (and_iff_left ηNext)

/-- 给定每个实际极限腿的原前驱列，生产既有恢复定理所需的真实 `prefixes`
    字段。前缀高度取标记列的序数后继，因此不会在严格前缀上伪造顶列同步。 -/
theoremₛ js_least_witness_limit_inclusive_prefixes_of_original_predecessors_l
    (C : Target.Models ZFC)
    {ω a α ξ T Q G E d Y S τ Ξ W A K N L D : Target.Domain}
    (system : Js_least_witness_limit_system_d (ZFC.models_zf_l C)
      ω α ξ T Q G d Y S τ Ξ W)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l C) a ξ T Q G E A K N L D)
    (branch : It_branch_d ξ T Ξ)
    (limitOrdinal : Target.IsLimitOrdinal ξ)
    (rootBefore : ∀ η, Target.mem η Ξ → a = η ∨ Target.mem a η)
    (originalPredecessors : ∀ η i m X R incoming,
      Target.mem η Ξ →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l C)
        ω ξ T Q G d Y S W η i m X R incoming →
      It_pred_d T i η) :
    ∀ η i m X R incoming, Target.mem η Ξ →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l C)
        ω ξ T Q G d Y S W η i m X R incoming →
      ∃ height U Q' G' E' A' K' N' L' D',
        Js_phalanx_tables_d (ZFC.models_zf_l C) a height U Q' G' E' A' K' N' L' D' ∧
        Js_phalanx_restriction_d height T Q G E A K N L D U Q' G' E' A' K' N' L' D' ∧
        Target.mem η height ∧ It_pred_d U i η := by
  intro η i m X R incoming member leg
  have ηξ : Target.mem η ξ := branch.subset η member
  have ηOrdinal : Target.IsOrdinal η := limitOrdinal.1.mem ηξ
  obtain_dep ⟨next, _, successor⟩ :=
    KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l C)) ηOrdinal
  have afterRoots : Target.mem a next := by
    rcases rootBefore η member with rootEq | rootη
    · subst a
      exact successor.predecessor_mem
    · exact (successor a).mpr (Or.inl rootη)
  have predecessorColumn : It_pred_d T i η :=
    originalPredecessors η i m X R incoming member leg
  obtain_dep ⟨U, Q', G', E', A', K', N', L', D', _,
    prefixTree, cut, ηNext, _, prefixPredecessor, _, _, _⟩ :=
    js_least_witness_limit_inclusive_prefix_data_l (ZFC.models_zf_l C)
      tree system.diagram limitOrdinal ηξ successor afterRoots
      predecessorColumn leg.row
  exact ⟨next, U, Q', G', E', A', K', N', L', D',
    prefixTree, cut, ηNext, prefixPredecessor⟩

/-- 真实 inclusive prefixes 的实际消费者：保持原前驱数据，恢复同一个无掉落
    极限活动行。真正选定前驱的证明仍由 `originalPredecessors` 单独提供。 -/
theoremₛ js_least_witness_limit_active_row_recovery_of_original_predecessors_l
    (C : Target.Models ZFC)
    {ω a α ξ T Q G E d Y S τ Ξ W A K N L D : Target.Domain}
    (system : Js_least_witness_limit_system_d (ZFC.models_zf_l C)
      ω α ξ T Q G d Y S τ Ξ W)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l C) a ξ T Q G E A K N L D)
    (succ : Target.SuccessorOf α ξ)
    (branch : It_branch_d ξ T Ξ)
    (limitOrdinal : Target.IsLimitOrdinal ξ)
    (rootBefore : ∀ η, Target.mem η Ξ → a = η ∨ Target.mem a η)
    (originalPredecessors : ∀ η i m X R incoming,
      Target.mem η Ξ →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l C)
        ω ξ T Q G d Y S W η i m X R incoming →
      It_pred_d T i η)
    (stable : ∃ i m B R incoming, Target.mem τ Ξ ∧
      Js_least_witness_limit_leg_d (ZFC.models_zf_l C)
        ω ξ T Q G d Y S W τ i m B R incoming ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) m Y S ∧
      Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) m Y S) :
    Js_least_witness_limit_active_row_recovery_d C ω α ξ T Q G d Y S τ Ξ W := by
  refine js_least_witness_limit_active_row_recovery_of_inclusive_restrictions_l
    C (a := a) (E := E) (A := A) (K := K) (N := N) (L := L) (D := D)
    system succ branch ?_ stable
  exact js_least_witness_limit_inclusive_prefixes_of_original_predecessors_l
    C system tree branch limitOrdinal rootBefore originalPredecessors

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
