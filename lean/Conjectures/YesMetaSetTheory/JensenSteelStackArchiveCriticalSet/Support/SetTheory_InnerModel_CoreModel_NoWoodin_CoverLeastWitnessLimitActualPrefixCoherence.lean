import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitBranchSquare

/-!
# Claim 5.4：实际前缀限制的后继同步

本叶从同一原树的实际 `Js_phalanx_restriction_d` 产生
`Js_least_witness_limit_prefix_coherence_d.steps` 所需的共同后继前驱。
证明沿用原树的实际前驱，再经限制读回把它保留在前缀树中；不另选前驱。

本叶同时记录两个接口缺口：高度为 `η` 的前缀树不能承载进入顶列 `η` 的
`It_pred_d`，实际限制也不能给出当前签名的 `top_sync`。因此这里不把空的
相干证书喂给极限消费者，也不声称已经完成 Claim 5.4 的 coherent-initialSegment 构造。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe v
variable {Target : Structure.{v}}

/-- 实际前缀限制同步顶列以下的每一个旧列。 -/
theoremₛ js_least_witness_limit_prefix_old_columns_of_restriction_l
    {height order models maps moves applied degrees nus lambdas drops
      prefixOrder prefixModels prefixMaps prefixMoves prefixApplied prefixDegrees
      prefixNus prefixLambdas prefixDrops : Target.Domain}
    (cut : Js_phalanx_restriction_d height order models maps moves applied degrees nus
      lambdas drops prefixOrder prefixModels prefixMaps prefixMoves prefixApplied
      prefixDegrees prefixNus prefixLambdas prefixDrops) :
    ∀ index column, Target.mem column height →
      (Rd_entry_d index column prefixOrder ↔ Rd_entry_d index column order) := by
  intro index column hcolumn
  exact (cut.order index column).trans (and_iff_left hcolumn)

variable (modelZF : Target.Models ZF)

/-- 原树在后继列的实际前驱经真实前缀限制仍是同一个前驱。
    结论正是相干前缀的 `steps` 字段；这里不需要额外的根成员前提。 -/
theoremₛ js_least_witness_limit_prefix_steps_of_restriction_l
    {root height limitHeight order models maps moves applied degrees nus lambdas drops
      prefixOrder prefixModels prefixMaps prefixMoves prefixApplied prefixDegrees
      prefixNus prefixLambdas prefixDrops : Target.Domain}
    (tree : Js_phalanx_tables_d modelZF root limitHeight order models maps moves applied
      degrees nus lambdas drops)
    (cut : Js_phalanx_restriction_d height order models maps moves applied degrees nus
      lambdas drops prefixOrder prefixModels prefixMaps prefixMoves prefixApplied
      prefixDegrees prefixNus prefixLambdas prefixDrops)
    (heightOrdinal : Target.IsOrdinal height)
    (inside : Target.MemberSubset height limitHeight)
    {successor predecessor : Target.Domain}
    (hheight : Target.mem successor height)
    (hsucc : Target.SuccessorOf successor predecessor) :
    Js_cover_copy_successor_d prefixOrder order prefixDrops drops successor := by
  obtain ⟨actual, hactual, oldPred⟩ :=
    tree.order.predecessor predecessor successor (inside successor hheight) hsucc
  have hactualHeight : Target.mem actual height :=
    heightOrdinal.transitive successor hheight actual hactual
  have prefixPred : It_pred_d prefixOrder actual successor := by
    refine ⟨hactual, ?_⟩
    intro index
    exact (cut.order index successor).trans
      ((and_iff_left hheight).trans
        ((oldPred index).trans
          (or_congr Iff.rfl
            ((cut.order index actual).trans (and_iff_left hactualHeight)).symm)))
  exact ⟨⟨actual, prefixPred, ⟨hactual, oldPred⟩⟩, fun hdrop => (cut.drop successor).mpr ⟨hdrop, hheight⟩⟩

/-- 高度为 `height` 的前缀树不可能带有进入其顶列的 `It_pred_d`。
    这是因为该前驱关系会迫使顶列出现自反边，继而违反序数反自反性。 -/
theoremₛ js_least_witness_limit_prefix_predecessor_not_of_prefix_tree_l
    {root height prefixOrder prefixModels prefixMaps prefixMoves prefixApplied
      prefixDegrees prefixNus prefixLambdas prefixDrops : Target.Domain}
    (prefixTree : Js_phalanx_tables_d modelZF root height prefixOrder prefixModels
      prefixMaps prefixMoves prefixApplied prefixDegrees prefixNus prefixLambdas
      prefixDrops)
    {index : Target.Domain}
    (pred : It_pred_d prefixOrder index height) : False := by
  have top : Rd_entry_d height height prefixOrder :=
    (pred.2 height).mpr (Or.inl rfl)
  exact KP.mem_irrefl_d (ZF.modelsKP modelZF) height
    (prefixTree.order.bound height height top).2

/-- 当前 `top_sync` 签名不能由实际前缀限制产生：限制排除前缀序的顶列，
    而原树在顶列有自反边。 -/
theoremₛ js_least_witness_limit_prefix_top_sync_not_of_restriction_l
    {root height limitHeight order models maps moves applied degrees nus lambdas drops
      prefixOrder prefixModels prefixMaps prefixMoves prefixApplied prefixDegrees
      prefixNus prefixLambdas prefixDrops : Target.Domain}
    (tree : Js_phalanx_tables_d modelZF root limitHeight order models maps moves applied
      degrees nus lambdas drops)
    (prefixTree : Js_phalanx_tables_d modelZF root height prefixOrder prefixModels
      prefixMaps prefixMoves prefixApplied prefixDegrees prefixNus prefixLambdas
      prefixDrops)
    (cut : Js_phalanx_restriction_d height order models maps moves applied degrees nus
      lambdas drops prefixOrder prefixModels prefixMaps prefixMoves prefixApplied
      prefixDegrees prefixNus prefixLambdas prefixDrops)
    (heightMem : Target.mem height limitHeight) :
    ¬ (∀ index witness, Target.mem witness height →
      (Rd_entry_d index height prefixOrder ↔ Rd_entry_d index height order)) := by
  intro topSync
  have noTop : ¬ Rd_entry_d height height prefixOrder := by
    intro entry
    exact KP.mem_irrefl_d (ZF.modelsKP modelZF) height
      ((cut.order height height).mp entry).2
  exact noTop ((topSync height root prefixTree.last_root).mpr
    (tree.order.refl height heightMem))


/-- Restriction through a retained column preserves and reflects the entire
predecessor column, including that column's reflexive entry. -/
theoremₛ js_least_witness_limit_prefix_pred_iff_of_restriction_l
    {height order models maps moves applied degrees nus lambdas drops
      prefixOrder prefixModels prefixMaps prefixMoves prefixApplied prefixDegrees
      prefixNus prefixLambdas prefixDrops previous column : Target.Domain}
    (cut : Js_phalanx_restriction_d height order models maps moves applied degrees nus
      lambdas drops prefixOrder prefixModels prefixMaps prefixMoves prefixApplied
      prefixDegrees prefixNus prefixLambdas prefixDrops)
    (heightOrdinal : Target.IsOrdinal height)
    (columnInside : Target.mem column height) :
    It_pred_d prefixOrder previous column ↔ It_pred_d order previous column := by
  have agrees c (hc : Target.mem c height) i :
      Rd_entry_d i c prefixOrder ↔ Rd_entry_d i c order :=
    (cut.order i c).trans (and_iff_left hc)
  constructor
  · intro pred
    have previousInside := heightOrdinal.transitive column columnInside previous pred.1
    refine ⟨pred.1, fun i => ?_⟩
    exact (agrees column columnInside i).symm.trans
      ((pred.2 i).trans (or_congr Iff.rfl (agrees previous previousInside i)))
  · intro pred
    have previousInside := heightOrdinal.transitive column columnInside previous pred.1
    refine ⟨pred.1, fun i => ?_⟩
    exact (agrees column columnInside i).trans
      ((pred.2 i).trans (or_congr Iff.rfl (agrees previous previousInside i).symm))

/-- Actual prefixes that contain the marked columns give the no-drop
limit-row recovery on the original diagram. -/
theoremₛ js_least_witness_limit_active_row_recovery_of_inclusive_restrictions_l
    (C : Target.Models ZFC)
    {ω a α ξ T Q G E d Y S τ Ξ W A K N L D : Target.Domain}
    (system : Js_least_witness_limit_system_d (ZFC.models_zf_l C)
      ω α ξ T Q G d Y S τ Ξ W)
    (succ : Target.SuccessorOf α ξ)
    (branch : It_branch_d ξ T Ξ)
    (prefixes : ∀ η i m X R incoming, Target.mem η Ξ →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l C)
        ω ξ T Q G d Y S W η i m X R incoming →
      ∃ height U Q' G' E' A' K' N' L' D',
        Js_phalanx_tables_d (ZFC.models_zf_l C) a height U Q' G' E' A' K' N' L' D' ∧
        Js_phalanx_restriction_d height T Q G E A K N L D U Q' G' E' A' K' N' L' D' ∧
        Target.mem η height ∧ It_pred_d U i η)
    (stable : ∃ i m B R incoming, Target.mem τ Ξ ∧
      Js_least_witness_limit_leg_d (ZFC.models_zf_l C)
        ω ξ T Q G d Y S W τ i m B R incoming ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) m Y S ∧
      Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) m Y S) :
    Js_least_witness_limit_active_row_recovery_d C ω α ξ T Q G d Y S τ Ξ W := by
  refine js_least_witness_limit_active_row_recovery_no_drop_l C system succ ?_ stable
  apply js_least_witness_limit_branch_commute_of_predecessors_l
    (ZFC.models_zf_l C) system branch
  intro η i m X R incoming member leg
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, tree, restriction, inside, predecessor⟩ :=
    prefixes η i m X R incoming member leg
  exact (js_least_witness_limit_prefix_pred_iff_of_restriction_l
    restriction tree.order.ordinal inside).mp predecessor

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
