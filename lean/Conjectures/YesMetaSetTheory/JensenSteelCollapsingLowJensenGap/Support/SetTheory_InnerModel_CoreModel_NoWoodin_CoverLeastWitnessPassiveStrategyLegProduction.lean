import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveConeFromActualPrefix
import Conjectures.YesMetaSetTheory.JensenSteelOrderedCoverWitnessCuts.CoverLeastWitnessCoherentPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixUnion
import Conjectures.YesMetaSetTheory.IterationLimitPrefix.Proof
import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead

/-!
# Claim 5.4：从极小见证前缀策略生产被动极限的实际入腿

本叶把第 105 轮消费者的 `prefixStrategyLegs` 从原尾图的策略边实际生产出来，
而不是把已经给定的实际极限映射重新命名。首先，两个共享同一末节点的最短
见证前缀都限制到同一原环境行；限制的复合给出前缀之间的完整原比较图限制。
两条策略选出的原尾图入腿由该原图的函数性相等。随后，每条前缀的策略边经
原尾图到实际核心的顶边读回，由实际核心的 `map_l` 产生进入同一极限节点的
映射，并调用第 105 轮消费者取得规范极限锥和共享末节点的实际锥腿。

这里不证明不同策略选出的不同原树之间的扩张相容性，也不另行假定最终直极限
或共同锥。原尾图顶边的实际核心读回仍是显式几何前提。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u

/-- 共享末节点的两个最短见证前缀给出同一原比较图的逐列限制；两条原尾图
    入腿也由原图函数性相等。模型码、底层集合和 Membership 关系的同一性
    使用原模型表及 `smdl_unique_l`，不使用极限锥。 -/
theoremₛ js_least_witness_passive_limit_shared_pivot_comparison_l
    {M : Structure.{u}} (zmodel : M.Models ZF)
    {ω a δ F B W : M.Domain} {ambient : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d zmodel ω a δ F B W ambient)
    {leftIndex leftCode rightIndex rightCode : M.Domain}
    {leftRow rightRow : Fin 11 → M.Domain}
    (leftEntry : Rd_entry_d leftIndex leftCode F)
    (rightEntry : Rd_entry_d rightIndex rightCode F)
    (leftCodeRow : Rt_tuple_d leftRow leftCode)
    (rightCodeRow : Rt_tuple_d rightRow rightCode)
    (nestedHeights : M.MemberSubset (leftRow 0) (rightRow 0))
    {pivot leftModel rightModel leftSet leftRel rightSet rightRel
      leftIncoming rightIncoming : M.Domain}
    (leftLast : M.SuccessorOf (leftRow 0) pivot)
    (rightLast : M.SuccessorOf (rightRow 0) pivot)
    (leftModelRow : Rd_entry_d pivot leftModel (leftRow 2))
    (rightModelRow : Rd_entry_d pivot rightModel (rightRow 2))
    (leftModelProof : Smdl_d (kp_pair_l (ZF.modelsKP zmodel)) leftModel leftSet leftRel)
    (rightModelProof : Smdl_d (kp_pair_l (ZF.modelsKP zmodel)) rightModel rightSet rightRel)
    (leftIncomingMap : It_map_d (ambient 3) pivot δ leftIncoming)
    (rightIncomingMap : It_map_d (ambient 3) pivot δ rightIncoming) :
    Js_cover_tree_restriction_d leftRow ambient ∧
    Js_cover_tree_restriction_d rightRow ambient ∧
    Js_cover_tree_restriction_d leftRow rightRow ∧
    leftModel = rightModel ∧ leftSet = rightSet ∧ leftRel = rightRel ∧
    leftIncoming = rightIncoming := by
  have leftCut := source.family.row_cut_l zmodel leftEntry leftCodeRow
  have rightCut := source.family.row_cut_l zmodel rightEntry rightCodeRow
  have nested : Js_cover_tree_restriction_d leftRow rightRow :=
    Js_cover_tree_restriction_d.of_ordered_cuts_l
      leftCut.restriction rightCut.restriction nestedHeights
  have sameModel := js_least_witness_terminal_model_agrees_of_shared_pivot_l
    zmodel source leftEntry rightEntry leftCodeRow rightCodeRow
    leftLast rightLast leftModelRow rightModelRow leftModelProof rightModelProof
  obtain_dep ⟨leftKey, leftTag, leftGraph⟩ := leftIncomingMap
  obtain_dep ⟨rightKey, rightTag, rightGraph⟩ := rightIncomingMap
  have sameIncoming : leftIncoming = rightIncoming :=
    source.family.ambient.tree.maps.2 leftKey leftIncoming rightIncoming leftGraph
      (kpair_unique_l M zmodel.1 rightTag leftTag ▸ rightGraph)
  exact ⟨leftCut.restriction, rightCut.restriction, nested,
    sameModel.1, sameModel.2.1, sameModel.2.2, sameIncoming⟩

/-- 从原尾图的策略边生产第 105 轮消费者的全部实际极限入腿，并读出共享
    末节点的一条真实锥腿。消费者输出的极限锥由实际核心的极限前缀定理
    构造；本定理不输入共同锥，也不输入已经成形的 `prefixStrategyLegs`。 -/
theoremₛ js_least_witness_passive_limit_common_cone_of_strategy_edges_l
    {M : Structure.{u}} (zmodel : M.Models ZF)
    {ω c₀ a δ F B W β T Q G E : M.Domain}
    {ambient unionRow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d zmodel ω a δ F B W ambient)
    (union : Js_cover_prefix_union_d F δ unionRow)
    (core : It_tree_core_d zmodel ω c₀ β T Q G E)
    (heightMem : M.mem δ β) (limit : M.IsLimitOrdinal δ)
    (readModels : ∀ index code, M.mem index δ →
      (Rd_entry_d index code Q ↔ Rd_entry_d index code (unionRow 2)))
    (readTopOrder : ∀ index, Rd_entry_d index δ (ambient 1) → Rd_entry_d index δ T)
    (strategyEdges : ∀ {recordIndex recordCode : M.Domain}
      {row : Fin 11 → M.Domain} {index : M.Domain},
      Rd_entry_d recordIndex recordCode F → Rt_tuple_d row recordCode →
      M.SuccessorOf (row 0) index → Rd_entry_d index δ (ambient 1))
    {leftIndex leftCode rightIndex rightCode : M.Domain}
    {leftRow rightRow : Fin 11 → M.Domain}
    (leftEntry : Rd_entry_d leftIndex leftCode F)
    (rightEntry : Rd_entry_d rightIndex rightCode F)
    (leftCodeRow : Rt_tuple_d leftRow leftCode)
    (rightCodeRow : Rt_tuple_d rightRow rightCode)
    (nestedHeights : M.MemberSubset (leftRow 0) (rightRow 0))
    {pivot leftModel rightModel leftSet leftRel rightSet rightRel
      leftIncoming rightIncoming : M.Domain}
    (leftLast : M.SuccessorOf (leftRow 0) pivot)
    (rightLast : M.SuccessorOf (rightRow 0) pivot)
    (leftModelRow : Rd_entry_d pivot leftModel (leftRow 2))
    (rightModelRow : Rd_entry_d pivot rightModel (rightRow 2))
    (leftModelProof : Smdl_d (kp_pair_l (ZF.modelsKP zmodel)) leftModel leftSet leftRel)
    (rightModelProof : Smdl_d (kp_pair_l (ZF.modelsKP zmodel)) rightModel rightSet rightRel)
    (leftIncomingMap : It_map_d (ambient 3) pivot δ leftIncoming)
    (rightIncomingMap : It_map_d (ambient 3) pivot δ rightIncoming) :
    ∃ prefixOrder prefixModels prefixMaps prefixMoves branchSet
        limitCode limitSet limitRel coneMap actualIncoming actualSet actualRel,
      It_tree_core_d zmodel ω c₀ δ prefixOrder prefixModels prefixMaps prefixMoves ∧
      It_branch_d δ prefixOrder branchSet ∧
      It_cone_d (kp_pair_l (ZF.modelsKP zmodel)) ω branchSet prefixModels prefixMaps
        limitCode limitSet limitRel coneMap ∧
      (∀ index incoming, Rd_entry_d index incoming coneMap ↔
        M.mem index branchSet ∧ It_map_d G index δ incoming) ∧
      (Wf_rel_d limitSet limitRel →
        It_wf_branch_d zmodel ω δ prefixOrder prefixModels prefixMaps branchSet) ∧
      Rd_entry_d pivot actualIncoming coneMap ∧
      It_map_d G pivot δ actualIncoming ∧
      Smdl_d (kp_pair_l (ZF.modelsKP zmodel)) leftModel actualSet actualRel ∧
      Smap_d (kp_pair_l (ZF.modelsKP zmodel)) ω leftModel limitCode
        actualSet limitSet actualIncoming ∧
      (∀ other, It_map_d G pivot δ other → other = actualIncoming) ∧
      Js_cover_tree_restriction_d leftRow ambient ∧
      Js_cover_tree_restriction_d rightRow ambient ∧
      Js_cover_tree_restriction_d leftRow rightRow ∧
      leftModel = rightModel ∧ leftSet = rightSet ∧ leftRel = rightRel ∧
      leftIncoming = rightIncoming := by
  have leftCut := source.family.row_cut_l zmodel leftEntry leftCodeRow
  obtain_dep ⟨leftRestriction, rightRestriction, nested, modelCodeEq, modelSetEq,
      modelRelEq, sameIncoming⟩ :=
    js_least_witness_passive_limit_shared_pivot_comparison_l
      zmodel source leftEntry rightEntry leftCodeRow rightCodeRow nestedHeights
      leftLast rightLast leftModelRow rightModelRow leftModelProof rightModelProof
      leftIncomingMap rightIncomingMap
  have prefixStrategyLegs : ∀ {recordIndex recordCode : M.Domain}
      {row : Fin 11 → M.Domain} {index : M.Domain},
      Rd_entry_d recordIndex recordCode F → Rt_tuple_d row recordCode →
      M.SuccessorOf (row 0) index → ∃ incoming, It_map_d G index δ incoming := by
    intro recordIndex recordCode row index recordEntry codeRow last
    exact core.diagram.map_l zmodel
      (readTopOrder index (strategyEdges recordEntry codeRow last))
  obtain_dep ⟨prefixOrder, prefixModels, prefixMaps, prefixMoves, branchSet,
      limitCode, limitSet, limitRel, coneMap, prefixCore, branch, cone, readCone,
      wf, selectedLegs⟩ :=
    js_least_witness_passive_limit_common_cone_of_actual_prefix_legs_l
      zmodel source union core heightMem limit readModels prefixStrategyLegs
  obtain_dep ⟨selectedPivot, selectedModel, selectedSet, selectedRel,
      selectedLast, selectedRow, selectedModelProof,
      _selectedBranch, selectedIncoming, selectedConeEntry, selectedElementary⟩ :=
    selectedLegs leftEntry leftCodeRow
  have selectedPivotEq : selectedPivot = pivot := by
    have oHeight := leftCut.row.tree.order.ordinal
    have oPivot := oHeight.mem leftLast.predecessor_mem
    have oSelected := oHeight.mem selectedLast.predecessor_mem
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP zmodel) oSelected oPivot with eq | lt | gt
    · exact eq
    · rcases (selectedLast pivot).mp leftLast.predecessor_mem with back | same
      · exact (KP.mem_irrefl_d (ZF.modelsKP zmodel) pivot
          (oPivot.transitive selectedPivot lt pivot back)).elim
      · exact (zmodel.1.eq_of_same_members pivot selectedPivot same).symm
    · rcases (leftLast selectedPivot).mp selectedLast.predecessor_mem with back | same
      · exact (KP.mem_irrefl_d (ZF.modelsKP zmodel) selectedPivot
          (oSelected.transitive pivot gt selectedPivot back)).elim
      · exact zmodel.1.eq_of_same_members selectedPivot pivot same
  subst selectedPivot
  have selectedModelEq : selectedModel = leftModel :=
    leftCut.row.tree.models.2 pivot selectedModel leftModel selectedRow leftModelRow
  subst selectedModel
  have selectedMap : It_map_d G pivot δ selectedIncoming :=
    ((readCone pivot selectedIncoming).mp selectedConeEntry).2
  have unique : ∀ other, It_map_d G pivot δ other → other = selectedIncoming :=
    fun other hother => core.diagram.map_unique_l zmodel hother selectedMap
  exact ⟨prefixOrder, prefixModels, prefixMaps, prefixMoves, branchSet,
    limitCode, limitSet, limitRel, coneMap, selectedIncoming, selectedSet,
    selectedRel, prefixCore, branch, cone, readCone, wf, selectedConeEntry,
    selectedMap, selectedModelProof, selectedElementary, unique, leftRestriction, rightRestriction,
    nested, modelCodeEq, modelSetEq, modelRelEq, sameIncoming⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
