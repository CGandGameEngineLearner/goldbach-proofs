import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseArchiveRowIndexedResidency
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax


/-! # 原档案索引与选择图的实际 Σ₁ 行生产

本稿把原 Skolem 图中“唯一见证”的分支读成原壳有限行证书。实际索引与选择图
分别由非循环的 `Ssk_wit_d` 证书生产；证书只使用已经位于原壳中的有限参数，
不通过 `Rd_entry_d` 关系把 `archive`、`selector` 或 `index` 偷偷放回参数列。

现有 `selected` 与 `selectorFn` 本身不给出索引或选择图的唯一 Σ₁ 见证。因此这里
把真实见证与唯一性保留为显式接口，并逐字消费上一轮的驻留定理与原档案边定理；
档案、原壳、坍塌和逆图始终是同一组对象。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal Stacking

universe u
variable {M : Structure.{u}}

section IndexedSkolemRow

variable (V : M.Models ZFC)

/-- 一个实际 Σ₁ 项在原壳中所需的有限参数语法数据。 -/
structure Js_collapsing_sigma1_row_syntax_d
    (ω c X defaultPoint C S T₀ D₀ K₀ H
      formulaCode inputIndex length params label query : M.Domain) : Prop where
  lengthMem : M.mem length ω
  paramsHull : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) params length H
  formulaMem : M.mem formulaCode C
  inputMem : M.mem inputIndex ω
  labelMem : M.mem label T₀
  inputCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes label formulaCode inputIndex
  queryCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes query label params

/-- 一个实际值的唯一 Σ₁ 见证数据；不提及档案边中的其他未知参数。 -/
structure Js_collapsing_unique_sigma1_row_data_d
    (ω c X defaultPoint C S T₀ D₀ K₀ H
      formulaCode inputIndex length params label query value : M.Domain) : Prop where
  rowSyntax : Js_collapsing_sigma1_row_syntax_d V ω c X defaultPoint C S T₀ D₀ K₀ H
    formulaCode inputIndex length params label query
  valueMem : M.mem value X
  witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X defaultPoint formulaCode inputIndex params value
  unique : ∀ candidate, M.mem candidate X →
    Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X defaultPoint formulaCode inputIndex params candidate →
    candidate = value

/-- 唯一 Σ₁ 见证在原选择图上的实际值给出原壳有限行证书。 -/
theoremₛ js_collapsing_original_graph_row_of_unique_witness_l
    {ω X T K Γ H c defaultPoint C S T₀ D₀ K₀
      formulaCode inputIndex length params label query value : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X defaultPoint C S T₀ D₀ K₀)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (data : Js_collapsing_unique_sigma1_row_data_d V ω c X defaultPoint C S T₀ D₀ K₀ H
      formulaCode inputIndex length params label query value) :
    ∃ length params label query, M.mem length ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) params length H ∧ M.mem label T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes query label params ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) query value K₀ := by
  have paramsX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) params length X :=
    data.rowSyntax.paramsHull.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull.2.1
  have labelT : M.mem label T₀ :=
    (skolem.labels label).mpr ⟨formulaCode, data.rowSyntax.formulaMem, inputIndex,
      data.rowSyntax.inputMem, data.rowSyntax.inputCode⟩
  have paramsS : M.mem params S :=
    (skolem.params params).mpr ⟨length, data.rowSyntax.lengthMem, paramsX⟩
  have queryD : M.mem query D₀ :=
    (skolem.domain query).mpr ⟨label, labelT, params, paramsS, data.rowSyntax.queryCode⟩
  obtain ⟨graphValue, graphValueMem, graphRow⟩ := skolem.graph.2.2 query queryD
  rcases skolem.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) data.rowSyntax.inputCode data.rowSyntax.queryCode graphRow with
      graphWitness | ⟨noWitness, _⟩
  · have graphValueEq : graphValue = value :=
      data.unique graphValue graphValueMem graphWitness
    exact ⟨length, params, label, query, data.rowSyntax.lengthMem, data.rowSyntax.paramsHull,
      data.rowSyntax.labelMem, data.rowSyntax.queryCode,
      graphValueEq ▸ graphRow⟩
  · exact (noWitness ⟨value, data.valueMem, data.witness⟩).elim

/-- 从实际唯一 Σ₁ 见证生产 `index` 的原图行。 -/
theoremₛ js_collapsing_actual_index_row_l
    {ω X T K Γ H c defaultPoint C S T₀ D₀ K₀
      formulaCode inputIndex length params label query index : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X defaultPoint C S T₀ D₀ K₀)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (data : Js_collapsing_unique_sigma1_row_data_d V ω c X defaultPoint C S T₀ D₀ K₀ H
      formulaCode inputIndex length params label query index) :
    ∃ length params label query, M.mem length ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) params length H ∧ M.mem label T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes query label params ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) query index K₀ := by
  exact js_collapsing_original_graph_row_of_unique_witness_l V skolem hull data

/-- 从实际唯一 Σ₁ 见证生产 `selector` 的原图行。 -/
theoremₛ js_collapsing_actual_selector_row_l
    {ω X T K Γ H c defaultPoint C S T₀ D₀ K₀
      formulaCode inputIndex length params label query selector : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X defaultPoint C S T₀ D₀ K₀)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (data : Js_collapsing_unique_sigma1_row_data_d V ω c X defaultPoint C S T₀ D₀ K₀ H
      formulaCode inputIndex length params label query selector) :
    ∃ length params label query, M.mem length ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) params length H ∧ M.mem label T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes query label params ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) query selector K₀ := by
  exact js_collapsing_original_graph_row_of_unique_witness_l V skolem hull data

/-- 两个实际参数行生产后，逐字消费原壳驻留与同一档案边接口。 -/
theoremₛ js_collapsing_indexed_archive_edge_of_unique_sigma1_l
    {ω X T K Γ H c R defaultPoint C S T₀ D₀ K₀
      Q B F j selector domain range index archive
      indexFormula indexInput indexLength indexParams indexLabel indexQuery
      selectorFormula selectorInput selectorLength selectorParams selectorLabel selectorQuery : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X defaultPoint C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ pair value, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pair value K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pair value K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H) (sameHull : H = Q)
    (indexData : Js_collapsing_unique_sigma1_row_data_d V ω c X defaultPoint C S T₀ D₀ K₀ H
      indexFormula indexInput indexLength indexParams indexLabel indexQuery index)
    (selectorData : Js_collapsing_unique_sigma1_row_data_d V ω c X defaultPoint C S T₀ D₀ K₀ H
      selectorFormula selectorInput selectorLength selectorParams selectorLabel selectorQuery selector)
    (selectorFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) selector domain range)
    (archiveX : M.mem archive X) (selected : Rd_entry_d index archive selector)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ source target, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) target source j ↔ Rd_entry_d source target F) :
    ∃ archiveB, M.mem archive Q ∧ M.mem archiveB B ∧
      Rd_entry_d archiveB archive j := by
  have selectorRow :=
    js_collapsing_actual_selector_row_l V skolem hull selectorData
  have indexRow :=
    js_collapsing_actual_index_row_l V skolem hull indexData
  exact js_collapsing_indexed_archive_edge_of_row_residency_l V hω trX model skolem
    labels rows hull sameHull selectorRow indexRow selectorFn archiveX selected collapse reverse

/-- 实际消费唯一 Σ₁ 行生产出的档案边，并继续原有的禁限临界点前向输运。 -/
theoremₛ js_collapsing_indexed_archive_unique_sigma1_forbidden_critical_forward_l
    {ω X T K Γ H c R defaultPoint C S T₀ D₀ K₀ e Q B R' F j
      selector domain range index archive τ constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet stackHeight
      indexFormula indexInput indexLength indexParams indexLabel indexQuery
      selectorFormula selectorInput selectorLength selectorParams selectorLabel selectorQuery : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X) (trB : M.TransitiveSet B)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X defaultPoint C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ pair value, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pair value K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pair value K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H) (sameHull : H = Q)
    (indexData : Js_collapsing_unique_sigma1_row_data_d V ω c X defaultPoint C S T₀ D₀ K₀ H
      indexFormula indexInput indexLength indexParams indexLabel indexQuery index)
    (selectorData : Js_collapsing_unique_sigma1_row_data_d V ω c X defaultPoint C S T₀ D₀ K₀ H
      selectorFormula selectorInput selectorLength selectorParams selectorLabel selectorQuery selector)
    (selectorFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) selector domain range)
    (archiveX : M.mem archive X) (selected : Rd_entry_d index archive selector)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ source target, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) target source j ↔ Rd_entry_d source target F)
    (rowBelow : ∀ row, M.mem row archive → Je_seq_index_below_d row stackHeight)
    (recover : ∀ position, M.mem position stackHeight → ∃ code carrier height passive top,
      M.mem code candidateSet ∧ Rd_quad_d code carrier height passive top ∧ M.mem position height ∧
      ∀ rowIndex criticalPoint extender row, Rd_triple_d row rowIndex criticalPoint extender →
        (rowIndex = position ∨ M.mem rowIndex position) →
        (M.mem row archive ↔ M.mem row passive))
    (activeRows : ∀ {code carrier height passive top}, M.mem code candidateSet →
      Rd_quad_d code carrier height passive top → ∀ row rowIndex criticalPoint extender,
        M.mem row passive → Rd_triple_d row rowIndex criticalPoint extender →
        ∃ stage, Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω constructionLength treeOrder
          modelTable mapTable moveTable ownerTable rowTable stage rowIndex row criticalPoint extender)
    (forbidden : ∀ {stage rowIndex row criticalPoint extender},
      Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω constructionLength treeOrder
        modelTable mapTable moveTable ownerTable rowTable stage rowIndex row criticalPoint extender →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ criticalPoint) :
    ∃ archiveB criticalB, M.mem archive Q ∧ M.mem archiveB B ∧
      Rd_entry_d archiveB archive j ∧
      (∀ point, M.mem point criticalB ↔ Js_stack_archive_critical_point_d archiveB point) ∧
      ∀ sourcePoint targetPoint, Rd_entry_d sourcePoint targetPoint j → M.mem sourcePoint criticalB →
        Js_stack_archive_critical_point_d archive targetPoint ∧
        ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ targetPoint := by
  obtain_dep ⟨archiveB, archiveQ, archiveBB, archiveEdge⟩ :=
    js_collapsing_indexed_archive_edge_of_unique_sigma1_l V hω trX model skolem labels rows
      hull sameHull indexData selectorData selectorFn archiveX selected collapse reverse
  obtain_dep ⟨criticalB, criticalRead⟩ := js_stack_archive_critical_set_exists_l (ZFC.models_zf_l V) archiveB
  refine ⟨archiveB, criticalB, archiveQ, archiveBB, archiveEdge, criticalRead, ?_⟩
  intro sourcePoint targetPoint criticalEdge criticalMember
  exact js_collapsing_forbidden_critical_forward_l V hω trB trX target model map
    archiveEdge criticalEdge ((criticalRead sourcePoint).mp criticalMember)
    rowBelow recover activeRows forbidden

end IndexedSkolemRow

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
