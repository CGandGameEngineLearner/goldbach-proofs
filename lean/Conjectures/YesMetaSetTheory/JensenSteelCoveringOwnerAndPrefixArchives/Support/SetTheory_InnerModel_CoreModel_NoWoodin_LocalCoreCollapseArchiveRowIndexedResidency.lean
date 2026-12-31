import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseArchiveParameter


/-! # 原图有限行参数驱动的档案驻留

本稿把 `js_collapsing_indexed_archive_edge_of_hull_l` 所需的两个直接隶属前提
换成可检查的原 Skolem 图行证书：行标签已在原标签集中，有限参数列已映入同一
原壳。原壳闭包随即给出选择图和索引的隶属，再逐字调用前轮的档案边定理。

这里不构造实际选择图或索引的 Skolem 项。没有具体行证书时，只能得到本文的
闭包结论，不能从函数性、图行唯一性或档案边 alone 推出这两个隶属。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal Stacking

universe u
variable {M : Structure.{u}}

section RowResidency

variable (V : M.Models ZFC)

/-- 原 Skolem 图的一行若使用已在原壳中的有限参数，其值也属于该原壳。 -/
theoremₛ js_collapsing_original_graph_row_mem_l
    {ω X T K Γ H T₀ K₀ x : M.Domain}
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a y K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a y K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (row : ∃ n s t q, M.mem n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n H ∧ M.mem t T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes q t s ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q x K₀) :
    M.mem x H := by
  obtain ⟨n, s, t, q, hn, hs, ht, hq, hx⟩ := row
  exact hull.2.2.1 x ⟨n, s, t, q, hn, hs, labels t ht, hq, rows q x hx⟩

/-- 两张原图各自的原壳有限行证书给出选择图与档案索引的原壳驻留。 -/
theoremₛ js_collapsing_indexed_archive_row_residency_l
    {ω X T K Γ H T₀ K₀ selector index : M.Domain}
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a y K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a y K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (selectorRow : ∃ n s t q, M.mem n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n H ∧ M.mem t T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes q t s ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q selector K₀)
    (indexRow : ∃ n s t q, M.mem n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n H ∧ M.mem t T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes q t s ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q index K₀) :
    M.mem selector H ∧ M.mem index H := by
  exact ⟨js_collapsing_original_graph_row_mem_l V labels rows hull selectorRow,
    js_collapsing_original_graph_row_mem_l V labels rows hull indexRow⟩

/-- 用原图有限行证书替换前轮接口的两个直接隶属前提，档案本身保持不变。 -/
theoremₛ js_collapsing_indexed_archive_edge_of_row_residency_l
    {ω X T K Γ H c R p C S T₀ D₀ K₀
      Q B F j selector domain range index archive : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H) (sameHull : H = Q)
    (selectorRow : ∃ n s t q, M.mem n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n H ∧ M.mem t T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes q t s ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q selector K₀)
    (indexRow : ∃ n s t q, M.mem n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n H ∧ M.mem t T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes q t s ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q index K₀)
    (selectorFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) selector domain range)
    (archiveX : M.mem archive X) (selected : Rd_entry_d index archive selector)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) :
    ∃ archiveB, M.mem archive Q ∧ M.mem archiveB B ∧
      Rd_entry_d archiveB archive j := by
  obtain ⟨selectorH, indexH⟩ :=
    js_collapsing_indexed_archive_row_residency_l V labels rows hull selectorRow indexRow
  exact js_collapsing_indexed_archive_edge_of_hull_l V hω trX model skolem labels rows
    hull sameHull selectorH indexH selectorFn archiveX selected collapse reverse

/-- 有限行证书版本的禁限临界点前向输运；实际消费上面的档案边接口。 -/
theoremₛ js_collapsing_indexed_archive_row_forbidden_critical_forward_l
    {ω X T K Γ H c R p C S T₀ D₀ K₀ e Q B R' F j
      selector domain range index archive τ constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet stackHeight : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X) (trB : M.TransitiveSet B)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H) (sameHull : H = Q)
    (selectorRow : ∃ n s t q, M.mem n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n H ∧ M.mem t T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes q t s ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q selector K₀)
    (indexRow : ∃ n s t q, M.mem n ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n H ∧ M.mem t T₀ ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes q t s ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q index K₀)
    (selectorFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) selector domain range)
    (archiveX : M.mem archive X) (selected : Rd_entry_d index archive selector)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F)
    (rowBelow : ∀ row, M.mem row archive → Je_seq_index_below_d row stackHeight)
    (recover : ∀ i, M.mem i stackHeight → ∃ code carrier height passive top,
      M.mem code candidateSet ∧ Rd_quad_d code carrier height passive top ∧ M.mem i height ∧
      ∀ α κ E row, Rd_triple_d row α κ E → (α = i ∨ M.mem α i) →
        (M.mem row archive ↔ M.mem row passive))
    (activeRows : ∀ {code carrier height passive top}, M.mem code candidateSet →
      Rd_quad_d code carrier height passive top → ∀ row α κ E, M.mem row passive →
      Rd_triple_d row α κ E → ∃ stage, Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω constructionLength
        treeOrder modelTable mapTable moveTable ownerTable rowTable stage α row κ E)
    (forbidden : ∀ {stage α row κ E}, Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable stage α row κ E →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ κ) :
    ∃ archiveB criticalB, M.mem archive Q ∧ M.mem archiveB B ∧
      Rd_entry_d archiveB archive j ∧
      (∀ ν, M.mem ν criticalB ↔ Js_stack_archive_critical_point_d archiveB ν) ∧
      ∀ ν μ, Rd_entry_d ν μ j → M.mem ν criticalB →
        Js_stack_archive_critical_point_d archive μ ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ := by
  obtain_dep ⟨archiveB, archiveQ, archiveBB, archiveEdge⟩ :=
    js_collapsing_indexed_archive_edge_of_row_residency_l V hω trX model skolem
      labels rows hull sameHull selectorRow indexRow selectorFn archiveX selected collapse reverse
  obtain_dep ⟨criticalB, criticalRead⟩ := js_stack_archive_critical_set_exists_l (ZFC.models_zf_l V) archiveB
  refine ⟨archiveB, criticalB, archiveQ, archiveBB, archiveEdge, criticalRead, ?_⟩
  intro ν μ criticalEdge criticalMember
  exact js_collapsing_forbidden_critical_forward_l V hω trB trX target model map
    archiveEdge criticalEdge ((criticalRead ν).mp criticalMember)
    rowBelow recover activeRows forbidden

end RowResidency

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
