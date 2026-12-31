import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedOriginalOperationStageUniqueness


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- Recover the formation certificate from the native candidate cut of an
original active step. The original application and the construction rule on
critical points then give the cofinality guard for that formed entry. -/
theoremₛ js_stack_original_operation_candidate_stage_input_l
    {ω root θ T Q G E Owner rows rawCandidates formedCandidates candidateSet constructionPredicate
      robust stages rowBound indexBound pointBound extenderBound τ
      stage row index point extender candidateCode carrier height passive top : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet rows)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows candidateSet)
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowPassive : M.mem row passive)
    (native : ∀ {c X η P A : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d η X ∧
        Ra_cut_d constructionPredicate X P)
    (stageMem : M.mem stage stages)
    (rowBoundMem : M.mem row rowBound)
    (robustMem : M.mem row robust)
    (indexBoundMem : M.mem index indexBound)
    (pointBoundMem : M.mem point pointBound)
    (extenderBoundMem : M.mem extender extenderBound)
    (rowTag : Rd_triple_d row index point extender)
    (rowEntry : Rd_entry_d stage row rows)
    (application : Steel_indexed_application_d ω Q E Owner rows stage index)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω θ T Q G E Owner rows stage rowIndex rowCode
        criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    Js_stack_tau_restricted_active_admissible_d Z
      ω Q E Owner rows formedCandidates robust stages
      rowBound indexBound pointBound extenderBound τ stage row index point extender := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, certificate⟩ :=
    js_stack_candidate_archive_witness_at_stage_l Z
      (fun {stage row row'} entry entry' => moves.row_function.2 stage row row' entry entry')
      origin candidateMember candidateData rowPassive rowTag native rowEntry
  have activeRow : Js_stack_active_critical_row_d Z ω θ T Q G E Owner rows stage index row
      point extender :=
    js_stack_active_critical_row_of_application_l Z tree moves application rowEntry rowTag
  have allowed : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := forbidden activeRow
  exact js_stack_original_operation_stage_active_admissible_l Z
    formed rawEntry certificate stageMem rowBoundMem robustMem indexBoundMem
    pointBoundMem extenderBoundMem rowTag rowEntry application allowed

include Z in
/-- The original-to-candidate direction of completeness at one actual active
step.  This is the pointwise `candidateComplete` witness used by original-row
registration, with the formation certificate recovered from a native
cut of the original archive at this stage. -/
theoremₛ js_stack_original_operation_candidate_stage_complete_l
    {ω root θ T Q G E Owner rows rawCandidates formedCandidates candidateSet constructionPredicate
      robust stages rowBound indexBound pointBound extenderBound τ
      stage row index point extender candidateCode carrier height passive top : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet rows)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows candidateSet)
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowPassive : M.mem row passive)
    (native : ∀ {c X η P A : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d η X ∧
        Ra_cut_d constructionPredicate X P)
    (stageMem : M.mem stage stages)
    (rowBoundMem : M.mem row rowBound)
    (robustMem : M.mem row robust)
    (indexBoundMem : M.mem index indexBound)
    (pointBoundMem : M.mem point pointBound)
    (extenderBoundMem : M.mem extender extenderBound)
    (rowTag : Rd_triple_d row index point extender)
    (rowEntry : Rd_entry_d stage row rows)
    (application : Steel_indexed_application_d ω Q E Owner rows stage index)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω θ T Q G E Owner rows stage rowIndex rowCode
        criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    ∃ candidateRow,
      Rd_entry_d stage candidateRow formedCandidates ∧
      Rd_triple_d candidateRow index point extender ∧
      M.mem candidateRow rowBound ∧ M.mem candidateRow robust ∧
      M.mem index indexBound ∧ M.mem point pointBound ∧
      M.mem extender extenderBound ∧
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := by
  have actual := js_stack_original_operation_candidate_stage_input_l Z
    tree moves formed rawEntry origin candidateMember candidateData rowPassive native
    stageMem rowBoundMem robustMem indexBoundMem pointBoundMem extenderBoundMem rowTag rowEntry application forbidden
  exact ⟨row, actual.candidate.entry, actual.candidate.tag,
    actual.candidate.row_bound, actual.candidate.robust,
    actual.candidate.index_bound, actual.candidate.point_bound,
    actual.candidate.extender_bound, actual.candidate.allowed⟩

include Z in
/-- At a genuinely maximal original active step, the stage-choice table selects
the original row.  Triple uniqueness identifies its critical point, so the
selected original row passes the same cofinality filter.  Maximality is used
only through the pointwise no-earlier-candidate rule. -/
theoremₛ js_stack_original_operation_selected_row_passes_filter_l
    {ω root θ T Q G E Owner rows rawCandidates formedCandidates candidateSet constructionPredicate
      robust stages rowBound indexBound pointBound extenderBound τ
      stage row index point extender candidateCode carrier height passive top : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet rows)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows candidateSet)
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowPassive : M.mem row passive)
    (native : ∀ {c X η P A : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d η X ∧
        Ra_cut_d constructionPredicate X P)
    (stageMem : M.mem stage stages)
    (rowBoundMem : M.mem row rowBound)
    (robustMem : M.mem row robust)
    (indexBoundMem : M.mem index indexBound)
    (pointBoundMem : M.mem point pointBound)
    (extenderBoundMem : M.mem extender extenderBound)
    (rowTag : Rd_triple_d row index point extender)
    (rowEntry : Rd_entry_d stage row rows)
    (application : Steel_indexed_application_d ω Q E Owner rows stage index)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω θ T Q G E Owner rows stage rowIndex rowCode
        criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    (ordinalIndices : ∀ i, M.mem i indexBound → M.IsOrdinal i)
    (uniqueIndex : ∀ {stage row row' i point point' ext ext' : M.Domain},
      Rd_entry_d stage row formedCandidates → Rd_entry_d stage row' formedCandidates →
      Rd_triple_d row i point ext → Rd_triple_d row' i point' ext' → row = row')
    (originalNoEarlier : ∀ {candidateRow candidateIndex candidatePoint
        candidateExtender : M.Domain},
      Js_stack_tau_restricted_allowed_candidate_d Z formedCandidates robust stages
        rowBound indexBound pointBound extenderBound τ stage candidateRow candidateIndex
        candidatePoint candidateExtender →
      ¬ M.mem candidateIndex index) :
    ∃ selected selectedRow selectedIndex selectedPoint selectedExtender,
      Rd_entry_d stage selectedRow selected ∧
      Js_stack_tau_restricted_first_adoption_d Z formedCandidates robust stages
        rowBound indexBound pointBound extenderBound τ stage selectedRow selectedIndex
        selectedPoint selectedExtender ∧
      selectedIndex = index ∧ selectedRow = row ∧ selectedPoint = point ∧
      Rd_entry_d stage selectedRow rows ∧
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := by
  have original := js_stack_original_operation_candidate_stage_input_l Z
    tree moves formed rawEntry origin candidateMember candidateData rowPassive native
    stageMem rowBoundMem robustMem indexBoundMem pointBoundMem extenderBoundMem rowTag rowEntry application forbidden
  obtain_dep ⟨selected, selectedRow, selectedIndex, selectedPoint, selectedExtender,
    selectedEntry, selectedFirst, indexEq, rowEq, selectedRowEntry⟩ :=
    js_stack_stage_tau_first_adoption_index_eq_original_l Z
      ordinalIndices uniqueIndex original originalNoEarlier
  have selectedTag : Rd_triple_d selectedRow index point extender := rowEq.symm ▸ rowTag
  have pointEq : selectedPoint = point :=
    (selectedFirst.candidate.tag.unique_l selectedTag).2.1
  have allowed : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := by
    rw [← pointEq]
    exact selectedFirst.candidate.allowed
  exact ⟨selected, selectedRow, selectedIndex, selectedPoint, selectedExtender,
    selectedEntry, selectedFirst, indexEq, rowEq, pointEq, selectedRowEntry, allowed⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
