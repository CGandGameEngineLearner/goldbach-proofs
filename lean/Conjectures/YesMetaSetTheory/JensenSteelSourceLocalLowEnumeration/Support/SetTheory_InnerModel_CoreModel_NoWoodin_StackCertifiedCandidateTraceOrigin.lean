import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateArchiveCoverage

/-! # Original construction origin of a certified candidate archive trace

The recorded candidate ancestry determines the original construction stage, the
selected row, and the application index of a strictly passive row.  This module
first proves that origin statement without any family-wide trace assumption.
It then packages the Round 85 local archive trace when the archived-initialSegment
provenance is supplied, separates the exact candidate/stage incidence, and
passes the resulting trace to the existing actual-row avoidance consumer.

The final theorem also has a variant starting from the existing certified
cutpoint readback.  Neither variant assumes `familyTrace`.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- Recorded ancestry recovers the original stage and the exact row tuple for a
selected candidate's strictly passive row.  The application index is identified
by triple uniqueness, and the same step supplies the move and payload needed by
the Round 85 archive trace. -/
theoremₛ js_stack_selected_candidate_recorded_origin_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet selected candidateCode carrier height passive top rowCode
      rowIndex criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedSubset : M.MemberSubset selected candidateSet)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ∃ stage p κ L F,
      M.mem stage constructionLength ∧
      Rd_entry_d stage rowCode rowTable ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage rowIndex ∧
      Rd_entry_d stage p moveTable ∧
      It_payload_d p κ L F ∧
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable mapTable
        moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint extenderCode := by
  have candidateSetMember : M.mem candidateCode candidateSet :=
    selectedSubset candidateCode candidateMember
  obtain_dep ⟨stage, index, stageMember, rowEntry, application⟩ :=
    ancestry.2 candidateSetMember candidateData rowMember
  obtain_dep ⟨_successor, _predecessor, _sourceCode, _targetCode, _carrierCode, _mapCode,
    payloadCode, payloadCritical, payloadLength, payloadExtender, _ownerSet, selectedRow,
    _selectedExtender, _successorMember, _successorStage, _predecessorEdge, _sourceEntry,
    _targetEntry, _carrierEntry, _arrow, payloadEntry, payload, _active, _ownerEntry,
    selectedEntry, _selectedOwner, selectedTag, _restriction⟩ :=
    application.original_step_l Z tree
  have sameRow : selectedRow = rowCode :=
    moves.row_function.2 stage selectedRow rowCode selectedEntry rowEntry
  subst selectedRow
  have sameIndex : index = rowIndex := (selectedTag.unique_l rowTag).1
  subst index
  exact ⟨stage, payloadCode, payloadCritical, payloadLength, payloadExtender,
    stageMember, rowEntry, application, payloadEntry, payload,
    js_stack_active_critical_row_of_application_l Z tree moves application rowEntry rowTag⟩

include Z in
/-- An actual application at the recorded stage supplies the move and payload
fields of the Round 85 local archive trace.  The archive fields are explicit
inputs; this theorem does not invent them from active-row ancestry. -/
theoremₛ js_stack_candidate_archive_trace_of_application_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable E archiveFn β N stage rowCode rowIndex passive : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (stageMember : M.mem stage constructionLength)
    (rowEntry : Rd_entry_d stage rowCode rowTable)
    (application : Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable
      stage rowIndex)
    (archive : Ra_archive_prefix_d archiveFn stage β N passive)
    (archiveMember : M.mem archiveFn N)
    (archiveTable : archiveFn = rowTable)
    (indexedE : Je_seq_indexed_d E)
    (nativeE : Ra_cut_d E N passive) :
    Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage := by
  obtain_dep ⟨_successor, _predecessor, _sourceCode, _targetCode, _carrierCode, _mapCode,
    payloadCode, payloadCritical, payloadLength, payloadExtender, _ownerSet, _selectedRow,
    _selectedExtender, _successorMember, _successorStage, _predecessorEdge, _sourceEntry,
    _targetEntry, _carrierEntry, _arrow, payloadEntry, payload, _active, _ownerEntry,
    _selectedEntry, _selectedOwner, _selectedTag, _restriction⟩ :=
    application.original_step_l Z tree
  unfold Js_stack_candidate_archive_trace_at_d
  exact ⟨payloadCode, payloadCritical, payloadLength, payloadExtender, E, archiveFn, β, N,
    rowEntry, payloadEntry, payload, archive, archiveMember, archiveTable, indexedE, nativeE⟩

include Z in
/-- Produce the Round 85 local trace for a selected candidate/passive row from
recorded ancestry and the exact local archive provenance.  The separated set
records precisely the stages having this candidate, row tag, and local trace. -/
theoremₛ js_stack_selected_candidate_archive_trace_origin_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet selected candidateCode carrier height passive top rowCode
      rowIndex criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedSubset : M.MemberSubset selected candidateSet)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (archiveReadback : ∃ E archiveFn β N,
      M.mem archiveFn N ∧
      archiveFn = rowTable ∧
      Je_seq_indexed_d E ∧
      Ra_cut_d E N passive ∧
      ∀ stage, M.mem stage constructionLength →
        Rd_entry_d stage rowCode rowTable →
        Ra_archive_prefix_d archiveFn stage β N passive)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ∃ Trace,
      (∀ stage, M.mem stage Trace ↔ M.mem stage constructionLength ∧
        M.mem candidateCode selected ∧
        Rd_quad_d candidateCode carrier height passive top ∧
        M.mem rowCode passive ∧
        Rd_triple_d rowCode rowIndex criticalPoint extenderCode ∧
        Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage) ∧
      (∃ stage, M.mem stage Trace) ∧
      ∃ stage, M.mem stage constructionLength ∧
        Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage := by
  obtain_dep ⟨stage, _p, _κ, _L, _F, stageMember, rowEntry, application, _move,
    _payload, _active⟩ :=
    js_stack_selected_candidate_recorded_origin_l Z tree moves selectedSubset ancestry
      candidateMember candidateData rowMember rowTag
  obtain_dep ⟨E, archiveFn, β, N, archiveMember, archiveTable, indexedE, nativeE,
    readArchive⟩ := archiveReadback
  have archive := readArchive stage stageMember rowEntry
  have localTrace := js_stack_candidate_archive_trace_of_application_l Z tree moves
    stageMember rowEntry application archive archiveMember archiveTable indexedE nativeE
  have localTraceExists : ∃ stage, M.mem stage constructionLength ∧
      Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage :=
    ⟨stage, stageMember, localTrace⟩
  obtain_dep ⟨Trace, readTrace, tracedStage, tracedMember⟩ :=
    js_stack_certified_candidate_archive_trace_separation_l Z candidateMember
      candidateData rowMember rowTag localTraceExists
  exact ⟨Trace, readTrace, ⟨tracedStage, tracedMember⟩, localTraceExists⟩

include Z in
/-- Consume the locally produced Round 85 trace with the existing actual-row
avoidance theorem.  No assumption quantified over the candidate family is used. -/
theoremₛ js_stack_selected_candidate_trace_avoids_cofinality_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet selected candidateCode carrier height passive top rowCode
      rowIndex criticalPoint extenderCode τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedSubset : M.MemberSubset selected candidateSet)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (archiveReadback : ∃ E archiveFn β N,
      M.mem archiveFn N ∧
      archiveFn = rowTable ∧
      Je_seq_indexed_d E ∧
      Ra_cut_d E N passive ∧
      ∀ stage, M.mem stage constructionLength →
        Rd_entry_d stage rowCode rowTable →
        Ra_archive_prefix_d archiveFn stage β N passive)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨_Trace, _readTrace, _traceNonempty, localTrace⟩ :=
    js_stack_selected_candidate_archive_trace_origin_l Z tree moves selectedSubset
      ancestry archiveReadback candidateMember candidateData rowMember rowTag
  obtain_dep ⟨originStage, originStageMember, trace⟩ := localTrace
  obtain_dep ⟨stage, p, κ, L, F, E, archiveFn, β, N, stageMember, _application,
    _rowEntry, move, payload, archive, archiveMember, archiveTable, archiveEntry,
    indexedE, nativeE⟩ :=
    js_stack_certified_candidate_archive_premises_l Z tree moves candidateMember
      candidateData rowMember rowTag ⟨originStage, originStageMember, trace⟩
  exact js_stack_candidate_certified_cutpoint_actual_row_avoids_cofinality_l Z tree moves
    stageMember archive archiveMember archiveEntry archiveTable indexedE nativeE
    rowMember rowTag move payload forbidden

include Z in
/-- The existing certified-cutpoint readback is already sufficient to produce
the Round 85 local trace.  This variant is useful when that readback has been
established independently of the recorded-ancestry route above. -/
theoremₛ js_stack_certified_candidate_archive_trace_of_readback_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet candidateCode carrier height passive top rowCode rowIndex
      criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (readback : Js_stack_candidate_certified_cutpoint_readback_d Z ω root constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ∃ stage, M.mem stage constructionLength ∧
      Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage := by
  obtain_dep ⟨E, archiveFn, β, N, archiveMember, archiveTable, indexedE, nativeE,
    readArchive, readApplication⟩ := readback candidateMember candidateData
  obtain_dep ⟨stage, stageMember, archive, archiveEntry⟩ :=
    readArchive rowCode rowMember
  have rowEntry : Rd_entry_d stage rowCode rowTable := by
    simpa [archiveTable] using archiveEntry
  have application := readApplication stage rowCode rowIndex criticalPoint extenderCode
    rowEntry rowTag
  have localTrace := js_stack_candidate_archive_trace_of_application_l Z tree moves
    stageMember rowEntry application archive archiveMember archiveTable indexedE nativeE
  exact ⟨stage, stageMember, localTrace⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
