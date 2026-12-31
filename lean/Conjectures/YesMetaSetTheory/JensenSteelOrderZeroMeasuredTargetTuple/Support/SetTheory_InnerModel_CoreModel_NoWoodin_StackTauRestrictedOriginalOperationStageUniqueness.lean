import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedSelectedOperationCandidateOrigin


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_stack_original_operation_tuple3_triple_l
    {v : Fin 3 → M.Domain} {p : M.Domain}
    (tuple : Rt_tuple_d (n := 2) v p) :
    Rd_triple_d p (v 0) (v 1) (v 2) := by
  obtain_dep ⟨q, head, tail⟩ := tuple
  obtain_dep ⟨r, mid, last⟩ := tail
  have tailPair : KPair_d M q (v 1) (v 2) := by
    have hr : r = v 2 := by
      change r = v 2 at last
      exact last
    rw [hr] at mid
    exact mid
  exact ⟨q, tailPair, head⟩

include Z in
/-- Move a recovered archive witness to any prescribed active stage carrying the
same row code.  The archive initialSegment stores the row triple and native cut, not a
global injectivity property of the operation table. -/
theoremₛ js_stack_candidate_archive_witness_at_stage_l
    {rowTable constructionLength candidateSet constructionPredicate candidateCode carrier
      height passive top row index point extender stage : M.Domain}
    (rowUnique : ∀ {stage row row' : M.Domain},
      Rd_entry_d stage row rowTable → Rd_entry_d stage row' rowTable → row = row')
    (origin : Js_stack_candidate_bounded_native_origin_d constructionLength rowTable candidateSet)
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem row passive)
    (rowTag : Rd_triple_d row index point extender)
    (native : ∀ {c X η P A : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d η X ∧
        Ra_cut_d constructionPredicate X P)
    (rowEntry : Rd_entry_d stage row rowTable) :
    ∃ β N predicateCode,
      Ra_archive_prefix_d rowTable stage β N passive ∧
      M.mem rowTable N ∧
      M.IsOrdinal β ∧ M.IsOrdinal index ∧ M.mem β index ∧
      Ja_value_d predicateCode β N ∧ Ja_value_d predicateCode index point ∧
      Ra_cut_d predicateCode N passive ∧
      M.mem index height ∧
      Js_stack_tau_restricted_formation_certificate_d candidateSet rowTable stage row index := by
  obtain_dep ⟨recoveredStage, β, N, _predicateCode, _recoveredStageMem, recoveredRowEntry,
    archive, archiveMember, ordinalβ, ordinalIndex, βBelow, _layerβ, _layerIndex,
    _nativePredicate, indexBelowHeight, _certificate⟩ :=
    js_stack_candidate_archive_witness_recovery_l Z rowUnique origin
      candidateMember candidateData rowMember rowTag native
  obtain_dep ⟨archivedRow, coordinates, tracedEntry, tuple, ordinalOriginal, below,
    level, lower, nativeF⟩ := archive
  have tracedRowEntry : Rd_entry_d recoveredStage archivedRow rowTable := tracedEntry
  have sameRow : archivedRow = row := rowUnique tracedRowEntry recoveredRowEntry
  subst archivedRow
  have triple : Rd_triple_d row (coordinates 0) (coordinates 1) (coordinates 2) :=
    js_stack_original_operation_tuple3_triple_l tuple
  obtain_dep ⟨sameIndex, samePoint, sameExtender⟩ := triple.unique_l rowTag
  subst index
  subst point
  subst extender
  have stageArchive : Ra_archive_prefix_d rowTable stage β N passive :=
    ⟨row, coordinates, rowEntry, tuple, ordinalOriginal, below, level, lower, nativeF⟩
  have stageCertificate : Js_stack_tau_restricted_formation_certificate_d
      candidateSet rowTable stage row (coordinates 0) :=
    ⟨candidateCode, carrier, height, passive, top, β, N,
      candidateMember, candidateData, rowMember, indexBelowHeight, archiveMember, stageArchive⟩
  exact ⟨β, N, coordinates 2, stageArchive, archiveMember, ordinalβ, ordinalIndex,
    βBelow, lower, level, nativeF, indexBelowHeight, stageCertificate⟩

include Z in
/-- Exact-stage selected-operation origin without a global stage-uniqueness
assumption.  Repeated occurrences of the same extender at later stages are
irrelevant: the recovered native archive is rebuilt at the prescribed stage. -/
theoremₛ js_stack_selected_operation_candidate_origin_at_prescribed_stage_l
    {ω root θ T Q G E Owner rows Seq Cfamily stackHeight constructionPredicate
      stage row index point extender : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows Cfamily)
    (activePayload : ∀ stage row, Rd_entry_d stage row rows →
      ∃ p κ L F, Rd_entry_d stage p E ∧ It_payload_d p κ L F)
    (indexed : Je_seq_indexed_d Seq)
    (rowBelow : ∀ row, M.mem row Seq → Je_seq_index_below_d row stackHeight)
    (unionRead : ∀ p, M.mem p Seq ↔ ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem p passive)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (native : ∀ {c X height passive top}, M.mem c Cfamily →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (activeComponents : ∀ {stage row index point extender}, M.mem stage θ →
      Rd_entry_d stage row rows → Steel_indexed_application_d ω Q E Owner rows stage index →
      Rd_triple_d row index point extender →
      M.mem point index ∧ M.mem row constructionPredicate)
    (payloadInPrefix : ∀ {c X height passive top stage row index point extender},
      M.mem c Cfamily → Rd_quad_d c X height passive top →
      M.mem stage θ → Rd_entry_d stage row rows →
      Steel_indexed_application_d ω Q E Owner rows stage index →
      Rd_triple_d row index point extender → M.mem index height → M.mem extender X)
    (stageMem : M.mem stage θ)
    (rowEntry : Rd_entry_d stage row rows)
    (application : Steel_indexed_application_d ω Q E Owner rows stage index)
    (rowTag : Rd_triple_d row index point extender)
    (indexBelow : M.mem index stackHeight) :
    ∃ modelCode recoveredModelCode moveCode recoveredMoveCode
      candidateCode carrier height passive top β N predicateCode,
      Rd_entry_d stage modelCode Q ∧
      Rd_entry_d stage recoveredModelCode Q ∧
      recoveredModelCode = modelCode ∧
      Rd_entry_d stage moveCode E ∧
      Rd_entry_d stage recoveredMoveCode E ∧
      recoveredMoveCode = moveCode ∧
      M.mem candidateCode Cfamily ∧
      Rd_quad_d candidateCode carrier height passive top ∧
      M.mem row passive ∧
      M.mem stage θ ∧
      Rd_entry_d stage row rows ∧
      Ra_archive_prefix_d rows stage β N passive ∧
      M.mem rows N ∧
      M.IsOrdinal β ∧ M.IsOrdinal index ∧ M.mem β index ∧
      Ja_value_d predicateCode β N ∧ Ja_value_d predicateCode index point ∧
      Ra_cut_d predicateCode N passive ∧
      M.mem index height ∧
      Steel_indexed_application_d ω Q E Owner rows stage index ∧
      Js_stack_tau_restricted_formation_certificate_d Cfamily rows stage row index := by
  obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, rowPassive, _⟩ :=
    js_stack_selected_operation_candidate_union_origin_l Z
      (root := root) (θ := θ) (T := T) (Q := Q) (G := G)
      (E := E) (Owner := Owner) (rows := rows) (Seq := Seq)
      (Cfamily := Cfamily) (stackHeight := stackHeight)
      (constructionPredicate := constructionPredicate)
      moves origin activePayload indexed rowBelow unionRead heights native
      activeComponents payloadInPrefix stageMem rowEntry application rowTag indexBelow
  obtain_dep ⟨β, N, predicateCode, archive, archiveMember, ordinalβ, ordinalIndex,
    βBelow, layerβ, layerIndex, nativePredicate, indexBelowHeight, certificate⟩ :=
    js_stack_candidate_archive_witness_at_stage_l Z
      (fun {stage row row'} entry entry' => moves.row_function.2 stage row row' entry entry')
      origin
      candidateMember candidateData rowPassive rowTag native rowEntry
  obtain_dep ⟨moveCode, payloadCritical, payloadLength, payloadExtender, move,
    payload⟩ := activePayload stage row rowEntry
  have recoveredApplication :=
    js_stack_candidate_application_of_archived_move_l Z moves move payload rowEntry rowTag
  obtain_dep ⟨modelCode, _, _, moveCode, _, _, _, _, modelEntry, _, _, _, _,
    moveEntry, _, _, _⟩ := application
  have recoveredApplicationRead := recoveredApplication
  obtain_dep ⟨recoveredModelCode, _, _, recoveredMoveCode, _, _, _, _,
    recoveredModelEntry, _, _, _, _, recoveredMoveEntry, _, _, _⟩ :=
    recoveredApplicationRead
  have sameModel : recoveredModelCode = modelCode :=
    tree.diagram.model_function.2 stage recoveredModelCode modelCode
      recoveredModelEntry modelEntry
  have sameMove : recoveredMoveCode = moveCode :=
    tree.move_function.2 stage recoveredMoveCode moveCode
      recoveredMoveEntry moveEntry
  exact ⟨modelCode, recoveredModelCode, moveCode, recoveredMoveCode,
    candidateCode, carrier, height, passive, top, β, N, predicateCode,
    modelEntry, recoveredModelEntry, sameModel,
    moveEntry, recoveredMoveEntry, sameMove,
    candidateMember, candidateData, rowPassive, stageMem, rowEntry,
    archive, archiveMember, ordinalβ, ordinalIndex, βBelow,
    layerβ, layerIndex, nativePredicate, indexBelowHeight,
    recoveredApplication, certificate⟩

include Z in
/-- Consume the prescribed-stage archive certificate in the existing active
admissibility recognition interface.  This is the downstream use of the
same-stage origin: the formed candidate entry and the original application are
both read at the prescribed stage. -/
theoremₛ js_stack_original_operation_stage_active_admissible_l
    {ω modelTable moveTable ownerTable rowTable rawCandidates formedCandidates
      candidateSet archiveFn robust stages rowBound indexBound pointBound
      extenderBound τ stage row index point extender : M.Domain}
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet archiveFn)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (certificate : Js_stack_tau_restricted_formation_certificate_d candidateSet archiveFn
      stage row index)
    (stageMem : M.mem stage stages)
    (rowBoundMem : M.mem row rowBound)
    (robustMem : M.mem row robust)
    (indexBoundMem : M.mem index indexBound)
    (pointBoundMem : M.mem point pointBound)
    (extenderBoundMem : M.mem extender extenderBound)
    (rowTag : Rd_triple_d row index point extender)
    (rowEntry : Rd_entry_d stage row rowTable)
    (application : Steel_indexed_application_d ω modelTable moveTable ownerTable
      rowTable stage index)
    (allowed : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point) :
    Js_stack_tau_restricted_active_admissible_d Z
      ω modelTable moveTable ownerTable rowTable formedCandidates robust stages
      rowBound indexBound pointBound extenderBound τ stage row index point extender := by
  have candidateEntry := js_stack_archive_witness_formed_entry_l formed rawEntry rowTag certificate
  exact js_stack_active_admissible_of_application_l Z application
    ⟨stageMem, rowBoundMem, robustMem, candidateEntry, indexBoundMem, pointBoundMem,
      extenderBoundMem, rowTag, allowed⟩
    ⟨row, rowEntry, rowTag⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
