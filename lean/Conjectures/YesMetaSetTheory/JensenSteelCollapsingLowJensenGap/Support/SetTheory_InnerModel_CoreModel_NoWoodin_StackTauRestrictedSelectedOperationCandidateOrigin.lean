import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedArchiveWitnessRecovery


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- Trace a selected original operation into the passive part of a certified
candidate.  The operation is not assumed to occur in the filtered candidate
graph: bounded union coverage puts the same row in the union, and the native
candidate cut puts its index strictly below the candidate height. -/
theoremₛ js_stack_selected_operation_candidate_union_origin_l
    {ω root θ T Q G E Owner rows Seq Cfamily stackHeight constructionPredicate
      stage row index point extender : M.Domain}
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
    ∃ candidateCode carrier height passive top,
      M.mem candidateCode Cfamily ∧
      Rd_quad_d candidateCode carrier height passive top ∧
      M.mem row passive ∧ M.mem index height := by
  have rowInUnion : M.mem row Seq :=
    (js_stack_candidate_bounded_construction_union_iff_l Z
      (root := root) (θ := θ) (T := T) (Q := Q) (G := G)
      (E := E) (Owner := Owner) (rows := rows) (Seq := Seq)
      (Cfamily := Cfamily) (stackHeight := stackHeight)
      (constructionPredicate := constructionPredicate)
      moves origin activePayload indexed rowBelow unionRead heights native
      activeComponents payloadInPrefix row).mpr
        ⟨stage, index, point, extender, stageMem, rowEntry, application, rowTag, indexBelow⟩
  obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, rowPassive⟩ := (unionRead row).mp rowInUnion
  have ordinalIndex : M.IsOrdinal index := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ := application
    exact ordinal
  have indexBelowHeight :=
    js_stack_candidate_passive_row_index_below_height_l Z
      candidateMember candidateData rowPassive rowTag ordinalIndex native
  exact ⟨candidateCode, carrier, height, passive, top,
    candidateMember, candidateData, rowPassive, indexBelowHeight⟩

include Z in
/-- Package the Round 105 archive witness for a candidate origin.  The recovered
stage is deliberately existentially quantified: row uniqueness alone does not
identify two occurrences of one row code at different construction stages. -/
theoremₛ js_stack_candidate_origin_archive_witness_l
    {ω θ Q E Owner rows Cfamily constructionPredicate candidateCode carrier
      height passive top row index point extender : M.Domain}
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (activePayload : ∀ stage row, Rd_entry_d stage row rows →
      ∃ p κ L F, Rd_entry_d stage p E ∧ It_payload_d p κ L F)
    (rowUnique : ∀ {stage row row' : M.Domain},
      Rd_entry_d stage row rows → Rd_entry_d stage row' rows → row = row')
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows Cfamily)
    (candidateMember : M.mem candidateCode Cfamily)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowPassive : M.mem row passive)
    (rowTag : Rd_triple_d row index point extender)
    (native : ∀ {c X η P A : M.Domain}, M.mem c Cfamily →
      Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d η X ∧
        Ra_cut_d constructionPredicate X P) :
    ∃ recoveredStage β N predicateCode,
      M.mem recoveredStage θ ∧
      Rd_entry_d recoveredStage row rows ∧
      Ra_archive_prefix_d rows recoveredStage β N passive ∧
      M.mem rows N ∧
      M.IsOrdinal β ∧ M.IsOrdinal index ∧ M.mem β index ∧
      Ja_value_d predicateCode β N ∧ Ja_value_d predicateCode index point ∧
      Ra_cut_d predicateCode N passive ∧
      M.mem index height ∧
      Steel_indexed_application_d ω Q E Owner rows recoveredStage index ∧
      Js_stack_tau_restricted_formation_certificate_d Cfamily rows
        recoveredStage row index := by
  obtain_dep ⟨recoveredStage, β, N, predicateCode, recoveredStageMem,
    recoveredRowEntry, archive, archiveMember, ordinalβ, ordinalIndex, βBelow,
    layerβ, layerIndex, nativePredicate, indexBelowHeight, certificate⟩ :=
    js_stack_candidate_archive_witness_recovery_l Z rowUnique origin
      candidateMember candidateData rowPassive rowTag native
  obtain_dep ⟨moveCode, payloadCritical, payloadLength, payloadExtender, move,
    payload⟩ := activePayload recoveredStage row recoveredRowEntry
  have recoveredApplication :=
    js_stack_candidate_application_of_archived_move_l Z moves move payload
      recoveredRowEntry rowTag
  exact ⟨recoveredStage, β, N, predicateCode, recoveredStageMem,
    recoveredRowEntry, archive, archiveMember, ordinalβ, ordinalIndex, βBelow,
    layerβ, layerIndex, nativePredicate, indexBelowHeight,
    recoveredApplication, certificate⟩

include Z in
/-- Exact-stage selected-operation origin.  In addition to bounded union
coverage, this form uses stage uniqueness for the registered row.  That is the
remaining completeness input needed to identify the archive stage with the
selected original stage; it is not a membership assumption in the final
filtered candidate pool. -/
theoremₛ js_stack_selected_operation_candidate_origin_at_stage_l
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
    (rowUnique : ∀ {stage row row' : M.Domain},
      Rd_entry_d stage row rows → Rd_entry_d stage row' rows → row = row')
    (rowStageUnique : ∀ {otherStage otherRow : M.Domain},
      Rd_entry_d otherStage otherRow rows → Rd_entry_d stage otherRow rows →
      otherStage = stage)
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
  obtain_dep ⟨recoveredStage, β, N, predicateCode, recoveredStageMem,
    recoveredRowEntry, archive, archiveMember, ordinalβ, ordinalIndex, βBelow,
    layerβ, layerIndex, nativePredicate, indexBelowHeight, recoveredApplication,
    certificate⟩ :=
    js_stack_candidate_origin_archive_witness_l Z moves activePayload rowUnique
      origin candidateMember candidateData rowPassive rowTag native
  have recoveredStageEq : recoveredStage = stage :=
    rowStageUnique recoveredRowEntry rowEntry
  subst recoveredStage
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
    candidateMember, candidateData, rowPassive, recoveredStageMem, rowEntry,
    archive, archiveMember, ordinalβ, ordinalIndex, βBelow,
    layerβ, layerIndex, nativePredicate, indexBelowHeight,
    recoveredApplication, certificate⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
