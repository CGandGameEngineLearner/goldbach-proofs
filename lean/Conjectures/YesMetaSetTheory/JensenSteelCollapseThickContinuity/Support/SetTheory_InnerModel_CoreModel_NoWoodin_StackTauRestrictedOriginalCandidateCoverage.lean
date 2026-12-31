import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedCandidateStageInput
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCandidateNativePayloadOwnership
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateRangeCoverage


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- Produce a certified candidate origin for an actual original active row.
The candidate is chosen above the row index, the selected-owner invariant puts
the extender in its carrier, and Jensen closure puts the same row in the native
passive cut.  The bounded origin then supplies the formation certificate at the
prescribed stage.  No candidate code, candidate passive membership, stack union
coverage, or minimality is assumed. -/
theoremₛ js_stack_original_operation_candidate_origin_of_height_l
    {ω root θ T Q G E Owner rows candidateSet constructionPredicate stackHeight
      stage row index point extender : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows candidateSet)
    (native : ∀ {c X height passive top : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (stageMem : M.mem stage θ)
    (rowEntry : Rd_entry_d stage row rows)
    (application : Steel_indexed_application_d ω Q E Owner rows stage index)
    (rowTag : Rd_triple_d row index point extender)
    (indexBelow : M.mem index stackHeight)
    (pointBelow : M.mem point index)
    (predicateRow : M.mem row constructionPredicate)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c candidateSet ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d
      ω Q E Owner rows θ candidateSet) :
    ∃ candidateCode carrier height passive top,
      M.mem candidateCode candidateSet ∧
      Rd_quad_d candidateCode carrier height passive top ∧
      M.mem row passive ∧ M.mem index height ∧
      Js_stack_tau_restricted_formation_certificate_d candidateSet rows stage row index := by
  obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, indexBelowHeight⟩ := heights index indexBelow
  have extenderMem := js_stack_candidate_selected_owner_payload_in_prefix_l Z
    (root := root) (treeOrder := T) (modelTable := Q) (mapTable := G)
    tree moves native ownerInCarrier candidateMember candidateData stageMem
    rowEntry application rowTag indexBelowHeight
  obtain_dep ⟨_β, ordinalβ, ordinalHeight, layer, heightRead, cut⟩ :=
    native candidateMember candidateData
  have rowPassive := js_stack_candidate_native_row_of_components_l Z
    ordinalβ ordinalHeight layer heightRead cut indexBelowHeight pointBelow
    extenderMem predicateRow rowTag
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, certificate⟩ :=
    js_stack_candidate_archive_witness_at_stage_l Z
      (fun {stage row row'} entry entry' => moves.row_function.2 stage row row' entry entry')
      origin candidateMember candidateData rowPassive rowTag native rowEntry
  exact ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, rowPassive, indexBelowHeight, certificate⟩

include Z in
/-- Feed the derived candidate origin to the Round 108 stage-input theorem.
The original application becomes an actual active critical row, so the
construction's forbidden-cofinality rule filters its critical point. -/
theoremₛ js_stack_original_operation_candidate_admissible_of_height_l
    {ω root θ T Q G E Owner rows rawCandidates formedCandidates candidateSet
      constructionPredicate robust stages rowBound indexBound pointBound
      extenderBound τ stackHeight stage row index point extender : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet rows)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows candidateSet)
    (native : ∀ {c X height passive top : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (stageMem : M.mem stage stages)
    (stageMemθ : M.mem stage θ)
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
    (indexBelow : M.mem index stackHeight)
    (pointBelow : M.mem point index)
    (predicateRow : M.mem row constructionPredicate)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c candidateSet ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d
      ω Q E Owner rows θ candidateSet) :
    Js_stack_tau_restricted_active_admissible_d Z
      ω Q E Owner rows formedCandidates robust stages
      rowBound indexBound pointBound extenderBound τ stage row index point extender := by
  obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, rowPassive, _indexBelowHeight, _certificate⟩ :=
    js_stack_original_operation_candidate_origin_of_height_l Z
      tree moves origin native stageMemθ rowEntry application rowTag indexBelow
      pointBelow predicateRow heights ownerInCarrier
  exact js_stack_original_operation_candidate_stage_input_l Z
    tree moves formed rawEntry origin candidateMember candidateData rowPassive native
    stageMem rowBoundMem robustMem indexBoundMem pointBoundMem extenderBoundMem
    rowTag rowEntry application forbidden

include Z in
/-- The pointwise original-to-candidate registration coverage used by
`js_stack_stage_tau_original_row_registration_l`.  The candidate code, native
quad, and passive-initialSegment membership are all produced from the actual active
step rather than supplied as registration assumptions. -/
theoremₛ js_stack_original_operation_candidate_complete_of_height_l
    {ω root θ T Q G E Owner rows rawCandidates formedCandidates candidateSet
      constructionPredicate robust stages rowBound indexBound pointBound
      extenderBound τ stackHeight stage row index point extender : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet rows)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows candidateSet)
    (native : ∀ {c X height passive top : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (stageMem : M.mem stage stages)
    (stageMemθ : M.mem stage θ)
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
    (indexBelow : M.mem index stackHeight)
    (pointBelow : M.mem point index)
    (predicateRow : M.mem row constructionPredicate)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c candidateSet ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d
      ω Q E Owner rows θ candidateSet) :
    ∃ candidateRow,
      Rd_entry_d stage candidateRow formedCandidates ∧
      Rd_triple_d candidateRow index point extender ∧
      M.mem candidateRow rowBound ∧ M.mem candidateRow robust ∧
      M.mem index indexBound ∧ M.mem point pointBound ∧
      M.mem extender extenderBound := by
  have actual := js_stack_original_operation_candidate_admissible_of_height_l Z
    tree moves formed rawEntry origin native stageMem stageMemθ
    rowBoundMem robustMem indexBoundMem pointBoundMem extenderBoundMem
    rowTag rowEntry application forbidden indexBelow pointBelow predicateRow
    heights ownerInCarrier
  exact ⟨row, actual.candidate.entry, actual.candidate.tag,
    actual.candidate.row_bound, actual.candidate.robust,
    actual.candidate.index_bound, actual.candidate.point_bound,
    actual.candidate.extender_bound⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
