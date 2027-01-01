import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateExactCut

/-! # Candidate passive-cut incidence with the original construction

The archived native predicate graph is not the original construction row table.
This module separates the incidence between a certified candidate's actual
passive cut and the recorded construction length, then separates the least-stage
graph of that incidence.  Totality uses recorded ancestry and the certified
candidate code; no construction stage, row entry, move, or payload is an input.
The least-stage graph is consumed to recover the original move and actual row
and to prove cofinality avoidance on the whole well-tagged passive cut.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The exact readback of a row paired with its least construction stage. -/
def Js_stack_candidate_native_least_stage_d
    (ω modelTable moveTable ownerTable rowTable constructionLength passive row stage : M.Domain) :
    Prop :=
  M.mem row passive ∧ M.mem stage constructionLength ∧
    Rd_entry_d stage row rowTable ∧
    (∃ index, Steel_indexed_application_d ω modelTable moveTable ownerTable
      rowTable stage index) ∧
    ∀ earlier, M.mem earlier constructionLength →
      Rd_entry_d earlier row rowTable →
      (∃ index, Steel_indexed_application_d ω modelTable moveTable ownerTable
        rowTable earlier index) → ¬ M.mem earlier stage

include Z in
/-- Separate the least-stage graph inside the product of the passive cut and the
construction length. Recorded ancestry supplies a witness in each stage fiber. -/
theoremₛ js_stack_candidate_native_least_stage_incidence_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet selected candidateCode carrier candidateHeight passive top
      : M.Domain}
    (selectedSubset : M.MemberSubset selected candidateSet)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier candidateHeight passive top) :
    ∃ Least,
      (∀ row stage, M.PairMember (kp_pair_l (ZF.modelsKP Z)) row stage Least ↔
        Js_stack_candidate_native_least_stage_d ω modelTable moveTable ownerTable
          rowTable constructionLength passive row stage) ∧
      ∀ row, M.mem row passive → ∃ stage, M.PairMember (kp_pair_l (ZF.modelsKP Z)) row stage Least := by
  obtainₛ Product, readProduct := ⟪passive × constructionLength⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Least, readLeast := ⟪pair ∈ Product |
    ∃ row ∈ passive, ∃ stage ∈ constructionLength,
      kpair0_sat_l(pair, row, stage) ∧ rd_entry0_sat_l(stage, row, rowTable) ∧
      (∃ index, Steel_indexed_application_d(ω, modelTable, moveTable, ownerTable,
        rowTable, stage, index)) ∧
      ∀ earlier ∈ constructionLength,
        rd_entry0_sat_l(earlier, row, rowTable) →
        (∃ index, Steel_indexed_application_d(ω, modelTable, moveTable, ownerTable,
          rowTable, earlier, index)) → ¬ (earlier ∈ stage)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readLeastExact (row stage : M.Domain) :
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) row stage Least ↔
        Js_stack_candidate_native_least_stage_d ω modelTable moveTable ownerTable
          rowTable constructionLength passive row stage := by
    constructor
    · rintro ⟨pair, hpair, hp⟩
      obtain_dep ⟨_, otherRow, hr, otherStage, hs, hcode, hentry, application, minimal⟩ :=
        (readLeast pair).mp hp
      obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hcode hpair
      exact ⟨hr, hs, hentry, application, minimal⟩
    · rintro ⟨hr, hs, hentry, application, minimal⟩
      obtain_dep ⟨pair, hpair⟩ := (kp_pair_l (ZF.modelsKP Z)).total row stage
      exact ⟨pair, hpair, (readLeast pair).mpr
        ⟨(readProduct pair).mpr ⟨row, hr, stage, hs, hpair⟩, row, hr, stage, hs,
          hpair, hentry, application, minimal⟩⟩
  refine ⟨Least, readLeastExact, ?_⟩
  intro row rowPassive
  have candidateSetMember : M.mem candidateCode candidateSet :=
    selectedSubset candidateCode candidateMember
  obtain_dep ⟨stage, index, stageMember, rowEntry, application⟩ :=
    ancestry.2 candidateSetMember candidateData rowPassive
  obtainₛ Stages, readStages := ⟪earlier ∈ constructionLength |
    rd_entry0_sat_l(earlier, row, rowTable) ∧
    (∃ index, Steel_indexed_application_d(ω, modelTable, moveTable, ownerTable,
      rowTable, earlier, index))⟫ using (kp_pair_l (ZF.modelsKP Z))
  have nonempty : ∃ earlier, M.mem earlier Stages :=
    ⟨stage, (readStages stage).mpr ⟨stageMember, rowEntry, index, application⟩⟩
  obtain_dep ⟨first, firstStages, minimal⟩ :=
    KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
  obtain_dep ⟨firstMember, firstEntry, firstApplication⟩ :=
    (readStages first).mp firstStages
  refine ⟨first, (readLeastExact row first).mpr
    ⟨rowPassive, firstMember, firstEntry, firstApplication, ?_⟩⟩
  intro earlier earlierMember earlierEntry earlierApplication before
  exact minimal earlier ((readStages earlier).mpr
    ⟨earlierMember, earlierEntry, earlierApplication⟩) before

include Z in
/-- Consume one member of the least-stage incidence graph.  The original
application supplies the move and payload; same-stage row-function uniqueness
identifies its selected row with the named passive row, and triple uniqueness
identifies the application index. -/
theoremₛ js_stack_candidate_native_least_stage_row_avoids_cofinality_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable passive Least stage rowCode rowIndex criticalPoint extenderCode τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (readLeast : ∀ row stage, M.PairMember (kp_pair_l (ZF.modelsKP Z)) row stage Least ↔
      Js_stack_candidate_native_least_stage_d ω modelTable moveTable ownerTable
        rowTable constructionLength passive row stage)
    (leastMember : M.PairMember (kp_pair_l (ZF.modelsKP Z)) rowCode stage Least)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    ∃ moveCode payloadCritical payloadLength payloadPredicate,
      M.mem stage constructionLength ∧
      Rd_entry_d stage rowCode rowTable ∧
      Rd_entry_d stage moveCode moveTable ∧
      It_payload_d moveCode payloadCritical payloadLength payloadPredicate ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage rowIndex ∧
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode ∧
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨_rowPassive, stageMember, rowEntry, ⟨index, application⟩, _minimal⟩ :=
    (readLeast rowCode stage).mp leastMember
  obtain_dep ⟨_successor, _predecessor, _sourceCode, _targetCode, _carrierCode, _mapCode,
    moveCode, payloadCritical, payloadLength, payloadPredicate, _ownerSet, selectedRow,
    _selectedExtender, _successorMember, _successorStage, _predecessorEdge, _sourceEntry,
    _targetEntry, _carrierEntry, _arrow, moveEntry, payload, _active, _ownerEntry,
    selectedEntry, _selectedOwner, selectedTag, _restriction⟩ :=
    application.original_step_l Z tree
  have sameRow : selectedRow = rowCode :=
    moves.row_function.2 stage selectedRow rowCode selectedEntry rowEntry
  subst selectedRow
  have sameIndex : index = rowIndex := (selectedTag.unique_l rowTag).1
  subst index
  have active := js_stack_active_critical_row_of_application_l Z tree moves
    application rowEntry rowTag
  exact ⟨moveCode, payloadCritical, payloadLength, payloadPredicate,
    stageMember, rowEntry, moveEntry, payload, application, active, forbidden active⟩

include Z in
/-- Derive cofinality avoidance for every well-tagged row of the actual passive
cut.  This is the consumer of the separated least-stage incidence graph. -/
theoremₛ js_stack_candidate_native_passive_cut_avoids_cofinality_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet selected candidateCode carrier candidateHeight passive top τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedSubset : M.MemberSubset selected candidateSet)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier candidateHeight passive top)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    ∀ row rowIndex criticalPoint extenderCode,
      M.mem row passive →
      Rd_triple_d row rowIndex criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨Least, readLeast, total⟩ :=
    js_stack_candidate_native_least_stage_incidence_l Z selectedSubset ancestry
      candidateMember candidateData
  intro row rowIndex criticalPoint extenderCode rowPassive rowTag
  obtain_dep ⟨stage, leastMember⟩ := total row rowPassive
  obtain_dep ⟨_moveCode, _payloadCritical, _payloadLength, _payloadPredicate,
    _stageMember, _rowEntry, _moveEntry, _payload, _application, _active, notCofinal⟩ :=
    js_stack_candidate_native_least_stage_row_avoids_cofinality_l Z tree moves
      readLeast leastMember rowTag forbidden
  exact notCofinal

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
