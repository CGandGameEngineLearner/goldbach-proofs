import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedOriginalCandidateCoverage
import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.CertifiedCandidateSupport_NativeOrigin
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateExactCut
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Padding


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_stack_indexed_application_lift_l
    {ω Q E Owner rows Q' E' Owner' rows' stage index : M.Domain}
    (modelInto : ∀ {i c}, Rd_entry_d i c Q → Rd_entry_d i c Q')
    (moveInto : ∀ {i p}, Rd_entry_d i p E → Rd_entry_d i p E')
    (ownerInto : ∀ {i a}, Rd_entry_d i a Owner → Rd_entry_d i a Owner')
    (rowInto : ∀ {i r}, Rd_entry_d i r rows → Rd_entry_d i r rows')
    (application : Steel_indexed_application_d ω Q E Owner rows stage index) :
    Steel_indexed_application_d ω Q' E' Owner' rows' stage index := by
  obtain_dep ⟨c, A, r, p, κ, L, F, H, hc, hA, hr, rA, tag, hp, payload,
    ordinal, restriction⟩ := application
  exact ⟨c, A, r, p, κ, L, F, H, modelInto hc, ownerInto hA, rowInto hr,
    rA, tag, moveInto hp, payload, ordinal, restriction⟩

inductive Js_stack_certified_stage_extension_d
    (Z : M.Models ZF)
    (ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender : M.Domain) : Prop where
  | successor
      {predecessor : M.Domain}
      (extension : It_extension_d oldLength stage predecessor oldOrder oldModels
        oldMaps oldMoves newLength newOrder newModels newMaps newMoves)
      (stageOld : M.mem stage oldLength)
      (ownerInto : ∀ {i a}, Rd_entry_d i a oldOwners → Rd_entry_d i a newOwners)
      (rowInto : ∀ {i r}, Rd_entry_d i r oldRows → Rd_entry_d i r newRows)
      (rowEntry : Rd_entry_d stage row newRows)
      (application : Steel_indexed_application_d ω newModels newMoves newOwners
        newRows stage index)
      (rowTag : Rd_triple_d row index point extender) :
      Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder oldModels
        oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
        newMoves newOwners newRows stage row index point extender
  | limit
      {branch : M.Domain}
      (extension : It_limit_extension_d Z ω root oldLength oldOrder oldModels
        oldMaps oldMoves branch newLength newOrder newModels newMaps)
      (moveEq : oldMoves = newMoves)
      (stageOld : M.mem stage oldLength)
      (ownerInto : ∀ {i a}, Rd_entry_d i a oldOwners → Rd_entry_d i a newOwners)
      (rowInto : ∀ {i r}, Rd_entry_d i r oldRows → Rd_entry_d i r newRows)
      (rowEntry : Rd_entry_d stage row newRows)
      (application : Steel_indexed_application_d ω newModels newMoves newOwners
        newRows stage index)
      (rowTag : Rd_triple_d row index point extender) :
      Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder oldModels
        oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
        newMoves newOwners newRows stage row index point extender

include Z in
theoremₛ Js_stack_certified_stage_extension_d.length_mem_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender) :
    M.mem oldLength newLength := by
  cases extension with
  | successor extension _ _ _ _ _ _ => exact extension.1.predecessor_mem
  | limit extension _ _ _ _ _ _ _ => exact extension.successor.predecessor_mem

include Z in
theoremₛ Js_stack_certified_stage_extension_d.stage_mem_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender)
    (oldOrdinal : M.IsOrdinal oldLength) :
    M.mem stage newLength := by
  cases extension with
  | successor step stageOld _ _ _ _ _ =>
      exact ((KP.successor_isOrdinal (ZF.modelsKP Z) oldOrdinal step.1).transitive)
        oldLength step.1.predecessor_mem stage stageOld
  | limit step _ stageOld _ _ _ _ _ =>
      exact ((KP.successor_isOrdinal (ZF.modelsKP Z) oldOrdinal step.successor).transitive)
        oldLength step.successor.predecessor_mem stage stageOld

include Z in
theoremₛ Js_stack_certified_stage_extension_d.new_row_entry_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender) :
    Rd_entry_d stage row newRows := by
  cases extension with
  | successor _ _ _ _ rowEntry _ _ => exact rowEntry
  | limit _ _ _ _ _ rowEntry _ _ => exact rowEntry

include Z in
theoremₛ Js_stack_certified_stage_extension_d.new_application_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender) :
    Steel_indexed_application_d ω newModels newMoves newOwners newRows stage index := by
  cases extension with
  | successor _ _ _ _ _ application _ => exact application
  | limit _ _ _ _ _ _ application _ => exact application

include Z in
theoremₛ Js_stack_certified_stage_extension_d.new_row_tag_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender) :
    Rd_triple_d row index point extender := by
  cases extension with
  | successor _ _ _ _ _ _ rowTag => exact rowTag
  | limit _ _ _ _ _ _ _ rowTag => exact rowTag

include Z in
theoremₛ Js_stack_certified_stage_extension_d.row_into_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender)
    {i r : M.Domain} (entry : Rd_entry_d i r oldRows) :
    Rd_entry_d i r newRows := by
  cases extension with
  | successor _ _ _ rowInto _ _ _ => exact rowInto entry
  | limit _ _ _ _ rowInto _ _ _ => exact rowInto entry

include Z in
theoremₛ Js_stack_certified_stage_extension_d.indexed_application_lift_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender)
    {i lam : M.Domain}
    (application : Steel_indexed_application_d ω oldModels oldMoves oldOwners
      oldRows i lam) :
    Steel_indexed_application_d ω newModels newMoves newOwners newRows i lam := by
  cases extension with
  | successor extension _ ownerInto rowInto _ _ _ =>
      exact js_stack_indexed_application_lift_l
        (fun {i c} entry => extension.2.2.1 i c entry)
        (fun {i p} entry => extension.2.2.2.2.1 i p entry) ownerInto rowInto application
  | limit extension moveEq _ ownerInto rowInto _ _ _ =>
      obtain_dep ⟨L, A, p, H, R, r, d, N, W, P, _order, _system, _limit,
        _mem, _transitive, _cone, modelRead, _mapRead⟩ := extension.limit
      exact js_stack_indexed_application_lift_l
        (fun {stage model} entry => (modelRead stage model).mpr (Or.inl entry))
        (fun {stage operation} entry => moveEq ▸ entry)
        ownerInto rowInto application

structure Js_stack_certified_extended_first_registration_d
    (ω oldModels oldMoves oldOwners oldRows oldLength newModels newMoves
      newOwners newRows newLength passive row firstStage index : M.Domain) : Prop where
  original_first : Js_stack_candidate_native_least_stage_d ω oldModels oldMoves
    oldOwners oldRows oldLength passive row firstStage
  first_stage_mem : M.mem firstStage newLength
  row_entry : Rd_entry_d firstStage row newRows
  application : Steel_indexed_application_d ω newModels newMoves newOwners
    newRows firstStage index

include Z in
theoremₛ Js_stack_certified_stage_extension_d.old_first_registration_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage newRow newIndex newPoint newExtender passive row firstStage rowIndex
      point extender : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage newRow newIndex newPoint newExtender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (oldMovesTable : Steel_indexed_moves_d Z ω oldModels oldMoves oldOwners oldRows)
    (first : Js_stack_candidate_native_least_stage_d ω oldModels oldMoves oldOwners
      oldRows oldLength passive row firstStage)
    (rowTag : Rd_triple_d row rowIndex point extender) :
    Js_stack_certified_extended_first_registration_d ω oldModels oldMoves oldOwners
      oldRows oldLength newModels newMoves newOwners newRows newLength passive row
      firstStage rowIndex := by
  have firstCertificate := first
  obtain_dep ⟨_rowPassive, firstOld, firstEntry, ⟨index, oldApplication⟩,
    _minimal⟩ := first
  have oldApplicationFull := oldApplication
  obtain_dep ⟨_c, _A, selectedRow, _p, _κ, _L, _F, _H, _hc, _hA,
    selectedEntry, _rA, selectedTag, _hp, _payload, _ordinal, _restriction⟩ :=
    oldApplication
  have sameRow : selectedRow = row :=
    oldMovesTable.row_function.2 firstStage selectedRow row selectedEntry firstEntry
  subst selectedRow
  have sameIndex : index = rowIndex := (selectedTag.unique_l rowTag).1
  subst index
  refine ⟨firstCertificate, ?_,
    Js_stack_certified_stage_extension_d.row_into_l Z extension firstEntry,
    Js_stack_certified_stage_extension_d.indexed_application_lift_l Z extension oldApplicationFull⟩
  have lengthMem := Js_stack_certified_stage_extension_d.length_mem_l Z extension
  have newOrdinal : M.IsOrdinal newLength := by
    cases extension with
    | successor step _ _ _ _ _ _ =>
        exact KP.successor_isOrdinal (ZF.modelsKP Z) oldOrdinal step.1
    | limit step _ _ _ _ _ _ _ =>
        exact KP.successor_isOrdinal (ZF.modelsKP Z) oldOrdinal step.successor
  exact newOrdinal.transitive oldLength lengthMem firstStage firstOld

include Z in
theoremₛ js_stack_certified_stage_extension_old_passive_traceability_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage newRow newIndex newPoint newExtender candidateSet : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage newRow newIndex newPoint newExtender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (oldMovesTable : Steel_indexed_moves_d Z ω oldModels oldMoves oldOwners oldRows)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows candidateSet) :
    ∀ candidateCode carrier height passive top,
      M.mem candidateCode candidateSet → Rd_quad_d candidateCode carrier height passive top →
      ∀ row rowIndex criticalPoint extenderCode,
        M.mem row passive → Rd_triple_d row rowIndex criticalPoint extenderCode →
        ∃ firstStage,
          Js_stack_certified_extended_first_registration_d ω oldModels oldMoves
            oldOwners oldRows oldLength newModels newMoves newOwners newRows newLength
            passive row firstStage rowIndex := by
  intro candidateCode carrier height passive top candidateMember candidateData
  obtain_dep ⟨Least, readLeast, total⟩ :=
    js_stack_candidate_native_least_stage_incidence_l (selected := candidateSet) Z
      (fun _ member => member) ancestry candidateMember candidateData
  intro row rowIndex criticalPoint extenderCode rowPassive rowTag
  obtain_dep ⟨firstStage, leastMember⟩ := total row rowPassive
  exact ⟨firstStage, Js_stack_certified_stage_extension_d.old_first_registration_l Z extension oldOrdinal oldMovesTable
    ((readLeast row firstStage).mp leastMember) rowTag⟩

include Z in
theoremₛ js_stack_certified_stage_extension_new_candidate_origin_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender candidateSet constructionPredicate stackHeight
      : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (tree : It_tree_core_d Z ω root newLength newOrder newModels newMaps newMoves)
    (moves : Steel_indexed_moves_d Z ω newModels newMoves newOwners newRows)
    (origin : Js_stack_candidate_bounded_native_origin_d newLength newRows candidateSet)
    (native : ∀ {c X height passive top : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (indexBelow : M.mem index stackHeight)
    (pointBelow : M.mem point index)
    (predicateRow : M.mem row constructionPredicate)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c candidateSet ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d
      ω newModels newMoves newOwners newRows newLength candidateSet) :
    ∃ candidateCode carrier height passive top,
      M.mem candidateCode candidateSet ∧
      Rd_quad_d candidateCode carrier height passive top ∧
      M.mem row passive ∧ M.mem index height ∧
      Js_stack_tau_restricted_formation_certificate_d candidateSet newRows stage row index := by
  exact js_stack_original_operation_candidate_origin_of_height_l Z tree moves origin native
    (Js_stack_certified_stage_extension_d.stage_mem_l Z extension oldOrdinal)
    (Js_stack_certified_stage_extension_d.new_row_entry_l Z extension)
    (Js_stack_certified_stage_extension_d.new_application_l Z extension)
    (Js_stack_certified_stage_extension_d.new_row_tag_l Z extension) indexBelow pointBelow
    predicateRow heights ownerInCarrier

theoremₛ js_stack_certified_formation_certificate_registration_l
    {rawCandidates formedCandidates candidateSet archiveFn stage row index point
      extender : M.Domain}
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet archiveFn)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (rowTag : Rd_triple_d row index point extender)
    (certificate : Js_stack_tau_restricted_formation_certificate_d candidateSet
      archiveFn stage row index) :
    Rd_entry_d stage row formedCandidates ∧ Rd_triple_d row index point extender := by
  exact ⟨js_stack_archive_witness_formed_entry_l formed rawEntry rowTag certificate,
    rowTag⟩

include Z in
theoremₛ js_stack_certified_stage_extension_new_registration_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage row index point extender rawCandidates formedCandidates candidateSet
      constructionPredicate stackHeight : M.Domain}
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage row index point extender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (tree : It_tree_core_d Z ω root newLength newOrder newModels newMaps newMoves)
    (moves : Steel_indexed_moves_d Z ω newModels newMoves newOwners newRows)
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet newRows)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (origin : Js_stack_candidate_bounded_native_origin_d newLength newRows candidateSet)
    (native : ∀ {c X height passive top : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (indexBelow : M.mem index stackHeight)
    (pointBelow : M.mem point index)
    (predicateRow : M.mem row constructionPredicate)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c candidateSet ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d
      ω newModels newMoves newOwners newRows newLength candidateSet) :
    Rd_entry_d stage row formedCandidates ∧ Rd_triple_d row index point extender := by
  obtain_dep ⟨candidateCode, carrier, height, passive, top, _candidateMember,
    _candidateData, _rowPassive, _indexBelowHeight, certificate⟩ :=
    js_stack_certified_stage_extension_new_candidate_origin_l Z extension oldOrdinal
      tree moves origin native indexBelow pointBelow predicateRow heights ownerInCarrier
  exact js_stack_certified_formation_certificate_registration_l formed rawEntry
    (Js_stack_certified_stage_extension_d.new_row_tag_l Z extension) certificate

include Z in
theoremₛ js_stack_certified_stage_extension_stack_first_registration_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      stage newRow newIndex newPoint newExtender candidateSet selected candidateCode
      carrier height passive top constructionRows τ row rowIndex
      criticalPoint extenderCode : M.Domain}
    (moves : Steel_indexed_moves_d Z ω oldModels oldMoves oldOwners oldRows)
    (ordinal : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (higher : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s candidateSet ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r candidateSet →
      M.mem s candidateSet → Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows candidateSet)
    (readConstruction : ∀ r, M.mem r constructionRows ↔ ∃ stage index,
      M.mem stage oldLength ∧ Rd_entry_d stage r oldRows ∧
      Steel_indexed_application_d ω oldModels oldMoves oldOwners oldRows stage index)
    (selectedSubset : M.MemberSubset selected candidateSet)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowPassive : M.mem row passive)
    (rowTag : Rd_triple_d row rowIndex criticalPoint extenderCode)
    (extension : Js_stack_certified_stage_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows stage newRow newIndex newPoint newExtender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (newTree : It_tree_core_d Z ω root newLength newOrder newModels newMaps newMoves)
    (newMoveTable : Steel_indexed_moves_d Z ω newModels newMoves newOwners newRows)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω newLength newOrder newModels newMaps
        newMoves newOwners newRows stage rowIndex rowCode criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    ∃ stackRows,
      (∀ p, M.mem p stackRows ↔ ∃ r X η P A,
        M.mem r candidateSet ∧ Rd_quad_d r X η P A ∧ M.mem p P) ∧
      Je_seq_indexed_d stackRows ∧
      (∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
        Je_seq_passive_cut_d stackRows η P ∧ Js_stack_top_rows_d stackRows η A) ∧
      M.mem row stackRows ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨_firstStage, extendedFirst⟩ :=
    js_stack_certified_stage_extension_old_passive_traceability_l Z extension oldOrdinal
      moves ancestry candidateCode carrier height passive top
      (selectedSubset candidateCode candidateMember) candidateData row rowIndex criticalPoint
      extenderCode rowPassive rowTag
  have active := js_stack_active_critical_row_of_application_l Z newTree newMoveTable
    extendedFirst.application extendedFirst.row_entry rowTag
  have notCofinal := forbidden active
  obtain_dep ⟨stackRows, members, indexed, cuts, _same⟩ :=
    js_stack_construction_rows_limit_union_l Z ordinal higher comparable ancestry
      readConstruction
  have rowStack : M.mem row stackRows :=
    (members row).mpr ⟨candidateCode, carrier, height, passive, top,
      selectedSubset candidateCode candidateMember, candidateData, rowPassive⟩
  exact ⟨stackRows, members, indexed, cuts, rowStack, notCofinal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
