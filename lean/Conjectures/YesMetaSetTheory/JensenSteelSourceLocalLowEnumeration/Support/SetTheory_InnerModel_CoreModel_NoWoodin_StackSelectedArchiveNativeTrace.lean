import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateUnionOrigin
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateTraceOrigin
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackRobustArchiveCriticalSet

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ js_stack_candidate_native_archive_trace_of_bounded_origin_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet candidateCode carrier height passive top rowCode rowIndex
      criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (origin : Js_stack_candidate_bounded_native_origin_d constructionLength rowTable candidateSet)
    (activePayload : ∀ stage row, Rd_entry_d stage row rowTable →
      ∃ p κ L F, Rd_entry_d stage p moveTable ∧ It_payload_d p κ L F)
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ∃ stage, M.mem stage constructionLength ∧
      Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage := by
  obtain_dep ⟨E, archiveFn, β, N, archiveMember, archiveTable, indexedE, nativeE,
    readArchive⟩ := origin candidateMember candidateData
  obtain_dep ⟨stage, stageMember, archive, archiveEntry⟩ := readArchive rowCode rowMember
  have rowEntry : Rd_entry_d stage rowCode rowTable := by
    simpa [archiveTable] using archiveEntry
  obtain_dep ⟨p, κ, L, F, move, payload⟩ := activePayload stage rowCode rowEntry
  have application := js_stack_candidate_application_of_archived_move_l Z moves move payload
    rowEntry rowTag
  exact ⟨stage, stageMember,
    js_stack_candidate_archive_trace_of_application_l Z tree moves stageMember rowEntry
      application archive archiveMember archiveTable indexedE nativeE⟩

include Z in
theoremₛ js_stack_candidate_native_family_archive_trace_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (origin : Js_stack_candidate_bounded_native_origin_d constructionLength rowTable candidateSet)
    (activePayload : ∀ stage row, Rd_entry_d stage row rowTable →
      ∃ p κ L F, Rd_entry_d stage p moveTable ∧ It_payload_d p κ L F) :
    ∀ {r X η P A row i point extender : M.Domain},
      M.mem r candidateSet → Rd_quad_d r X η P A → M.mem row P →
      Rd_triple_d row i point extender →
      ∃ stage, M.mem stage constructionLength ∧
        Js_stack_candidate_archive_trace_at_d moveTable rowTable P row stage := by
  intro r X η P A row i point extender candidateMember candidateData rowMember rowTag
  exact js_stack_candidate_native_archive_trace_of_bounded_origin_l Z tree moves origin
    activePayload candidateMember candidateData rowMember rowTag

section ConstructedCriticalSetFilter

variable (C : M.Models ZFC)

theoremₛ js_stack_thick_filter_of_selected_cofinal_archive_native_trace_l
    {X : M.Domain}
    (hx : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ p, M.mem p X ∧ Pair_d M p a b)
    {ω Ω δ κ τ stackRows
      root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      Cfamily D selectGraph selected : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (inside : M.MemberSubset δ X)
    (relativeExists : ∀ η (hη : M.mem η δ), M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ η →
      ∃ μ : (rt_model_l X nx).Domain,
        (rt_model_l X nx).IsCofinality (rt_pair_l hx nx C.1 pair) μ
          ⟨η, inside η hη⟩)
    (tree : It_tree_core_d (ZFC.models_zf_l C) ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d (ZFC.models_zf_l C) ω modelTable moveTable ownerTable rowTable)
    (origin : Js_stack_candidate_bounded_native_origin_d constructionLength rowTable Cfamily)
    (activePayload : ∀ stage row, Rd_entry_d stage row rowTable →
      ∃ p κ L F, Rd_entry_d stage p moveTable ∧ It_payload_d p κ L F)
    (selectedExact : ∀ r, M.mem r selected ↔
      ∃ d, M.mem d D ∧ Rd_entry_d d r selectGraph)
    (selectedSubset : M.MemberSubset selected Cfamily)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d (ZFC.models_zf_l C) ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ criticalPoint)
    (coverage : ∀ p, M.mem p stackRows → ∃ r X η P A,
      M.mem r selected ∧ Rd_quad_d r X η P A ∧ M.mem p P) :
    ∃ critical A F,
      (∀ μ, M.mem μ critical ↔ Js_stack_archive_critical_point_d stackRows μ) ∧
      (∀ η, M.mem η A ↔ ∃ hη : M.mem η δ,
        ∃ μ : (rt_model_l X nx).Domain,
          (rt_model_l X nx).IsCofinality (rt_pair_l hx nx C.1 pair) μ
            ⟨η, inside η hη⟩ ∧ ¬ M.mem μ.val critical) ∧
      (∀ B, M.mem B F ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X δ τ A B) ∧
      (∀ B, M.mem B F ↔ M.MemberSubset B X ∧
        ∃ Q, Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ τ Q ∧ M.MemberSubset Q B) ∧
      FilterZF.IsFilter_d (ℳ := M) X F ∧ FilterZF.Proper_d (ℳ := M) F ∧
      Ed_complete_d Ω X F := by
  exact js_stack_thick_filter_of_selected_cofinal_archive_constructed_critical_set_l C
    hx nx pair hω hcf regular ωΩ τΩ Ωκ inside relativeExists tree moves
    selectedExact selectedSubset
    (fun member code row tag =>
      js_stack_candidate_native_family_archive_trace_l (ZFC.models_zf_l C) tree moves origin activePayload
        member code row tag) forbidden coverage

end ConstructedCriticalSetFilter

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
