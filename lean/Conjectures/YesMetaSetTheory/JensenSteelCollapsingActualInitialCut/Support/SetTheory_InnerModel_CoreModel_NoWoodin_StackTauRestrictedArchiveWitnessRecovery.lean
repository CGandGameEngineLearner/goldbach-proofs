import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedLeastOriginalRow
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateRangeCoverage


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_stack_archive_tuple3_triple_l {v : Fin 3 → M.Domain} {p : M.Domain}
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
theoremₛ js_stack_candidate_passive_row_index_below_height_l
    {candidateSet constructionPredicate candidateCode carrier height passive top
      row index point extender : M.Domain}
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem row passive)
    (rowTag : Rd_triple_d row index point extender)
    (ordinalIndex : M.IsOrdinal index)
    (native : ∀ {c X η P A : M.Domain}, M.mem c candidateSet →
      Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d η X ∧
        Ra_cut_d constructionPredicate X P) :
    M.mem index height := by
  obtain_dep ⟨β, _ordinalβ, _ordinalHeight, layer, heightRead, cut⟩ :=
    native candidateMember candidateData
  have rowCarrier : M.mem row carrier := ((ra_cut_iff_l.mp cut row).mp rowMember).1
  have carrierTransitive : M.TransitiveSet carrier :=
    ja_value_trans_l (ZF.models_kpi_l Z) layer
  obtain_dep ⟨tailCode, _tailTag, rowPair⟩ := rowTag
  have rowCoordinates := rowPair.mem_l M carrierTransitive rowCarrier
  exact (heightRead index).mpr ⟨rowCoordinates.1, ordinalIndex⟩

include Z in
theoremₛ js_stack_candidate_archive_witness_recovery_l
    {rowTable constructionLength candidateSet constructionPredicate candidateCode carrier
      height passive top row index point extender : M.Domain}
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
        Ra_cut_d constructionPredicate X P) :
    ∃ stage β N F,
      M.mem stage constructionLength ∧
      Rd_entry_d stage row rowTable ∧
      Ra_archive_prefix_d rowTable stage β N passive ∧
      M.mem rowTable N ∧
      M.IsOrdinal β ∧ M.IsOrdinal index ∧ M.mem β index ∧
      Ja_value_d F β N ∧ Ja_value_d F index point ∧
      Ra_cut_d F N passive ∧
      M.mem index height ∧
      Js_stack_tau_restricted_formation_certificate_d candidateSet rowTable stage row index := by
  obtain_dep ⟨_E, archiveFn, β, N, archiveMember, archiveTable, _indexedE, _nativeE,
    readArchive⟩ := origin candidateMember candidateData
  obtain_dep ⟨stage, stageMember, archive, archiveEntry⟩ := readArchive row rowMember
  have archive' : Ra_archive_prefix_d rowTable stage β N passive := by
    simpa [archiveTable] using archive
  have archiveMember' : M.mem rowTable N := by
    simpa [archiveTable] using archiveMember
  have rowEntry : Rd_entry_d stage row rowTable := by
    simpa [archiveTable] using archiveEntry
  have archiveKept := archive'
  obtain_dep ⟨archivedRow, coordinates, tracedEntry, tuple, ordinalOriginal, below,
    level, lower, nativeF⟩ := archive'
  have tracedRowEntry : Rd_entry_d stage archivedRow rowTable := by
    simpa [archiveTable] using tracedEntry
  have sameRow : archivedRow = row :=
    rowUnique tracedRowEntry rowEntry
  subst archivedRow
  have triple : Rd_triple_d row (coordinates 0) (coordinates 1) (coordinates 2) :=
    js_stack_archive_tuple3_triple_l tuple
  obtain ⟨sameIndex, samePoint, sameExtender⟩ := triple.unique_l rowTag
  have ordinalIndex : M.IsOrdinal index := sameIndex ▸ ordinalOriginal
  have indexBelow : M.mem index height :=
    js_stack_candidate_passive_row_index_below_height_l Z candidateMember candidateData
      rowMember rowTag ordinalIndex native
  subst index
  subst point
  subst extender
  refine ⟨stage, β, N, coordinates 2, stageMember, rowEntry, archiveKept, archiveMember',
    ordinalOriginal.mem below, ordinalOriginal, below, lower, level, nativeF, indexBelow, ?_⟩
  exact ⟨candidateCode, carrier, height, passive, top, β, N,
    candidateMember, candidateData, rowMember, indexBelow, archiveMember', archiveKept⟩

theoremₛ js_stack_archive_witness_formed_entry_l
    {rawCandidates formedCandidates candidateSet archiveFn stage row index point extender : M.Domain}
    (formed : Js_stack_tau_restricted_formed_graph_spec_d rawCandidates formedCandidates
      candidateSet archiveFn)
    (rawEntry : Rd_entry_d stage row rawCandidates)
    (rowTag : Rd_triple_d row index point extender)
    (certificate : Js_stack_tau_restricted_formation_certificate_d candidateSet archiveFn
      stage row index) :
    Rd_entry_d stage row formedCandidates := by
  exact (formed stage row).mpr ⟨rawEntry, index, point, extender, rowTag, certificate⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
