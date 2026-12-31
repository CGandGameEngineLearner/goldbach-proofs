import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedConstructionRecognition
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateExactCut


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A candidate row keeps the certificate of the true cutpoint at which it was
formed.  The passive membership and index bound tie it to that cutpoint; the
archive initialSegment identifies the passive predicate at the candidate stage.  No candidate-coverage or recursion predicate is stored here. -/
def Js_stack_tau_restricted_formation_certificate_d
    (candidateSet archiveFn stage row index : M.Domain) : Prop :=
  ∃ previousCandidate carrier height passive top β N,
    M.mem previousCandidate candidateSet ∧
    Rd_quad_d previousCandidate carrier height passive top ∧
    M.mem row passive ∧ M.mem index height ∧
    M.mem archiveFn N ∧ Ra_archive_prefix_d archiveFn stage β N passive

/-- Retain exactly the raw candidate entries that occur in the passive sequence
of a cut certified by the stage archive. -/
def Js_stack_tau_restricted_formed_graph_spec_d
    (rawCandidates formedCandidates candidateSet archiveFn : M.Domain) : Prop :=
  ∀ stage row, Rd_entry_d stage row formedCandidates ↔
    Rd_entry_d stage row rawCandidates ∧
    ∃ index point extender,
      Rd_triple_d row index point extender ∧
      Js_stack_tau_restricted_formation_certificate_d candidateSet archiveFn stage row index

include Z in
/-- Separate the raw candidate graph by retained formation evidence.  This is
the candidate domain minimized below; it is not the single-valued row table. -/
theoremₛ js_stack_stage_tau_formed_candidate_graph_l
    {rawCandidates candidateSet archiveFn : M.Domain} :
    ∃ candidates,
      Js_stack_tau_restricted_formed_graph_spec_d rawCandidates candidates
        candidateSet archiveFn := by
  obtainₛ candidates, candidatesSpec :=
    ⟪pairCode ∈ rawCandidates |
      ∃ stage row index point extender,
        kpair_sat_l(pairCode, stage, row) ∧
        Rd_triple_d(row, index, point, extender) ∧
        ∃ previousCandidate carrier height passive top β N,
          previousCandidate ∈ candidateSet ∧
          Rd_quad_d(previousCandidate, carrier, height, passive, top) ∧
          row ∈ passive ∧ index ∈ height ∧
          archiveFn ∈ N ∧ Ra_archive_prefix_d(archiveFn, stage, β, N, passive)⟫ via Z
  refine ⟨candidates, ?_⟩
  dsimp [Js_stack_tau_restricted_formed_graph_spec_d]
  intro stage row
  constructor
  · intro entry
    obtain ⟨pairCode, pairSat, pairMem⟩ := entry
    obtain ⟨rawMem, stage', row', index, point, extender, pairSat', tag, formation⟩ :=
      (candidatesSpec pairCode).mp pairMem
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pairSat pairSat'
    exact ⟨⟨pairCode, pairSat, rawMem⟩, index, point, extender, tag, formation⟩
  · rintro ⟨rawEntry, index, point, extender, tag, formation⟩
    obtain ⟨pairCode, pairSat, rawMem⟩ := rawEntry
    exact ⟨pairCode, pairSat, (candidatesSpec pairCode).mpr
      ⟨rawMem, stage, row, index, point, extender, pairSat, tag, formation⟩⟩

include Z in
/-- The restriction is exact at each stage if the raw row has a certified cut.
In particular a first feasible row is selected among all certified candidates,
which may have different indices at the same stage. -/
theoremₛ js_stack_stage_tau_choose_formed_rows_l
    {rawCandidates candidateSet archiveFn robust stages
      rowBound indexBound pointBound extenderBound τ : M.Domain}
    (ordinalIndices : ∀ index, M.mem index indexBound → M.IsOrdinal index)
    (uniqueIndex : ∀ {stage row row' index point point' extender extender' : M.Domain},
      Rd_entry_d stage row rawCandidates → Rd_entry_d stage row' rawCandidates →
      Rd_triple_d row index point extender →
      Rd_triple_d row' index point' extender' → row = row') :
    ∃ candidates active selected,
      Js_stack_tau_restricted_formed_graph_spec_d rawCandidates candidates candidateSet archiveFn ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) selected active rowBound ∧
      (∀ stage, M.mem stage active ↔ ∃ row index point extender,
        Js_stack_tau_restricted_allowed_candidate_d Z rawCandidates robust stages
          rowBound indexBound pointBound extenderBound τ stage row index point extender ∧
        Js_stack_tau_restricted_formation_certificate_d candidateSet archiveFn stage row index) ∧
      (∀ stage row, Rd_entry_d stage row selected → ∃ index point extender,
        Js_stack_tau_restricted_first_adoption_d Z candidates robust stages
          rowBound indexBound pointBound extenderBound τ stage row index point extender ∧
        Js_stack_tau_restricted_formation_certificate_d candidateSet archiveFn stage row index) := by
  obtain_dep ⟨candidates, formed⟩ := js_stack_stage_tau_formed_candidate_graph_l Z
    (rawCandidates := rawCandidates) (candidateSet := candidateSet) (archiveFn := archiveFn)
  have formedUnique {stage row row' index point point' extender extender' : M.Domain}
      (er : Rd_entry_d stage row candidates) (er' : Rd_entry_d stage row' candidates)
      (tag : Rd_triple_d row index point extender) (tag' : Rd_triple_d row' index point' extender') :
      row = row' :=
    uniqueIndex ((formed stage row).mp er).1 ((formed stage row').mp er').1 tag tag'
  obtain_dep ⟨bad, active, selected, badSpec, activeSpec, selectedFn, selectedSpec, _⟩ :=
    js_stack_stage_tau_restricted_choice_table_l Z ordinalIndices formedUnique
  have certificate {stage row index point extender : M.Domain}
      (er : Rd_entry_d stage row candidates) (tag : Rd_triple_d row index point extender) :
      Js_stack_tau_restricted_formation_certificate_d candidateSet archiveFn stage row index := by
    obtain_dep ⟨_, index', _, _, tag', cert⟩ := (formed stage row).mp er
    exact (tag'.unique_l tag).1 ▸ cert
  refine ⟨candidates, active, selected, formed, selectedFn, ?_, ?_⟩
  · intro stage
    constructor
    · intro hstage
      obtain_dep ⟨hs, row, hr, robustRow, er, index, hi, point, hp, extender, he, tag, good⟩ :=
        (activeSpec stage).mp hstage
      exact ⟨row, index, point, extender,
        ⟨hs, hr, robustRow, ((formed stage row).mp er).1, hi, hp, he, tag,
          fun h => good ((badSpec point).mpr ⟨hp, h⟩)⟩,
        certificate er tag⟩
    · rintro ⟨row, index, point, extender, c, cert⟩
      exact (activeSpec stage).mpr ⟨c.stage_mem, row, c.row_bound, c.robust,
        (formed stage row).mpr ⟨c.entry, index, point, extender, c.tag, cert⟩,
        index, c.index_bound, point, c.point_bound, extender, c.extender_bound, c.tag,
        fun h => c.allowed ((badSpec point).mp h).2⟩
  · intro stage row er
    obtain_dep ⟨hs, hr, robustRow, rowEntry, index, hi, point, hp, extender, he, tag, good, minimal⟩ :=
      (selectedSpec stage row).mp er
    refine ⟨index, point, extender, ⟨⟨((activeSpec stage).mp hs).1, hr, robustRow,
      rowEntry, hi, hp, he, tag, fun h => good ((badSpec point).mpr ⟨hp, h⟩)⟩, ?_⟩,
      certificate rowEntry tag⟩
    intro r j p e c earlier
    exact minimal j c.index_bound ⟨earlier, r, c.row_bound, c.robust, c.entry,
      p, c.point_bound, e, c.extender_bound, c.tag, fun h => c.allowed ((badSpec p).mp h).2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
