import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedOriginalRowRegistration


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A bounded robust candidate whose critical point passes the same external
`τ`-cofinality filter used by the restricted construction.  This is the
candidate-side relation minimized by the stage choice table. -/
structure Js_stack_tau_restricted_allowed_candidate_d
    (candidates robust stages rowBound indexBound pointBound extenderBound τ
      stage row index point extender : M.Domain) : Prop where
  stage_mem : M.mem stage stages
  row_bound : M.mem row rowBound
  robust : M.mem row robust
  entry : Rd_entry_d stage row candidates
  index_bound : M.mem index indexBound
  point_bound : M.mem point pointBound
  extender_bound : M.mem extender extenderBound
  tag : Rd_triple_d row index point extender
  allowed : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point

/-- The actual active-step criterion.  In addition to passing the candidate
filter, the same stage and completed index carry a native indexed application
in the original move table. -/
structure Js_stack_tau_restricted_active_admissible_d
    (ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ
      stage row index point extender : M.Domain) : Prop where
  candidate : Js_stack_tau_restricted_allowed_candidate_d Z
    candidates robust stages rowBound indexBound pointBound extenderBound τ
    stage row index point extender
  row_entry : Rd_entry_d stage row rowTable
  application : Steel_indexed_application_d ω modelTable moveTable ownerTable
    rowTable stage index

/-- The first allowed candidate at a stage: its own active admissibility is
recorded separately when an actual original step is available, while `first`
says that no allowed candidate has a smaller completed index. -/
structure Js_stack_tau_restricted_first_adoption_d
    (candidates robust stages rowBound indexBound pointBound extenderBound τ
      stage row index point extender : M.Domain) : Prop where
  candidate : Js_stack_tau_restricted_allowed_candidate_d Z
    candidates robust stages rowBound indexBound pointBound extenderBound τ
    stage row index point extender
  first : ∀ {otherRow otherIndex otherPoint otherExtender : M.Domain},
    Js_stack_tau_restricted_allowed_candidate_d Z
      candidates robust stages rowBound indexBound pointBound extenderBound τ
      stage otherRow otherIndex otherPoint otherExtender →
    ¬ M.mem otherIndex index

/-- A candidate with precisely the original application's three coordinates
is the actual registered row.  The registration follows from the two
Kuratowski pair codes, so the original row need not occur in the candidate
pool as a separately assumed witness. -/
theoremₛ js_stack_active_admissible_of_application_l
    {ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ
      stage row index point extender : M.Domain}
    (application : Steel_indexed_application_d ω modelTable moveTable ownerTable
      rowTable stage index)
    (candidate : Js_stack_tau_restricted_allowed_candidate_d Z
      candidates robust stages rowBound indexBound pointBound extenderBound τ
      stage row index point extender) :
    (∃ actualRow, Rd_entry_d stage actualRow rowTable ∧
      Rd_triple_d actualRow index point extender) →
    Js_stack_tau_restricted_active_admissible_d Z
      ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ stage row index point extender := by
  rintro ⟨actualRow, entry, tag⟩
  obtain_dep ⟨p, hp, hr⟩ := candidate.tag
  obtain_dep ⟨q, hq, ha⟩ := tag
  have samePair := kpair_unique_l M Z.1 hp hq
  subst q
  have sameRow := kpair_unique_l M Z.1 hr ha
  exact ⟨candidate, sameRow.symm ▸ entry, application⟩

include Z in
theoremₛ Js_stack_tau_restricted_active_admissible_d.index_ordinal_l
    {ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ
      stage row index point extender : M.Domain}
    (actual : Js_stack_tau_restricted_active_admissible_d Z
      ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ stage row index point extender) :
    M.IsOrdinal index := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ :=
    actual.application
  exact ordinal

include Z in
/-- Construct the least allowed candidate at an actual active stage.  The
conclusion supplies the candidate-side `not later` premise used when the
minimal candidate is compared with the row registered by the original step. -/
theoremₛ js_stack_stage_tau_minimal_first_adoption_l
    {ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ
      stage originalRow originalIndex originalPoint originalExtender : M.Domain}
    (ordinalIndices : ∀ i, M.mem i indexBound → M.IsOrdinal i)
    (uniqueIndex : ∀ {stage row row' i point point' ext ext' : M.Domain},
      Rd_entry_d stage row candidates → Rd_entry_d stage row' candidates →
      Rd_triple_d row i point ext → Rd_triple_d row' i point' ext' → row = row')
    (original : Js_stack_tau_restricted_active_admissible_d Z
      ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ
      stage originalRow originalIndex originalPoint originalExtender) :
    ∃ selected selectedRow selectedIndex selectedPoint selectedExtender,
      Rd_entry_d stage selectedRow selected ∧
      Js_stack_tau_restricted_first_adoption_d Z
        candidates robust stages rowBound indexBound pointBound extenderBound τ
        stage selectedRow selectedIndex selectedPoint selectedExtender ∧
      ¬ M.mem originalIndex selectedIndex ∧ M.IsOrdinal originalIndex := by
  obtain_dep ⟨bad, active, selected, badSpec, activeSpec, selectedFn,
    selectedSpec, _selectedSource⟩ :=
    js_stack_stage_tau_restricted_choice_table_l Z ordinalIndices uniqueIndex
  have hactive : M.mem stage active := (activeSpec stage).mpr
    ⟨original.candidate.stage_mem, originalRow, original.candidate.row_bound,
      original.candidate.robust, original.candidate.entry, originalIndex,
      original.candidate.index_bound, originalPoint, original.candidate.point_bound,
      originalExtender, original.candidate.extender_bound, original.candidate.tag, by
        intro hbad
        exact original.candidate.allowed ((badSpec originalPoint).mp hbad).2⟩
  obtain_dep ⟨selectedRow, _, selectedPair⟩ := selectedFn.2.2 stage hactive
  obtain_dep ⟨pairCode, pairSat, pairMem⟩ := selectedPair
  have selectedEntry : Rd_entry_d stage selectedRow selected :=
    ⟨pairCode, pairSat, pairMem⟩
  obtain_dep ⟨_, hbound, hrobust, hentry, selectedIndex, hindex, selectedPoint,
    hpoint, selectedExtender, hextender, selectedTag, hnotBad, hminimal⟩ :=
    (selectedSpec stage selectedRow).mp selectedEntry
  have selectedAllowed : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ selectedPoint := by
    intro hcofinal
    exact hnotBad ((badSpec selectedPoint).mpr ⟨hpoint, hcofinal⟩)
  let selectedCandidate : Js_stack_tau_restricted_allowed_candidate_d Z
      candidates robust stages rowBound indexBound pointBound extenderBound τ
      stage selectedRow selectedIndex selectedPoint selectedExtender :=
    { stage_mem := ((activeSpec stage).mp hactive).1
      row_bound := hbound
      robust := hrobust
      entry := hentry
      index_bound := hindex
      point_bound := hpoint
      extender_bound := hextender
      tag := selectedTag
      allowed := selectedAllowed }
  let selectedFirst : Js_stack_tau_restricted_first_adoption_d Z
      candidates robust stages rowBound indexBound pointBound extenderBound τ
      stage selectedRow selectedIndex selectedPoint selectedExtender :=
    { candidate := selectedCandidate
      first := by
        intro otherRow otherIndex otherPoint otherExtender other hbefore
        exact hminimal otherIndex other.index_bound
          ⟨hbefore, otherRow, other.row_bound, other.robust, other.entry,
            otherPoint, other.point_bound, otherExtender, other.extender_bound,
            other.tag, by
              intro hbad
              exact other.allowed ((badSpec otherPoint).mp hbad).2⟩ }
  exact ⟨selected, selectedRow, selectedIndex, selectedPoint, selectedExtender,
    selectedEntry, selectedFirst, selectedFirst.first original.candidate,
    Js_stack_tau_restricted_active_admissible_d.index_ordinal_l Z original⟩

include Z in
/-- Consume the first-adoption producer in the index comparison performed by
the original-row registration proof.  `originalNoEarlier` is precisely the
remaining first-adoption rule of the maximal construction: the original row
has no earlier robust bounded candidate passing the same `τ` filter. -/
theoremₛ js_stack_stage_tau_first_adoption_index_eq_original_l
    {ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ
      stage originalRow originalIndex originalPoint originalExtender : M.Domain}
    (ordinalIndices : ∀ i, M.mem i indexBound → M.IsOrdinal i)
    (uniqueIndex : ∀ {stage row row' i point point' ext ext' : M.Domain},
      Rd_entry_d stage row candidates → Rd_entry_d stage row' candidates →
      Rd_triple_d row i point ext → Rd_triple_d row' i point' ext' → row = row')
    (original : Js_stack_tau_restricted_active_admissible_d Z
      ω modelTable moveTable ownerTable rowTable candidates robust stages
      rowBound indexBound pointBound extenderBound τ
      stage originalRow originalIndex originalPoint originalExtender)
    (originalNoEarlier : ∀ {candidateRow candidateIndex candidatePoint
        candidateExtender : M.Domain},
      Js_stack_tau_restricted_allowed_candidate_d Z
        candidates robust stages rowBound indexBound pointBound extenderBound τ
        stage candidateRow candidateIndex candidatePoint candidateExtender →
      ¬ M.mem candidateIndex originalIndex) :
    ∃ selected selectedRow selectedIndex selectedPoint selectedExtender,
      Rd_entry_d stage selectedRow selected ∧
      Js_stack_tau_restricted_first_adoption_d Z
        candidates robust stages rowBound indexBound pointBound extenderBound τ
        stage selectedRow selectedIndex selectedPoint selectedExtender ∧
      selectedIndex = originalIndex ∧
      selectedRow = originalRow ∧ Rd_entry_d stage selectedRow rowTable := by
  obtain_dep ⟨selected, selectedRow, selectedIndex, selectedPoint, selectedExtender,
    selectedEntry, selectedFirst, hnotLater, originalOrdinal⟩ :=
    js_stack_stage_tau_minimal_first_adoption_l Z ordinalIndices uniqueIndex original
  have selectedOrdinal : M.IsOrdinal selectedIndex :=
    ordinalIndices selectedIndex selectedFirst.candidate.index_bound
  have hnotEarlier : ¬ M.mem selectedIndex originalIndex :=
    originalNoEarlier selectedFirst.candidate
  have indexEq : selectedIndex = originalIndex := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) selectedOrdinal originalOrdinal with
      same | earlier | later
    · exact same
    · exact (hnotEarlier earlier).elim
    · exact (hnotLater later).elim
  subst selectedIndex
  have sameRow : selectedRow = originalRow :=
    uniqueIndex selectedFirst.candidate.entry original.candidate.entry
      selectedFirst.candidate.tag original.candidate.tag
  exact ⟨selected, selectedRow, originalIndex, selectedPoint, selectedExtender,
    selectedEntry, selectedFirst, rfl, sameRow, sameRow.symm ▸ original.row_entry⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
