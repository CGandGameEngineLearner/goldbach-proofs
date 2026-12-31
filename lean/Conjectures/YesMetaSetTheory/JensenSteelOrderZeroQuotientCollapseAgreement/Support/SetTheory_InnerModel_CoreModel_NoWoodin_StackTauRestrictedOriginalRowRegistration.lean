import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedStageChoiceTable


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The bounded candidate graph is registered row by row in the original tree.
The original rule is used only through its active-step, admissibility,
minimality, and pointwise-completeness interfaces.  In particular, neither
graph equality nor a registration predicate for the selected graph is an
input.  The final clause consumes the proved equivalence in the existing
selected-application cofinality gate. -/
theoremₛ js_stack_stage_tau_original_row_registration_l
    {ω modelTable moveTable ownerTable rowTable stages candidates robust
      rowBound indexBound pointBound extenderBound τ : M.Domain}
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (ordinalIndices : ∀ i, M.mem i indexBound → M.IsOrdinal i)
    (uniqueIndex : ∀ {stage row row' i point point' ext ext' : M.Domain},
      Rd_entry_d stage row candidates → Rd_entry_d stage row' candidates →
      Rd_triple_d row i point ext → Rd_triple_d row' i point' ext' → row = row')
    (originalStage : ∀ {stage row}, Rd_entry_d stage row rowTable →
      M.mem stage stages)
    (originalApplication : ∀ {stage row}, Rd_entry_d stage row rowTable →
      ∃ index, Steel_indexed_application_d ω modelTable moveTable ownerTable
        rowTable stage index)
    (candidateComplete : ∀ {stage row index point extender : M.Domain},
      Rd_entry_d stage row rowTable →
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable
        stage index →
      Rd_triple_d row index point extender →
      ∃ candidateRow,
        Rd_entry_d stage candidateRow candidates ∧
        Rd_triple_d candidateRow index point extender ∧
        M.mem candidateRow rowBound ∧ M.mem candidateRow robust ∧
        M.mem index indexBound ∧ M.mem point pointBound ∧
        M.mem extender extenderBound)
    (candidateAllowed : ∀ {stage row index point extender : M.Domain},
      M.mem stage stages →
      M.mem row rowBound → M.mem row robust →
      Rd_entry_d stage row candidates →
      M.mem index indexBound → M.mem point pointBound →
      M.mem extender extenderBound →
      Rd_triple_d row index point extender →
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable
        stage index ∧
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point)
    (originalUniqueIndex : ∀ {stage row candidateRow index point candidatePoint
        extender candidateExtender : M.Domain},
      Rd_entry_d stage row rowTable →
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable
        stage index →
      Rd_triple_d row index point extender →
      Rd_entry_d stage candidateRow candidates →
      Rd_triple_d candidateRow index candidatePoint candidateExtender →
      M.mem stage stages →
      M.mem candidateRow rowBound → M.mem candidateRow robust →
      M.mem index indexBound → M.mem candidatePoint pointBound →
      M.mem candidateExtender extenderBound →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ candidatePoint →
      row = candidateRow)
    (originalMinimal : ∀ {stage row index point extender
        candidateRow candidateIndex candidatePoint candidateExtender : M.Domain},
      Rd_entry_d stage row rowTable →
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable
        stage index →
      Rd_triple_d row index point extender →
      Rd_entry_d stage candidateRow candidates →
      Rd_triple_d candidateRow candidateIndex candidatePoint candidateExtender →
      M.mem stage stages →
      M.mem candidateRow rowBound → M.mem candidateRow robust →
      M.mem candidateIndex indexBound → M.mem candidatePoint pointBound →
      M.mem candidateExtender extenderBound →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ candidatePoint →
      ¬ M.mem candidateIndex index) :
    ∃ bad active selected,
      (∀ point, M.mem point bad ↔ M.mem point pointBound ∧
        M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point) ∧
      (∀ stage, M.mem stage active ↔ M.mem stage stages ∧
        ∃ row, M.mem row rowBound ∧ M.mem row robust ∧
          Rd_entry_d stage row candidates ∧
          ∃ i, M.mem i indexBound ∧ ∃ point, M.mem point pointBound ∧
            ∃ ext, M.mem ext extenderBound ∧ Rd_triple_d row i point ext ∧
            ¬ M.mem point bad) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) selected active rowBound ∧
      (∀ stage row, Rd_entry_d stage row selected ↔
        M.mem stage active ∧ M.mem row rowBound ∧ M.mem row robust ∧
        Rd_entry_d stage row candidates ∧
        ∃ i, M.mem i indexBound ∧ ∃ point, M.mem point pointBound ∧
          ∃ ext, M.mem ext extenderBound ∧ Rd_triple_d row i point ext ∧
          ¬ M.mem point bad ∧
          ∀ j, M.mem j indexBound →
            ¬ (M.mem j i ∧ ∃ r, M.mem r rowBound ∧ M.mem r robust ∧
              Rd_entry_d stage r candidates ∧ ∃ p, M.mem p pointBound ∧
                ∃ e, M.mem e extenderBound ∧ Rd_triple_d r j p e ∧
                ¬ M.mem p bad)) ∧
      (∀ stage row, Rd_entry_d stage row selected →
        ∃ i point ext, Rd_entry_d stage row candidates ∧
          Rd_triple_d row i point ext ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point) ∧
      (∀ stage row, Rd_entry_d stage row rowTable ↔
        Rd_entry_d stage row selected) ∧
      (∀ {stage row index point extender : M.Domain},
        Rd_entry_d stage row rowTable →
        Rd_triple_d row index point extender →
        ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point) := by
  obtain_dep ⟨bad, active, selected, badSpec, activeSpec, selectedFn,
    selectedSpec, selectedSource⟩ :=
    js_stack_stage_tau_restricted_choice_table_l Z ordinalIndices uniqueIndex
  have actualCandidate {stage row index point extender : M.Domain}
      (hrow : Rd_entry_d stage row rowTable)
      (happlication : Steel_indexed_application_d ω modelTable moveTable
        ownerTable rowTable stage index)
      (htag : Rd_triple_d row index point extender) :
      ∃ candidateRow,
        Rd_entry_d stage candidateRow candidates ∧
        Rd_triple_d candidateRow index point extender ∧
        M.mem candidateRow rowBound ∧ M.mem candidateRow robust ∧
        M.mem index indexBound ∧ M.mem point pointBound ∧
        M.mem extender extenderBound ∧
        candidateRow = row ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := by
    obtain_dep ⟨candidateRow, hcandidate, hcandidateTag, hbound, hrobust,
      hindex, hpoint, hextender⟩ := candidateComplete hrow happlication htag
    obtain_dep ⟨_, hgood⟩ := candidateAllowed (originalStage hrow)
      hbound hrobust hcandidate hindex hpoint hextender hcandidateTag
    have hcandidateRow : candidateRow = row :=
      (originalUniqueIndex hrow happlication htag hcandidate hcandidateTag
        (originalStage hrow) hbound hrobust hindex hpoint hextender hgood).symm
    exact ⟨candidateRow, hcandidate, hcandidateTag, hbound, hrobust, hindex,
      hpoint, hextender, hcandidateRow, hgood⟩
  have registration : ∀ stage row,
      Rd_entry_d stage row rowTable ↔ Rd_entry_d stage row selected := by
    intro stage row
    constructor
    · intro hrow
      obtain_dep ⟨index, happlication⟩ := originalApplication hrow
      have applicationRead := happlication
      obtain_dep ⟨_, _, applicationRow, _, point, _, _, extender, _, _, happlicationRow,
        _, htag, _⟩ := applicationRead
      have sameRow : applicationRow = row :=
        moves.row_function.2 stage applicationRow row happlicationRow hrow
      subst applicationRow
      obtain_dep ⟨candidateRow, hcandidate, hcandidateTag, hcandidateBound,
        hcandidateRobust, hindexBound, hpointBound, hextenderBound,
        hcandidateRow, hgood⟩ := actualCandidate hrow happlication htag
      have hactive : M.mem stage active := (activeSpec stage).mpr
        ⟨originalStage hrow, candidateRow, hcandidateBound, hcandidateRobust,
          hcandidate, index, hindexBound, point, hpointBound, extender,
          hextenderBound, hcandidateTag, by
            intro hbad
            exact hgood ((badSpec point).mp hbad).2⟩
      obtain_dep ⟨selectedRow, _, selectedPair⟩ := selectedFn.2.2 stage hactive
      obtain_dep ⟨pairCode, pairSat, pairMem⟩ := selectedPair
      have hselected : Rd_entry_d stage selectedRow selected :=
        ⟨pairCode, pairSat, pairMem⟩
      obtain_dep ⟨_, hselectedBound, hselectedRobust, hselectedCandidate,
        selectedIndex, hselectedIndexBound, selectedPoint, hselectedPointBound,
        selectedExtender, hselectedExtenderBound, hselectedTag, hselectedNotBad,
        hminimal⟩ := (selectedSpec stage selectedRow).mp hselected
      have hselectedGood : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ selectedPoint := by
        intro hcofinal
        exact hselectedNotBad ((badSpec selectedPoint).mpr
          ⟨hselectedPointBound, hcofinal⟩)
      have hnotEarlier : ¬ M.mem selectedIndex index :=
        originalMinimal hrow happlication htag hselectedCandidate hselectedTag
          (originalStage hrow) hselectedBound hselectedRobust
          hselectedIndexBound hselectedPointBound hselectedExtenderBound
          hselectedGood
      have hnotLater : ¬ M.mem index selectedIndex := by
        intro hbefore
        exact hminimal index hindexBound
          ⟨hbefore, candidateRow, hcandidateBound, hcandidateRobust, hcandidate,
            point, hpointBound, extender, hextenderBound, hcandidateTag, by
              intro hbad
              exact hgood ((badSpec point).mp hbad).2⟩
      have hindexEq : selectedIndex = index := by
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z)
            (ordinalIndices selectedIndex hselectedIndexBound)
            (ordinalIndices index hindexBound) with same | earlier | later
        · exact same
        · exact (hnotEarlier earlier).elim
        · exact (hnotLater later).elim
      subst selectedIndex
      have hcandidateSelected : candidateRow = selectedRow :=
        uniqueIndex hcandidate hselectedCandidate hcandidateTag hselectedTag
      have hselectedRow : selectedRow = row :=
        hcandidateSelected.symm.trans hcandidateRow
      exact hselectedRow ▸ hselected
    · intro hselected
      obtain_dep ⟨hactive, hbound, hrobust, hcandidate, index, hindex,
        point, hpoint, extender, hextender, htag, _, _⟩ :=
        (selectedSpec stage row).mp hselected
      obtain_dep ⟨happlication, hgood⟩ :=
        candidateAllowed ((activeSpec stage).mp hactive).1 hbound hrobust
          hcandidate hindex hpoint hextender htag
      have applicationRead := happlication
      obtain_dep ⟨_, _, actualRow, _, _, _, _, _, _, _, hactualRow,
        _, hactualTag, _⟩ := applicationRead
      have hsameRow : actualRow = row :=
        originalUniqueIndex hactualRow happlication hactualTag hcandidate htag
          ((activeSpec stage).mp hactive).1 hbound hrobust hindex hpoint
          hextender hgood
      exact hsameRow ▸ hactualRow
  refine ⟨bad, active, selected, badSpec, activeSpec, selectedFn, selectedSpec,
    selectedSource, registration, ?_⟩
  intro stage row index point extender hrow htag
  have hselected : Rd_entry_d stage row selected := (registration stage row).mp hrow
  exact js_stack_stage_tau_selected_application_l Z moves selectedSource
    (fun a r h => (registration a r).mpr h) ⟨row, hselected⟩ hrow htag

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
