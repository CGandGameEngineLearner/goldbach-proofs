import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSelectedArchiveCriticalCofinalityInstance


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Construct one graph over the stages that have a robust candidate with
allowed critical cofinality. At each stage the candidate index is minimized
inside the corresponding fiber of the bounded candidate relation. -/
theoremₛ js_stack_stage_tau_restricted_choice_table_l
    {stages candidates robust rowBound indexBound pointBound extenderBound τ : M.Domain}
    (ordinalIndices : ∀ i, M.mem i indexBound → M.IsOrdinal i)
    (uniqueIndex : ∀ {stage row row' i point point' ext ext' : M.Domain},
      Rd_entry_d stage row candidates → Rd_entry_d stage row' candidates →
      Rd_triple_d row i point ext → Rd_triple_d row' i point' ext' → row = row') :
    ∃ bad active selected,
      (∀ point, M.mem point bad ↔ M.mem point pointBound ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point) ∧
      (∀ stage, M.mem stage active ↔ M.mem stage stages ∧
        ∃ row, M.mem row rowBound ∧ M.mem row robust ∧ Rd_entry_d stage row candidates ∧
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
                  ∃ e, M.mem e extenderBound ∧ Rd_triple_d r j p e ∧ ¬ M.mem p bad)) ∧
      (∀ stage row, Rd_entry_d stage row selected →
        ∃ i point ext, Rd_entry_d stage row candidates ∧
          Rd_triple_d row i point ext ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point) := by
  let code : Formula 1 2 := Formula.isCofinality kpair_convention_l (.bound 1) .newest
  have closed : code.FreeClosed := by
    dsimp [code]
    apply Formula.isCofinality_freeClosed <;> rfl
  let φ : UnarySchema 1 := { code := closedₛ[closed] code }
  let ρ : Env M 1 := ⟨fun _ => τ, fun _ => τ⟩
  obtain_dep ⟨bad, separated⟩ := ZF.separation_exists_d Z φ ρ pointBound
  have badSpec (point : M.Domain) : M.mem point bad ↔
      M.mem point pointBound ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := by
    have read : φ.denote ρ point ↔ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := by
      apply (UnarySchema.read_open _ _ ρ point).trans
      exact Formula.satisfies_isCofinality_iff (kp_pair_l (ZF.modelsKP Z)) Z.1 (ρ.push point) (.bound 1) .newest
    exact (separated point).trans (and_congr Iff.rfl read)
  obtainₛ active, activeSpec := ⟪stage ∈ stages |
    ∃ row ∈ rowBound, row ∈ robust ∧ rd_entry0_sat_l(stage, row, candidates) ∧
      ∃ i ∈ indexBound, ∃ point ∈ pointBound, ∃ ext ∈ extenderBound,
        Rd_triple_d(row, i, point, ext) ∧ ¬ point ∈ bad⟫ via Z
  obtainₛ selected, selectedFn, selectedSpec :=
    ⟪stage ∈ active ↦ row ∈ rowBound |
      row ∈ rowBound ∧ row ∈ robust ∧ rd_entry0_sat_l(stage, row, candidates) ∧
        ∃ i ∈ indexBound, ∃ point ∈ pointBound, ∃ ext ∈ extenderBound,
          Rd_triple_d(row, i, point, ext) ∧ ¬ point ∈ bad ∧
          (∀ j ∈ indexBound, ¬ (j ∈ i ∧ ∃ r ∈ rowBound,
            r ∈ robust ∧ rd_entry0_sat_l(stage, r, candidates) ∧
              ∃ p ∈ pointBound, ∃ e ∈ extenderBound,
                Rd_triple_d(r, j, p, e) ∧ ¬ p ∈ bad))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro stage hstage
    obtainₛ indices, indicesSpec := ⟪j ∈ indexBound |
      ∃ r ∈ rowBound, r ∈ robust ∧ rd_entry0_sat_l(stage, r, candidates) ∧
        ∃ p ∈ pointBound, ∃ e ∈ extenderBound,
          Rd_triple_d(r, j, p, e) ∧ ¬ p ∈ bad⟫ via Z
    obtain_dep ⟨_, row, rowMem, rowRobust, rowEntry, i, hi, p, hp, e, he, tag, allowed⟩ :=
      (activeSpec stage).mp hstage
    have hsome : ∃ j, M.mem j indices :=
      ⟨i, (indicesSpec i).mpr ⟨hi, row, rowMem, rowRobust, rowEntry, p, hp, e, he, tag, allowed⟩⟩
    obtain_dep ⟨j, hj, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) hsome
    obtain_dep ⟨jBound, r, hr, robustR, entry, point, hpoint, ext, hext, rTag, rAllowed⟩ :=
      (indicesSpec j).mp hj
    refine ⟨r, hr, robustR, entry, j, jBound, point, hpoint, ext, hext, rTag, rAllowed, ?_⟩
    intro k hk h
    exact least k ((indicesSpec k).mpr ⟨hk, h.2⟩) h.1
  case unique =>
    intro stage _ row row' h h'
    obtain_dep ⟨hr, rr, er, i, hi, p, hp, e, he, tag, allowed, minimal⟩ := h
    obtain_dep ⟨hr', rr', er', j, hj, p', hp', e', he', tag', allowed', minimal'⟩ := h'
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ordinalIndices i hi) (ordinalIndices j hj) with
      same | earlier | later
    · subst j
      exact uniqueIndex er er' tag tag'
    · exact (minimal' i hi ⟨earlier, row, hr, rr, er, p, hp, e, he, tag, allowed⟩).elim
    · exact (minimal j hj ⟨later, row', hr', rr', er', p', hp', e', he', tag', allowed'⟩).elim
  refine ⟨bad, active, selected, badSpec, activeSpec, selectedFn, selectedSpec, ?_⟩
  intro stage row entry
  obtain_dep ⟨_, _, _, read, i, _, point, hp, ext, _, tag, good, _⟩ :=
    (selectedSpec stage row).mp entry
  exact ⟨i, point, ext, read, tag, fun cofinal => good ((badSpec point).mpr ⟨hp, cofinal⟩)⟩

/-- An original application inherits the cofinality guard when the row it
records is read from the constructed graph. Registration is the bridge to the
original construction. The stage and the tagged index are independent. -/
theoremₛ js_stack_stage_tau_selected_application_l
    {ω modelTable moveTable ownerTable rowTable candidates selected
      stage index row point extender τ : M.Domain}
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedSource : ∀ stage row, Rd_entry_d stage row selected →
      ∃ i p e, Rd_entry_d stage row candidates ∧
        Rd_triple_d row i p e ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ p)
    (registration : ∀ a r, Rd_entry_d a r selected → Rd_entry_d a r rowTable)
    (selectedEntry : ∃ candidate, Rd_entry_d stage candidate selected)
    (actual : Rd_entry_d stage row rowTable)
    (actualTag : Rd_triple_d row index point extender) :
    ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := by
  obtain_dep ⟨candidate, read⟩ := selectedEntry
  obtain_dep ⟨i, p, e, _, tag, allowed⟩ := selectedSource stage candidate read
  exact (js_stack_stage_tau_application_of_recorded_candidate_l Z moves
    (registration stage candidate read) tag actual
    (by
      have same := moves.row_function.2 stage row candidate actual
        (registration stage candidate read)
      subst candidate
      have indexEq := (actualTag.unique_l tag).1
      simpa only [indexEq] using actualTag) allowed).2.2.2

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
