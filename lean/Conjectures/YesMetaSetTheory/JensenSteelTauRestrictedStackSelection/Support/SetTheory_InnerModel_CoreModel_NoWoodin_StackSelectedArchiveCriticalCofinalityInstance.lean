import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionActiveRowOrigin


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The pending table is indexed by candidate, independently of the original
tree's table of selected rows. -/
theoremₛ js_stack_stage_tau_candidate_selection_l
    {pending robust pointBound candidateRows τ : M.Domain}
    (candidateOrdinals : ∀ i, M.mem i pending → M.IsOrdinal i)
    (candidateTotal : ∀ i, M.mem i pending →
      ∃ row point extender, Rd_entry_d i row candidateRows ∧
        Rd_triple_d row i point extender ∧ M.mem point pointBound) :
    ∃ bad available,
      (∀ point, M.mem point bad ↔ M.mem point pointBound ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point) ∧
      (∀ i, M.mem i available ↔ M.mem i pending ∧ M.mem i robust ∧
        ∃ row point extender, Rd_entry_d i row candidateRows ∧
          Rd_triple_d row i point extender ∧ M.mem point pointBound ∧ ¬ M.mem point bad) ∧
      ((∃ i row point extender, M.mem i available ∧ M.IsOrdinal i ∧
        Rd_entry_d i row candidateRows ∧ Rd_triple_d row i point extender ∧
        ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point ∧
        ∀ j, M.mem j available → ¬ M.mem j i) ∨
      (∀ i, M.mem i pending → ¬ M.mem i robust ∨
        ∃ row point extender, Rd_entry_d i row candidateRows ∧
          Rd_triple_d row i point extender ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point)) := by
  classical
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
  obtainₛ available, spec := ⟪i ∈ pending | i ∈ robust ∧ ∃ row point extender,
    rd_entry0_sat_l(i, row, candidateRows) ∧ Rd_triple_d(row, i, point, extender) ∧
    point ∈ pointBound ∧ ¬ point ∈ bad⟫ via Z
  refine ⟨bad, available, badSpec, spec, ?_⟩
  by_cases nonempty : ∃ i, M.mem i available
  · obtain_dep ⟨i, hi, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
    obtain_dep ⟨hiPending, _, row, point, extender, rowEntry, tag, pointMem, notBad⟩ := (spec i).mp hi
    exact Or.inl ⟨i, row, point, extender, hi, candidateOrdinals i hiPending, rowEntry,
      tag, fun cof => notBad ((badSpec point).mpr ⟨pointMem, cof⟩), minimal⟩
  · refine Or.inr fun i hi => ?_
    by_cases hrobust : M.mem i robust
    · obtain_dep ⟨row, point, extender, rowEntry, tag, pointMem⟩ := candidateTotal i hi
      refine Or.inr ⟨row, point, extender, rowEntry, tag, ?_⟩
      apply Classical.byContradiction
      intro notCof
      have notBad : ¬ M.mem point bad := fun hb => notCof ((badSpec point).mp hb).2
      exact nonempty ⟨i, (spec i).mpr ⟨hi, hrobust, row, point, extender,
        rowEntry, tag, pointMem, notBad⟩⟩
    · exact Or.inl hrobust

/-- When a selected candidate is recorded in the original stage, the stored
critical point is the one tested by the ambient cofinality restriction. -/
theoremₛ js_stack_stage_tau_application_of_recorded_candidate_l
    {ω modelTable moveTable ownerTable rowTable stage index candidateRow
      actualRow point extender actualPoint actualExtender τ : M.Domain}
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (recorded : Rd_entry_d stage candidateRow rowTable)
    (candidateTag : Rd_triple_d candidateRow index point extender)
    (actual : Rd_entry_d stage actualRow rowTable)
    (actualTag : Rd_triple_d actualRow index actualPoint actualExtender)
    (allowed : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point) :
    actualRow = candidateRow ∧ actualPoint = point ∧ actualExtender = extender ∧
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ actualPoint := by
  have rowEq := moves.row_function.2 stage actualRow candidateRow actual recorded
  subst actualRow
  obtain ⟨_, pointEq, extenderEq⟩ := actualTag.unique_l candidateTag
  exact ⟨rfl, pointEq, extenderEq, fun cof => allowed (pointEq ▸ cof)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
