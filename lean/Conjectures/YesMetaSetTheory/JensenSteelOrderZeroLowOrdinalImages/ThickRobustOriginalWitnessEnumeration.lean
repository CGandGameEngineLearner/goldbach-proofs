import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickRobustStationaryFiniteSupportPattern


/-! # Lemma 4.31, the witness enumerations

The countability of each original witness `Uν` supplies an injection into `ω`.
Reverse the injection on its image and use a member of `Uν` on the remaining
indices. Collection and uniformization put these enumerations on the same stage
domain as the witness graph.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}}

private set_predicate Js_robust_witness_enum_at_d / js_robust_witness_enum_at_m
    (e stage witnesses ω) bound in M :=
  ⟪∃ U, rd_entry0_sat_l(stage, U, witnesses) ∧ fn0_sat_l(ω, U, e) ∧
    (∀ x ∈ U, ∃ i ∈ ω, rd_entry0_sat_l(i, x, e))⟫

section

variable (Z : M.Models ZF)

/-- A witness of size at most `ω` has an enumeration on all of `ω` precisely
when it has a member. -/
theoremₛ js_robust_witness_enum_iff_countable_nonempty_l
    {ω U : M.Domain} (hω : M.IsOmega ω) :
    (∃ z, Fn0_d ω U z ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) z ω U) ↔
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) U ω ∧ ∃ x, M.mem x U := by
  constructor
  · rintro ⟨z, fn, onto⟩
    obtain_dep ⟨inverse, hInverse, _⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal
      Z (kp_pair_l (ZF.modelsKP Z)) (hω.isOrdinal (ZF.modelsKP Z)) (fn0_function_l (ZF.modelsKP Z) fn) onto
    obtain_dep ⟨zero, _, hZero⟩ := hω.1.1
    obtain_dep ⟨x, hx, _⟩ := fn.2.1 zero hZero
    exact ⟨⟨inverse, hInverse⟩, x, hx⟩
  · rintro ⟨⟨f, hf⟩, x, hx⟩
    obtain_dep ⟨z, hz, back⟩ := ZF.injection_retract_l (kp_pair_l (ZF.modelsKP Z)) Z hf (fun _ h => h) hx
    refine ⟨z, fn0_of_function_l (ZF.modelsKP Z) hz, ?_⟩
    intro y hy
    obtain_dep ⟨i, hi, row⟩ := hf.1.2.2 y hy
    exact ⟨i, hi, back y i row⟩

end

section

variable (V : M.Models ZFC)

/-- Produce a single internal graph of enumerations of the original witnesses.
Each enumeration row has the entire original `U` as its range. -/
theoremₛ js_robust_original_witness_enumeration_graph_l
    {ω S witnesses witnessPool : M.Domain}
    (hω : M.IsOmega ω) (hWitnesses : Fn0_d S witnessPool witnesses)
    (hCountable : ∀ stage U, Rd_entry_d stage U witnesses → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) U ω)
    (hNonempty : ∀ stage U, Rd_entry_d stage U witnesses → ∃ x, M.mem x U) :
    ∃ enumPool enums, Fn0_d S enumPool enums ∧
      ∀ stage U z, Rd_entry_d stage U witnesses → Rd_entry_d stage z enums →
        Fn0_d ω U z ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z ω U := by
  let φ : BinarySchema 2 := {code := closedₛ js_robust_witness_enum_at_m}
  let ρ : Env M 2 := ⟨Fin.cases witnesses (fun _ => ω), fun _ => ω⟩
  have sat (stage e : M.Domain) : φ.denote ρ stage e ↔
      Js_robust_witness_enum_at_d e stage witnesses ω := by
    dsimp only [φ]
    exact readₛ js_robust_witness_enum_at_sat_l (ZFC.models_zf_l V).1 ((ρ.push stage).push e)
  have total (stage : M.Domain) (hs : M.mem stage S) : ∃ e, φ.denote ρ stage e := by
    obtain_dep ⟨U, _, hU⟩ := hWitnesses.2.1 stage hs
    obtain_dep ⟨z, hz, onto⟩ := (js_robust_witness_enum_iff_countable_nonempty_l (ZFC.models_zf_l V) hω).mpr
      ⟨hCountable stage U hU, hNonempty stage U hU⟩
    exact ⟨z, (sat stage z).mpr ⟨U, hU, hz, onto⟩⟩
  obtain_dep ⟨enumPool, collect⟩ := ZF.collection_exists_d (ZFC.models_zf_l V) φ ρ S total
  obtain_dep ⟨enums, hEnums, readEnums⟩ :=
    ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V φ ρ (X := S) (Y := enumPool) collect
  refine ⟨enumPool, enums, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hEnums, ?_⟩
  intro stage U z hU hz
  obtain_dep ⟨U', hU', fn, onto⟩ := (sat stage z).mp (readEnums stage z hz)
  have hEq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hWitnesses).1.2 stage U' U hU' hU
  subst U'
  exact ⟨fn, onto⟩

/-- The stationary support pattern can start from countability of the witness
rows. It uses the internally produced witness enumerations. -/
theoremₛ js_robust_stationary_finite_support_pattern_from_countable_witnesses_l
    {ω Ω S₂ witnesses witnessPool cutoffs cutoffPool measureEnums collapses : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS₂ : Oc_stationary_d Ω S₂)
    (powerBound : ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power ω → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power)
    (hWitnesses : Fn0_d S₂ witnessPool witnesses) (hCutoffs : Fn0_d S₂ cutoffPool cutoffs)
    (hCountable : ∀ stage U, Rd_entry_d stage U witnesses → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) U ω)
    (hNonempty : ∀ stage U, Rd_entry_d stage U witnesses → ∃ x, M.mem x U)
    (measureGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) measureEnums) (collapseGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) collapses)
    (measureFn : ∀ stage m, Rd_entry_d stage m measureEnums → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) m)
    (collapseFn : ∀ stage σ, Rd_entry_d stage σ collapses → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) σ) :
    ∃ enumPool supportEnums S₃ pattern, Fn0_d S₂ enumPool supportEnums ∧
      (∀ stage U β e, Rd_entry_d stage U witnesses → Rd_entry_d stage β cutoffs →
        Rd_entry_d stage e supportEnums →
        ∃ family, Fn0_d ω family e ∧ (∀ a, M.mem a family ↔ Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω U β a) ∧
          ∀ a, Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω U β a ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i a e) ∧
      Oc_stationary_d Ω S₃ ∧ M.MemberSubset S₃ S₂ ∧
      ∀ stage, M.mem stage S₃ → ∀ n i e m σ a x Y, M.mem n ω → M.mem i ω →
        Rd_entry_d stage e supportEnums → Rd_entry_d i a e →
        Rd_entry_d stage m measureEnums → Rd_entry_d n x m →
        Rd_entry_d stage σ collapses → Rd_entry_d x Y σ →
        (M.mem a Y ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n i pattern) := by
  obtain_dep ⟨_, enums, hEnums, readEnums⟩ :=
    js_robust_original_witness_enumeration_graph_l V hω hWitnesses hCountable hNonempty
  have hEnumerated (stage U : M.Domain) (hU : Rd_entry_d stage U witnesses) :
      ∃ z, Rd_entry_d stage z enums ∧ Fn0_d ω U z ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z ω U := by
    obtain_dep ⟨z, _, hz⟩ := hEnums.2.1 stage (hWitnesses.bound_l hU).1
    exact ⟨z, hz, readEnums stage U z hU hz⟩
  exact js_robust_stationary_finite_support_pattern_from_witnesses_l V hω hΩ ωΩ hS₂
    powerBound hWitnesses hCutoffs hEnumerated measureGraph collapseGraph measureFn collapseFn

end

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
