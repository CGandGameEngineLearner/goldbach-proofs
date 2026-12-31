import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalActualCollapseReflection


/-!
# Lemma 4.31: source rows from actual collapse descriptions

The actual-collapse selector already returns two concrete canonical
descriptions.  This module turns their target and low-enumeration values into
one source-internal table each.  The tables are constructed by bounded
source uniformization: the later selected stage is the exceptional row and every other
stage receives the earlier selected value.  The graph characterization is
exact, so both selected stages are read back without changing the canonical
matrices, the common ordinal parameter, or any downstream disagreement field.

This is a local two-stage row producer.  It does not identify the resulting
table with the paper's global canonical table on all of `S₄`.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- The two selected stages of a canonical output pair are distinct.  If they
coincided, `earlierBelow` and `laterStage` would give `ν ∈ ν`. -/
theoremₛ js_robust_typical_canonical_output_stage_ne_l
    {ω source X R u C S T₀ D₀ K T term J Γ S₄ ν : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel) :
    pair.earlier.stage ≠ pair.later.stage := by
  intro hstage
  have hself : M.mem ν ν := by
    have h := pair.earlierBelow
    rwa [hstage, pair.laterStage] at h
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν hself

private noncomputable def js_robust_typical_description_two_stage_row_m {N : Nat}
    (laterStage earlierValue laterValue stage value : Term N) : Formula 1 N :=
  .disj
    (.conj (Formula.extensionalEq stage laterStage)
      (Formula.extensionalEq value laterValue))
    (.conj (.neg (Formula.extensionalEq stage laterStage))
      (Formula.extensionalEq value earlierValue))

private theorem js_robust_typical_description_two_stage_row_m_delta0_l {N : Nat}
    (laterStage earlierValue laterValue stage value : Term N) :
    (js_robust_typical_description_two_stage_row_m laterStage earlierValue
      laterValue stage value).IsDelta0 := by
  unfold js_robust_typical_description_two_stage_row_m
  exact .disj (.conj (.atom ..) (.atom ..))
    (.conj (.neg (.atom ..)) (.atom ..))

private noncomputable def js_robust_typical_description_two_stage_row_env
    (laterStage earlierValue laterValue : M.Domain) : Env M 3 :=
  ⟨Fin.cases laterStage (Fin.cases earlierValue (fun _ => laterValue)),
    fun _ => laterStage⟩

private noncomputable def js_robust_typical_description_two_stage_row_schema :
    BinarySchema 3 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_description_two_stage_row_m,
      Definitional.Formula.FreeClosed]]
    (js_robust_typical_description_two_stage_row_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)

private theorem js_robust_typical_description_two_stage_row_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_description_two_stage_row_schema.code.erase := by
  unfold js_robust_typical_description_two_stage_row_schema
  exact deltaₛ js_robust_typical_description_two_stage_row_m_delta0_l ..

private theoremₛ js_robust_typical_description_two_stage_row_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 3) (stage value : M.Domain) :
    js_robust_typical_description_two_stage_row_schema.denote ρ stage value ↔
      ((stage = ρ.bound 0 ∧ value = ρ.bound 2) ∨
        (stage ≠ ρ.bound 0 ∧ value = ρ.bound 1)) := by
  apply (BinarySchema.read_open _ _ ρ stage value).trans
  simp only [js_robust_typical_description_two_stage_row_m,
    Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- Source-internal version of the two-stage table.  The membership
hypotheses are exactly the bounds needed by source uniformization; the graph
readback is exact rather than merely one-way. -/
theoremₛ js_robust_typical_description_two_stage_source_table_l
    (V : M.Models ZFC)
    {ω c X R S₄ earlierStage laterStage earlierValue laterValue pool : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄ : M.mem S₄ X) (hpool : M.mem pool X)
    (hearlierStage : M.mem earlierStage S₄)
    (hlaterStage : M.mem laterStage S₄)
    (hstageNe : earlierStage ≠ laterStage)
    (hearlierValue : M.mem earlierValue pool)
    (hlaterValue : M.mem laterValue pool)
    (hearlierValueX : M.mem earlierValue X)
    (hlaterValueX : M.mem laterValue X) :
    ∃ table, M.mem table X ∧ Fn0_d S₄ pool table ∧
      Rd_entry_d earlierStage earlierValue table ∧
      Rd_entry_d laterStage laterValue table ∧
      ∀ stage value, Rd_entry_d stage value table ↔
        M.mem stage S₄ ∧
          ((stage = laterStage ∧ value = laterValue) ∨
            (stage ≠ laterStage ∧ value = earlierValue)) := by
  let ρ := js_robust_typical_description_two_stage_row_env
    laterStage earlierValue laterValue
  let φ := js_robust_typical_description_two_stage_row_schema
  have hlaterStageX : M.mem laterStage X := hX S₄ hS₄ laterStage hlaterStage
  have hρ : ∀ index, M.mem (ρ.bound index) X := by
    intro index
    exact Fin.cases (motive := fun i => M.mem (ρ.bound i) X) hlaterStageX
      (fun i => Fin.cases (motive := fun j => M.mem (ρ.bound j.succ) X)
        hearlierValueX (fun _ => hlaterValueX) i) index
  have hsat (stage value : M.Domain) : φ.denote ρ stage value ↔
      ((stage = laterStage ∧ value = laterValue) ∨
        (stage ≠ laterStage ∧ value = earlierValue)) := by
    exact js_robust_typical_description_two_stage_row_schema_sat_l (ZFC.models_zf_l V) ρ stage value
  obtain_dep ⟨table, htableX, htableFn, hrows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      js_robust_typical_description_two_stage_row_schema_delta0_l ρ hρ hS₄ hpool
      (fun stage hstage => by
        by_cases hstageEq : stage = laterStage
        · exact ⟨laterValue, hlaterValue,
            (hsat stage laterValue).mpr (Or.inl ⟨hstageEq, rfl⟩)⟩
        · exact ⟨earlierValue, hearlierValue,
            (hsat stage earlierValue).mpr (Or.inr ⟨hstageEq, rfl⟩)⟩)
  have hread : ∀ stage value, Rd_entry_d stage value table ↔
      M.mem stage S₄ ∧
        ((stage = laterStage ∧ value = laterValue) ∨
          (stage ≠ laterStage ∧ value = earlierValue)) := by
    intro stage value
    constructor
    · intro hrow
      exact ⟨(htableFn.bound_l hrow).1, (hsat stage value).mp (hrows stage value hrow)⟩
    · rintro ⟨hstage, hrel⟩
      obtain_dep ⟨value', _, hrow'⟩ := htableFn.2.1 stage hstage
      have hrel' := (hsat stage value').mp (hrows stage value' hrow')
      have heq : value' = value := by
        rcases hrel' with ⟨hstage', hvalue'⟩ | ⟨hne', hvalue'⟩ <;>
          rcases hrel with ⟨hstageEq, hvalue⟩ | ⟨hne, hvalue⟩
        · exact hvalue'.trans hvalue.symm
        · exact (hne hstage').elim
        · exact (hne' hstageEq).elim
        · exact hvalue'.trans hvalue.symm
      exact heq ▸ hrow'
  have hearlier : Rd_entry_d earlierStage earlierValue table :=
    (hread earlierStage earlierValue).mpr
      ⟨hearlierStage, Or.inr ⟨hstageNe, rfl⟩⟩
  have hlater : Rd_entry_d laterStage laterValue table :=
    (hread laterStage laterValue).mpr
      ⟨hlaterStage, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨table, htableX, htableFn, hearlier, hlater, hread⟩

/-- Fully source-internal assembly.  The four value-membership hypotheses are
the precise facts absent from the current actual-description interface; once
they are supplied, source algebra builds the pools and source uniformization
returns both tables as elements of `X`. -/
theoremₛ js_robust_typical_description_source_rows_in_source_l
    {ω source X R u C S T₀ D₀ K T term J Γ S₄ ν : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1)
    (hS₄ : M.mem S₄ X)
    (hearlierTargetX : M.mem pair.earlier.sigmaImage X)
    (hlaterTargetX : M.mem pair.later.sigmaImage X)
    (hearlierLowX : M.mem pair.earlier.lowEnum X)
    (hlaterLowX : M.mem pair.later.lowEnum X) :
    ∃ (targetPool targets lowEnumPool lowEnums : M.Domain),
      M.mem targetPool X ∧ M.mem targets X ∧
      M.mem lowEnumPool X ∧ M.mem lowEnums X ∧
      ∃ _rows : Js_robust_typical_source_bound_pair_rows_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν
        targetPool targets lowEnumPool lowEnums sourceModel.1 pair,
        Rd_entry_d pair.earlier.stage pair.earlier.sigmaImage targets ∧
        Rd_entry_d pair.later.stage pair.later.sigmaImage targets ∧
        Rd_entry_d pair.earlier.stage pair.earlier.lowEnum lowEnums ∧
        Rd_entry_d pair.later.stage pair.later.lowEnum lowEnums ∧
        (∀ stage target, Rd_entry_d stage target targets ↔
          M.mem stage S₄ ∧
            ((stage = pair.later.stage ∧ target = pair.later.sigmaImage) ∨
              (stage ≠ pair.later.stage ∧ target = pair.earlier.sigmaImage))) ∧
        (∀ stage lowEnum, Rd_entry_d stage lowEnum lowEnums ↔
          M.mem stage S₄ ∧
            ((stage = pair.later.stage ∧ lowEnum = pair.later.lowEnum) ∨
              (stage ≠ pair.later.stage ∧ lowEnum = pair.earlier.lowEnum))) := by
  have hstageNe := js_robust_typical_canonical_output_stage_ne_l V pair
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨targetPool, htargetPoolX, htargetPair⟩ :=
    algebra.pair pair.earlier.sigmaImage pair.later.sigmaImage
      hearlierTargetX hlaterTargetX
  have heTargetPool : M.mem pair.earlier.sigmaImage targetPool :=
    (htargetPair pair.earlier.sigmaImage).mpr (Or.inl rfl)
  have hlTargetPool : M.mem pair.later.sigmaImage targetPool :=
    (htargetPair pair.later.sigmaImage).mpr (Or.inr rfl)
  obtain_dep ⟨targets, htargetsX, htargetsFn, heTarget, hlTarget, htargetRead⟩ :=
    js_robust_typical_description_two_stage_source_table_l V hω hX sourceModel theory
      hS₄ htargetPoolX pair.earlierS₄ pair.laterS₄ hstageNe
      heTargetPool hlTargetPool hearlierTargetX hlaterTargetX
  obtain_dep ⟨lowEnumPool, hlowEnumPoolX, hlowPair⟩ :=
    algebra.pair pair.earlier.lowEnum pair.later.lowEnum hearlierLowX hlaterLowX
  have heLowPool : M.mem pair.earlier.lowEnum lowEnumPool :=
    (hlowPair pair.earlier.lowEnum).mpr (Or.inl rfl)
  have hlLowPool : M.mem pair.later.lowEnum lowEnumPool :=
    (hlowPair pair.later.lowEnum).mpr (Or.inr rfl)
  obtain_dep ⟨lowEnums, hlowEnumsX, hlowEnumsFn, heLow, hlLow, hlowRead⟩ :=
    js_robust_typical_description_two_stage_source_table_l V hω hX sourceModel theory
      hS₄ hlowEnumPoolX pair.earlierS₄ pair.laterS₄ hstageNe
      heLowPool hlLowPool hearlierLowX hlaterLowX
  let rows : Js_robust_typical_source_bound_pair_rows_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν
      targetPool targets lowEnumPool lowEnums sourceModel.1 pair := {
    targetsFn := htargetsFn
    lowEnumsFn := hlowEnumsFn
    earlierTarget := pair.earlier.sigmaImage
    laterTarget := pair.later.sigmaImage
    earlierLowEnum := pair.earlier.lowEnum
    laterLowEnum := pair.later.lowEnum
    earlierTargetRow := heTarget
    laterTargetRow := hlTarget
    earlierLowEnumRow := heLow
    laterLowEnumRow := hlLow
    earlierTargetReadback := heTarget
    laterTargetReadback := hlTarget
    earlierLowEnumReadback := heLow
    laterLowEnumReadback := hlLow }
  exact ⟨targetPool, targets, lowEnumPool, lowEnums,
    htargetPoolX, htargetsX, hlowEnumPoolX, hlowEnumsX, rows,
    heTarget, hlTarget, heLow, hlLow, htargetRead, hlowRead⟩

/-- End-to-end source-internal local consumer.  The two membership families
are the upstream facts needed to place the selected concrete values in `X`;
they are not inferred from the current actual-description signature. -/
theoremₛ js_robust_typical_actual_collapse_description_source_rows_in_source_l
    {ω Ω S₄ Γ source X R u C S T₀ D₀ K T term J alpha : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hS₄ : Oc_stationary_d Ω S₄)
    (hS₄X : M.mem S₄ X)
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel.1)
    (targetMem : ∀ stage hstage,
      M.mem (collapseData stage hstage).description.sigmaImage X)
    (lowEnumMem : ∀ stage hstage,
      M.mem (collapseData stage hstage).description.lowEnum X)
    (stageAlpha : ∀ stage hstage,
      (collapseData stage hstage).description.alpha = alpha)
    (gammaTransitive : M.TransitiveSet Γ)
    (carrierMem : ∀ stage hstage,
      M.mem (collapseData stage hstage).description.parameterCarrier Γ)
    (carrierNested : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (_hξν : M.mem ξ ν),
      M.MemberSubset (collapseData ν hν).description.parameterCarrier
        (collapseData ξ hξ).description.parameterCarrier) :
    ∃ (ξ ν : M.Domain) (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1)
      (targetPool targets lowEnumPool lowEnums : M.Domain)
      (_rows : Js_robust_typical_source_bound_pair_rows_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν
        targetPool targets lowEnumPool lowEnums sourceModel.1 pair),
      pair.earlier = (collapseData ξ hξ).description ∧
      pair.later = (collapseData ν hν).description ∧
      M.mem targetPool X ∧ M.mem targets X ∧
      M.mem lowEnumPool X ∧ M.mem lowEnums X ∧
      Rd_entry_d pair.earlier.stage pair.earlier.sigmaImage targets ∧
      Rd_entry_d pair.later.stage pair.later.sigmaImage targets ∧
      Rd_entry_d pair.earlier.stage pair.earlier.lowEnum lowEnums ∧
      Rd_entry_d pair.later.stage pair.later.lowEnum lowEnums ∧
      (∀ stage target, Rd_entry_d stage target targets ↔
        M.mem stage S₄ ∧
          ((stage = pair.later.stage ∧ target = pair.later.sigmaImage) ∨
            (stage ≠ pair.later.stage ∧ target = pair.earlier.sigmaImage))) ∧
      (∀ stage lowEnum, Rd_entry_d stage lowEnum lowEnums ↔
        M.mem stage S₄ ∧
          ((stage = pair.later.stage ∧ lowEnum = pair.later.lowEnum) ∨
            (stage ≠ pair.later.stage ∧ lowEnum = pair.earlier.lowEnum))) := by
  obtain_dep ⟨ξ, ν, hξ, hν, pair, hearlier, hlater, _, _⟩ :=
    js_robust_typical_actual_collapse_readback_pair_l V hΩ hS₄
      successor bound collapseData stageAlpha gammaTransitive carrierMem carrierNested
  have heTargetX : M.mem pair.earlier.sigmaImage X := by
    rw [hearlier]
    exact targetMem ξ hξ
  have hlTargetX : M.mem pair.later.sigmaImage X := by
    rw [hlater]
    exact targetMem ν hν
  have heLowX : M.mem pair.earlier.lowEnum X := by
    rw [hearlier]
    exact lowEnumMem ξ hξ
  have hlLowX : M.mem pair.later.lowEnum X := by
    rw [hlater]
    exact lowEnumMem ν hν
  obtain_dep ⟨targetPool, targets, lowEnumPool, lowEnums,
    htargetPoolX, htargetsX, hlowEnumPoolX, hlowEnumsX, rows,
    heTarget, hlTarget, heLow, hlLow, htargetRead, hlowRead⟩ :=
    js_robust_typical_description_source_rows_in_source_l V hω hX sourceModel theory
      pair hS₄X heTargetX hlTargetX heLowX hlLowX
  exact ⟨ξ, ν, hξ, hν, pair, targetPool, targets, lowEnumPool, lowEnums, rows,
    hearlier, hlater, htargetPoolX, htargetsX, hlowEnumPoolX, hlowEnumsX,
    heTarget, hlTarget, heLow, hlLow, htargetRead, hlowRead⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
