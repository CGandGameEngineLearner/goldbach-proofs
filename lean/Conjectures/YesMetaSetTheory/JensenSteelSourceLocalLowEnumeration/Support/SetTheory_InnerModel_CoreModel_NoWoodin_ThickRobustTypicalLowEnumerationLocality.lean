import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalDescriptionSourceRows


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- If a source-local functional table extends the actual enumeration, recover
    that enumeration by separation on its source-local domain. -/
theoremₛ js_robust_typical_low_enumeration_of_source_table_l
    {ω source X R low lowEnum table : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (omegaMem : M.mem ω X) (tableMem : M.mem table X)
    (tableFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table)
    (enumeration : Fn0_d ω low lowEnum)
    (extendsRows : ∀ index value, Rd_entry_d index value lowEnum →
      Rd_entry_d index value table) :
    M.mem lowEnum X ∧ ∀ index value, Rd_entry_d index value lowEnum ↔
      M.mem index ω ∧ Rd_entry_d index value table := by
  obtain_dep ⟨bound, boundMem, coordinates⟩ :=
    (theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel).envelope_l tableMem
  let ρ : Env M 1 := ⟨fun _ => table, fun _ => table⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  have sat index value : φ.denote ρ index value ↔ Rd_entry_d index value table :=
    readₛ rd_entry0_sat_l (ZFC.models_zf_l V).1 ..
  obtain_dep ⟨restricted, restrictedMem, relation, spec⟩ :=
    sc_relation_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ (by
      simp only [schema_read, φ]
      exact rd_entry0_delta_l ..) ρ (fun _ => tableMem) omegaMem boundMem
  have exactRows index value : Rd_entry_d index value lowEnum ↔
      M.mem index ω ∧ Rd_entry_d index value table := by
    constructor
    · intro entry
      exact ⟨(enumeration.bound_l entry).1, extendsRows index value entry⟩
    · rintro ⟨indexMem, entry⟩
      obtain_dep ⟨original, _, originalEntry⟩ := enumeration.2.1 index indexMem
      have eq : original = value := tableFunction.2 index original value
        (extendsRows index original originalEntry) entry
      exact eq ▸ originalEntry
  have same : lowEnum = restricted :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) enumeration).1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 relation (fun index value => by
      constructor
      · intro entry
        have row := (exactRows index value).mp entry
        exact (spec index value).mpr ⟨row.1, (coordinates index value row.2).2,
          (sat index value).mpr row.2⟩
      · intro entry
        obtain ⟨indexMem, _, readback⟩ := (spec index value).mp entry
        exact (exactRows index value).mpr ⟨indexMem, (sat index value).mp readback⟩)
  exact ⟨same.symm ▸ restrictedMem, exactRows⟩

/-- End-to-end local consumer for the actual selected pair.  The actual low enumerations of the selected pair are recovered by separation
from source-local functional tables, using their exact represented rows. -/
theoremₛ js_robust_typical_actual_collapse_description_source_rows_of_source_tables_l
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
    (lowEnumGraph : ∀ stage, M.mem stage S₄ → M.Domain)
    (lowEnumGraphMem : ∀ stage hstage, M.mem (lowEnumGraph stage hstage) X)
    (omegaMem : M.mem ω X)
    (lowEnumTableFunction : ∀ stage hstage,
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (lowEnumGraph stage hstage))
    (lowEnumTableExtends : ∀ stage hstage index value,
      Rd_entry_d index value (collapseData stage hstage).description.lowEnum →
      Rd_entry_d index value (lowEnumGraph stage hstage))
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
      (∀ index value, Rd_entry_d index value pair.earlier.lowEnum ↔
        M.mem index ω ∧ Rd_entry_d index value (lowEnumGraph ξ hξ)) ∧
      (∀ index value, Rd_entry_d index value pair.later.lowEnum ↔
        M.mem index ω ∧ Rd_entry_d index value (lowEnumGraph ν hν)) ∧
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
  have hlowData (stage : M.Domain) (hstage : M.mem stage S₄) :=
    js_robust_typical_low_enumeration_of_source_table_l V hω hX sourceModel theory
      omegaMem (lowEnumGraphMem stage hstage) (lowEnumTableFunction stage hstage)
      (collapseData stage hstage).description.lowEnumFn (lowEnumTableExtends stage hstage)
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
    exact (hlowData ξ hξ).1
  have hlLowX : M.mem pair.later.lowEnum X := by
    rw [hlater]
    exact (hlowData ν hν).1
  have heLowRead : ∀ index value, Rd_entry_d index value pair.earlier.lowEnum ↔
      M.mem index ω ∧ Rd_entry_d index value (lowEnumGraph ξ hξ) := by
    rw [hearlier]
    exact (hlowData ξ hξ).2
  have hlLowRead : ∀ index value, Rd_entry_d index value pair.later.lowEnum ↔
      M.mem index ω ∧ Rd_entry_d index value (lowEnumGraph ν hν) := by
    rw [hlater]
    exact (hlowData ν hν).2
  obtain_dep ⟨targetPool, targets, lowEnumPool, lowEnums,
    htargetPoolX, htargetsX, hlowEnumPoolX, hlowEnumsX, rows,
    heTarget, hlTarget, heLow, hlLow, htargetRead, hlowRead⟩ :=
    js_robust_typical_description_source_rows_in_source_l V hω hX sourceModel theory
      pair hS₄X heTargetX hlTargetX heLowX hlLowX
  exact ⟨ξ, ν, hξ, hν, pair, targetPool, targets, lowEnumPool, lowEnums, rows,
    hearlier, hlater, heLowRead, hlLowRead,
    htargetPoolX, htargetsX, hlowEnumPoolX, hlowEnumsX,
    heTarget, hlTarget, heLow, hlLow, htargetRead, hlowRead⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
