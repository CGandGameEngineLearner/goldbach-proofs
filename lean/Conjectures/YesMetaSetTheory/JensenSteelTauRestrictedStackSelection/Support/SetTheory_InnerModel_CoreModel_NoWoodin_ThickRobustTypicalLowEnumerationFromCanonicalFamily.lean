import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalDescriptionSourceRows


/-!
# Lemma 4.31: low enumerations from source-owned canonical codes

The actual canonical description records an `ω`-indexed low enumeration, but its
graph is not currently known to belong to the source.  This module replaces that
missing membership fact by a numbered source code: a source-owned table of codes
and a source-owned decoder.  Bounded source uniformization produces the value
table, and code soundness and completeness identify it with the enumeration in
the selected canonical description.

The final consumer is deliberately restricted to the actual selected pair.  It
does not produce the paper's global canonical family or assert source locality
of low-enumeration graphs at every stage.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- A numbered, source-owned presentation of the low enumeration in one actual
canonical description.  The code table and decoder are elements of the source;
the low-enumeration graph itself is not assumed to be one.  `sound` and
`complete` are semantics of those codes, not an assumed extension by a second
low-enumeration graph. -/
structure Js_robust_typical_numbered_low_enumeration_source_code_d
    (ω source X R u C S T₀ D₀ K T term J : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (desc : Js_robust_typical_canonical_description_data_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel) : Type u where
  codePool : M.Domain
  codePoolMem : M.mem codePool X
  codes : M.Domain
  codesMem : M.mem codes X
  codeFn : Fn0_d ω codePool codes
  valuePool : M.Domain
  valuePoolMem : M.mem valuePool X
  decoder : M.Domain
  decoderMem : M.mem decoder X
  decodeFn : Fn0_d codePool valuePool decoder
  sound : ∀ index code value,
    Rd_entry_d index code codes → Rd_entry_d code value decoder →
    Rd_entry_d index value desc.lowEnum
  complete : ∀ index value,
    Rd_entry_d index value desc.lowEnum →
    ∃ code, Rd_entry_d index code codes ∧ Rd_entry_d code value decoder

private noncomputable def js_robust_typical_numbered_low_enumeration_row_m {N : Nat}
    (codePool codes decoder index value : Term N) : Formula 1 N :=
  .existsMem codePool
    (.conj
      (rd_entry0_m index.weaken .newest codes.weaken)
      (rd_entry0_m .newest value.weaken decoder.weaken))

private theorem js_robust_typical_numbered_low_enumeration_row_m_delta0_l {N : Nat}
    (codePool codes decoder index value : Term N) :
    (js_robust_typical_numbered_low_enumeration_row_m codePool codes decoder
      index value).IsDelta0 := by
  unfold js_robust_typical_numbered_low_enumeration_row_m
  exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

private noncomputable def js_robust_typical_numbered_low_enumeration_row_env
    (codePool codes decoder : M.Domain) : Env M 3 :=
  ⟨Fin.cases codePool (Fin.cases codes (fun _ => decoder)), fun _ => codePool⟩

private noncomputable def js_robust_typical_numbered_low_enumeration_row_schema :
    BinarySchema 3 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_numbered_low_enumeration_row_m,
      Definitional.Formula.FreeClosed]]
    (js_robust_typical_numbered_low_enumeration_row_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)

private theorem js_robust_typical_numbered_low_enumeration_row_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_numbered_low_enumeration_row_schema.code.erase := by
  unfold js_robust_typical_numbered_low_enumeration_row_schema
  exact deltaₛ js_robust_typical_numbered_low_enumeration_row_m_delta0_l ..

private theoremₛ js_robust_typical_numbered_low_enumeration_row_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 3) (index value : M.Domain) :
    js_robust_typical_numbered_low_enumeration_row_schema.denote ρ index value ↔
      ∃ code, M.mem code (ρ.bound 0) ∧
        Rd_entry_d index code (ρ.bound 1) ∧
        Rd_entry_d code value (ρ.bound 2) := by
  apply (BinarySchema.read_open _ _ ρ index value).trans
  simp only [js_robust_typical_numbered_low_enumeration_row_m,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    rd_entry0_sat_l hZF.1, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- Uniformize the source-owned numbered codes into the exact value table of an
actual canonical description.  All formula parameters are source-local; no
membership of `desc.lowEnum` in `X` is assumed. -/
theoremₛ js_robust_typical_low_enumeration_of_numbered_source_codes_l
    {ω source X R u C S T₀ D₀ K T term J : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (omegaMem : M.mem ω X)
    {desc : Js_robust_typical_canonical_description_data_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1}
    (coded : Js_robust_typical_numbered_low_enumeration_source_code_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1 desc) :
    ∃ table, M.mem table X ∧ Fn0_d ω desc.low table ∧ table = desc.lowEnum ∧
      ∀ index value, Rd_entry_d index value table ↔
        M.mem index ω ∧ Rd_entry_d index value desc.lowEnum := by
  let ρ := js_robust_typical_numbered_low_enumeration_row_env
    coded.codePool coded.codes coded.decoder
  let φ := js_robust_typical_numbered_low_enumeration_row_schema
  have hρ : ∀ index, M.mem (ρ.bound index) X := by
    intro index
    exact Fin.cases (motive := fun i => M.mem (ρ.bound i) X) coded.codePoolMem
      (fun index => Fin.cases (motive := fun j => M.mem (ρ.bound j.succ) X)
        coded.codesMem (fun _ => coded.decoderMem) index) index
  have hsat (index value : M.Domain) : φ.denote ρ index value ↔
      ∃ code, M.mem code coded.codePool ∧
        Rd_entry_d index code coded.codes ∧
        Rd_entry_d code value coded.decoder :=
    js_robust_typical_numbered_low_enumeration_row_schema_sat_l (ZFC.models_zf_l V) ρ index value
  obtain_dep ⟨table, htableX, htableFn, hrows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      js_robust_typical_numbered_low_enumeration_row_schema_delta0_l ρ hρ
      omegaMem coded.valuePoolMem (by
        intro index hindex
        obtain_dep ⟨code, hcodePool, hindexCode⟩ := coded.codeFn.2.1 index hindex
        obtain_dep ⟨value, hvaluePool, hcodeValue⟩ := coded.decodeFn.2.1 code hcodePool
        exact ⟨value, hvaluePool,
          (hsat index value).mpr ⟨code, hcodePool, hindexCode, hcodeValue⟩⟩)
  have hread : ∀ index value, Rd_entry_d index value table ↔
      ∃ code, M.mem code coded.codePool ∧
        Rd_entry_d index code coded.codes ∧
        Rd_entry_d code value coded.decoder := by
    intro index value
    constructor
    · intro hrow
      exact (hsat index value).mp (hrows index value hrow)
    · rintro ⟨code, hcodePool, hindexCode, hcodeValue⟩
      have hindexω : M.mem index ω := (coded.codeFn.bound_l hindexCode).1
      obtain_dep ⟨value', _, hrow'⟩ := htableFn.2.1 index hindexω
      obtain_dep ⟨code', _, hindexCode', hcodeValue'⟩ :=
        (hsat index value').mp (hrows index value' hrow')
      have hcodeEq : code' = code :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) coded.codeFn).1.2 index code' code hindexCode' hindexCode
      have hvalueEq : value' = value := by
        subst code'
        exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) coded.decodeFn).1.2 code value' value hcodeValue' hcodeValue
      exact hvalueEq ▸ hrow'
  have exactRows : ∀ index value, Rd_entry_d index value table ↔
      M.mem index ω ∧ Rd_entry_d index value desc.lowEnum := by
    intro index value
    constructor
    · intro hrow
      obtain_dep ⟨code, _, hindexCode, hcodeValue⟩ := (hread index value).mp hrow
      exact ⟨(coded.codeFn.bound_l hindexCode).1,
        coded.sound index code value hindexCode hcodeValue⟩
    · rintro ⟨_, hlowRow⟩
      obtain_dep ⟨code, hindexCode, hcodeValue⟩ := coded.complete index value hlowRow
      exact (hread index value).mpr
        ⟨code, (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) coded.codeFn).output_mem_of_pairMember hindexCode,
          hindexCode, hcodeValue⟩
  have htableEq : table = desc.lowEnum :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) htableFn).1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) desc.lowEnumFn).1.1 (fun index value => by
        constructor
        · intro hrow
          exact ((exactRows index value).mp hrow).2
        · intro hrow
          exact (exactRows index value).mpr
            ⟨(desc.lowEnumFn.bound_l hrow).1, hrow⟩)
  exact ⟨table, htableX, htableEq.symm ▸ desc.lowEnumFn, htableEq, exactRows⟩

/-- Actual selected-pair consumer.  The two numbered code presentations are
required only at the selected earlier and later descriptions.  The produced
stage table has the exact two-stage readback used by the source-bound pair
rows, while the two value tables are definitionally tied to the actual named
collapse descriptions by the supplied selector equalities. -/
theoremₛ js_robust_typical_actual_selected_pair_low_enumeration_from_source_codes_l
    {ω Ω S₄ source X R u C S T₀ D₀ K T term J Γ ξ ν : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (omegaMem : M.mem ω X) (hS₄X : M.mem S₄ X)
    (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel.1)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1)
    (hearlier : pair.earlier = (collapseData ξ hξ).description)
    (hlater : pair.later = (collapseData ν hν).description)
    (codedEarlier : Js_robust_typical_numbered_low_enumeration_source_code_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1 pair.earlier)
    (codedLater : Js_robust_typical_numbered_low_enumeration_source_code_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1 pair.later) :
    ∃ (earlierTable laterTable lowEnumPool lowEnums : M.Domain),
      earlierTable = pair.earlier.lowEnum ∧
      earlierTable = (collapseData ξ hξ).description.lowEnum ∧
      laterTable = pair.later.lowEnum ∧
      laterTable = (collapseData ν hν).description.lowEnum ∧
      M.mem earlierTable X ∧ M.mem laterTable X ∧
      Fn0_d ω pair.earlier.low earlierTable ∧
      Fn0_d ω pair.later.low laterTable ∧
      M.mem lowEnumPool X ∧ M.mem lowEnums X ∧
      Fn0_d S₄ lowEnumPool lowEnums ∧
      Rd_entry_d pair.earlier.stage pair.earlier.lowEnum lowEnums ∧
      Rd_entry_d pair.later.stage pair.later.lowEnum lowEnums ∧
      (∀ stage lowEnum, Rd_entry_d stage lowEnum lowEnums ↔
        M.mem stage S₄ ∧
          ((stage = pair.later.stage ∧ lowEnum = pair.later.lowEnum) ∨
            (stage ≠ pair.later.stage ∧ lowEnum = pair.earlier.lowEnum))) ∧
      (∀ index value, Rd_entry_d index value earlierTable ↔
        M.mem index ω ∧ Rd_entry_d index value pair.earlier.lowEnum) ∧
      (∀ index value, Rd_entry_d index value laterTable ↔
        M.mem index ω ∧ Rd_entry_d index value pair.later.lowEnum) := by
  obtain_dep ⟨earlierTable, hearlierTableX, hearlierTableFn, hearlierTableEq, hearlierRead⟩ :=
    js_robust_typical_low_enumeration_of_numbered_source_codes_l V
      hω hX sourceModel theory omegaMem codedEarlier
  obtain_dep ⟨laterTable, hlaterTableX, hlaterTableFn, hlaterTableEq, hlaterRead⟩ :=
    js_robust_typical_low_enumeration_of_numbered_source_codes_l V
      hω hX sourceModel theory omegaMem codedLater
  have hearlierLowX : M.mem pair.earlier.lowEnum X :=
    hearlierTableEq ▸ hearlierTableX
  have hlaterLowX : M.mem pair.later.lowEnum X :=
    hlaterTableEq ▸ hlaterTableX
  have hearlierNamed : earlierTable = (collapseData ξ hξ).description.lowEnum := by
    rw [← hearlier]
    exact hearlierTableEq
  have hlaterNamed : laterTable = (collapseData ν hν).description.lowEnum := by
    rw [← hlater]
    exact hlaterTableEq
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨lowEnumPool, hlowEnumPoolX, hlowPair⟩ :=
    algebra.pair pair.earlier.lowEnum pair.later.lowEnum hearlierLowX hlaterLowX
  have heLowPool : M.mem pair.earlier.lowEnum lowEnumPool :=
    (hlowPair pair.earlier.lowEnum).mpr (Or.inl rfl)
  have hlLowPool : M.mem pair.later.lowEnum lowEnumPool :=
    (hlowPair pair.later.lowEnum).mpr (Or.inr rfl)
  obtain_dep ⟨lowEnums, hlowEnumsX, hlowEnumsFn, heLow, hlLow, hlowRead⟩ :=
    js_robust_typical_description_two_stage_source_table_l V hω hX sourceModel theory
      hS₄X hlowEnumPoolX pair.earlierS₄ pair.laterS₄
      (js_robust_typical_canonical_output_stage_ne_l V pair)
      heLowPool hlLowPool hearlierLowX hlaterLowX
  exact ⟨earlierTable, laterTable, lowEnumPool, lowEnums,
    hearlierTableEq, hearlierNamed, hlaterTableEq, hlaterNamed,
    hearlierTableX, hlaterTableX, hearlierTableFn, hlaterTableFn,
    hlowEnumPoolX, hlowEnumsX, hlowEnumsFn,
    heLow, hlLow, hlowRead, hearlierRead, hlaterRead⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
