import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalLowFamilyFromBoundedCodes


/-!
# Lemma 4.31: finite-record stage codes on the Round 102 domain

Round 102 already produces the exact low-enumeration family on the domain
`covered` of its bounded description relation.  This module turns each actual
row on that domain into a finite record `(stage, lowEnum)`.  The records range
over one source-owned Cartesian product, and a second-coordinate decoder is
constructed by bounded source uniformization.

The new code relation is delta-zero and is read back exactly.  It is then fed
to the Round 102 producer on `covered`, so the old `codeCoverage` obligation is
proved on the domain already covered.  The full-stage obligation reduces to the
single remaining equality `covered = S₄`; no full-stage canonical coverage is
assumed.  A final consumer builds the uniform low-enumeration graph on
`covered × ω`, with exact readback at every stage in that domain.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- A finite record consisting of the actual stage and its actual low
enumeration.  The record code is the ordered pair of these two coordinates. -/
def Js_robust_typical_stage_record_d
    (sequences lowEnums stage code : M.Domain) : Prop :=
  ∃ sequence, M.mem sequence sequences ∧
    KPair_d M code stage sequence ∧ Rd_entry_d stage sequence lowEnums

private noncomputable def js_robust_typical_stage_record_row_m {N : Nat}
    (sequences lowEnums stage code : Term N) : Formula 1 N :=
  Formula.existsMem sequences
    (.conj
      (kpair0_m code.weaken stage.weaken .newest)
      (rd_entry0_m stage.weaken .newest lowEnums.weaken))

private theorem js_robust_typical_stage_record_row_m_delta0_l {N : Nat}
    (sequences lowEnums stage code : Term N) :
    (js_robust_typical_stage_record_row_m sequences lowEnums stage code).IsDelta0 := by
  unfold js_robust_typical_stage_record_row_m
  exact .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

private noncomputable def js_robust_typical_stage_record_env
    (sequences lowEnums : M.Domain) : Env M 2 :=
  ⟨Fin.cases sequences (fun _ => lowEnums), fun _ => sequences⟩

private noncomputable def js_robust_typical_stage_record_schema : BinarySchema 2 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_stage_record_row_m,
      kpair0_m, rd_entry0_m, Definitional.Formula.FreeClosed]]
    (js_robust_typical_stage_record_row_m
      (.bound 2) (.bound 3) (.bound 1) .newest)

private theorem js_robust_typical_stage_record_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_stage_record_schema.code.erase := by
  unfold js_robust_typical_stage_record_schema
  exact deltaₛ js_robust_typical_stage_record_row_m_delta0_l ..

private theoremₛ js_robust_typical_stage_record_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 2) (stage code : M.Domain) :
    js_robust_typical_stage_record_schema.denote ρ stage code ↔
      Js_robust_typical_stage_record_d (ρ.bound 0) (ρ.bound 1) stage code := by
  simp only [js_robust_typical_stage_record_schema, schema_eval,
    js_robust_typical_stage_record_row_m, Js_robust_typical_stage_record_d,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    kpair0_sat_l hZF.1, rd_entry0_sat_l hZF.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

private noncomputable def js_robust_typical_stage_record_second_m {N : Nat}
    (covered code sequence : Term N) : Formula 1 N :=
  Formula.existsMem covered (kpair0_m code.weaken .newest sequence.weaken)

private theorem js_robust_typical_stage_record_second_m_delta0_l {N : Nat}
    (covered code sequence : Term N) :
    (js_robust_typical_stage_record_second_m covered code sequence).IsDelta0 := by
  unfold js_robust_typical_stage_record_second_m
  exact .existsMem _ (kpair0_delta_l ..)

private noncomputable def js_robust_typical_stage_record_second_schema :
    BinarySchema 1 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_stage_record_second_m,
      kpair0_m, Definitional.Formula.FreeClosed]]
    (js_robust_typical_stage_record_second_m
      (.bound 2) (.bound 1) .newest)

private theorem js_robust_typical_stage_record_second_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_stage_record_second_schema.code.erase := by
  unfold js_robust_typical_stage_record_second_schema
  exact deltaₛ js_robust_typical_stage_record_second_m_delta0_l ..

private theoremₛ js_robust_typical_stage_record_second_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 1) (code sequence : M.Domain) :
    js_robust_typical_stage_record_second_schema.denote ρ code sequence ↔
      ∃ stage, M.mem stage (ρ.bound 0) ∧ KPair_d M code stage sequence := by
  simp only [js_robust_typical_stage_record_second_schema, schema_eval,
    js_robust_typical_stage_record_second_m,
    Formula.satisfies_existsMem_iff, kpair0_sat_l hZF.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- The second-coordinate projection of the bounded record pool is itself a
source-owned function.  Its readback is exact by pair injectivity. -/
theoremₛ js_robust_typical_stage_record_decoder_l
    {ω source X R covered sequences recordPool : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hcoveredX : M.mem covered X) (hsequencesX : M.mem sequences X)
    (hrecordPoolX : M.mem recordPool X)
    (hrecordPool : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) recordPool covered sequences) :
    ∃ decoder, M.mem decoder X ∧ Fn0_d recordPool sequences decoder ∧
      ∀ code sequence, Rd_entry_d code sequence decoder ↔
        ∃ stage, M.mem stage covered ∧ M.mem sequence sequences ∧
          KPair_d M code stage sequence := by
  let ρ : Env M 1 := ⟨fun _ => covered, fun _ => covered⟩
  let φ := js_robust_typical_stage_record_second_schema
  have hρ : ∀ index, M.mem (ρ.bound index) X := fun _ => hcoveredX
  have hsat (code sequence : M.Domain) : φ.denote ρ code sequence ↔
      ∃ stage, M.mem stage covered ∧ KPair_d M code stage sequence :=
    js_robust_typical_stage_record_second_schema_sat_l (ZFC.models_zf_l V) ρ code sequence
  have htotal : ∀ code, M.mem code recordPool →
      ∃ sequence, M.mem sequence sequences ∧ φ.denote ρ code sequence := by
    intro code hcode
    obtain_dep ⟨stage, hstage, sequence, hsequence, hpair⟩ :=
      (hrecordPool code).mp hcode
    exact ⟨sequence, hsequence, (hsat code sequence).mpr ⟨stage, hstage, hpair⟩⟩
  obtain_dep ⟨decoder, hdecoderX, hdecoderFn, hrows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      js_robust_typical_stage_record_second_schema_delta0_l ρ hρ
      hrecordPoolX hsequencesX htotal
  refine ⟨decoder, hdecoderX, hdecoderFn, ?_⟩
  intro code sequence
  constructor
  · intro hrow
    obtain_dep ⟨stage, hstage, hpair⟩ := (hsat code sequence).mp (hrows code sequence hrow)
    exact ⟨stage, hstage, (hdecoderFn.bound_l hrow).2, hpair⟩
  · rintro ⟨stage, hstage, hsequence, hpair⟩
    have hcode : M.mem code recordPool :=
      (hrecordPool code).mpr ⟨stage, hstage, sequence, hsequence, hpair⟩
    obtain_dep ⟨sequence', _, hrow⟩ := hdecoderFn.2.1 code hcode
    obtain_dep ⟨stage', hstage', hpair'⟩ :=
      (hsat code sequence').mp (hrows code sequence' hrow)
    obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hpair' hpair
    exact hrow

/-- Produce finite-record stage codes on the exact domain of the Round 102
low-enumeration table.  The original bounded-code inputs are used only to
obtain that table; the new code pool is the single bounded product
`covered × sequences₀`, and every selected code is an actual
`(stage, lowEnum)` record. -/
theoremₛ js_robust_typical_stage_record_coverage_l
    {ω S₄ source X R u C S T₀ D₀ K T term J
      codes₀ sequences₀ valuePool decoder₀ : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X)
    (description : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_canonical_description_data_d V
        ω source X R u C S T₀ D₀ K T term J sourceModel.1)
    {p₀ : Nat} (φ₀ : BinarySchema p₀)
    (hφ₀ : Formula.IsDelta0 φ₀.code.erase)
    (ρ₀ : Env M p₀) (hρ₀ : ∀ index, M.mem (ρ₀.bound index) X)
    (codes₀Mem : M.mem codes₀ X)
    (sequences₀Mem : M.mem sequences₀ X)
    (decoder₀Mem : M.mem decoder₀ X)
    (decode₀Fn : Fn0_d codes₀ sequences₀ decoder₀)
    (lowRange : ∀ stage hstage,
      M.MemberSubset (description stage hstage).low valuePool)
    (codeDecodes₀ : ∀ stage hstage code,
      φ₀.denote ρ₀ stage code →
      Rd_entry_d code (description stage hstage).lowEnum decoder₀) :
    ∃ (covered sourceLowEnums descriptionRelation recordPool codeTable lowEnums
      decoder : M.Domain),
      M.mem covered X ∧
      M.MemberSubset covered S₄ ∧
      (∀ stage, M.mem stage covered ↔
        M.mem stage S₄ ∧
          ∃ code, M.mem code codes₀ ∧ φ₀.denote ρ₀ stage code) ∧
      M.mem descriptionRelation X ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) descriptionRelation ∧
      (∀ stage code, Rd_entry_d stage code descriptionRelation ↔
        M.mem stage covered ∧ M.mem code recordPool ∧
          Js_robust_typical_stage_record_d sequences₀ sourceLowEnums stage code) ∧
      M.mem recordPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) recordPool covered sequences₀ ∧
      M.mem codeTable X ∧ Fn0_d covered recordPool codeTable ∧
      (∀ stage code, Rd_entry_d stage code codeTable ↔
        M.mem stage covered ∧ M.mem code recordPool ∧
          Js_robust_typical_stage_record_d sequences₀ sourceLowEnums stage code) ∧
      M.mem lowEnums X ∧ Fn0_d covered sequences₀ lowEnums ∧
      M.mem decoder X ∧ Fn0_d recordPool sequences₀ decoder ∧
      (∀ code sequence, Rd_entry_d code sequence decoder ↔
        ∃ stage, M.mem stage covered ∧ M.mem sequence sequences₀ ∧
          KPair_d M code stage sequence) ∧
      (∀ stage, M.mem stage covered →
        ∃ code, M.mem code codes₀ ∧ φ₀.denote ρ₀ stage code) ∧
      (covered = S₄ → ∀ stage, M.mem stage S₄ →
        ∃ code, M.mem code codes₀ ∧ φ₀.denote ρ₀ stage code) ∧
      (∀ stage, M.mem stage covered →
        ∃ code, M.mem code recordPool ∧
          Js_robust_typical_stage_record_d sequences₀ sourceLowEnums stage code) ∧
      (covered = S₄ → ∀ stage, M.mem stage S₄ →
        ∃ code, M.mem code recordPool ∧
          Js_robust_typical_stage_record_d sequences₀ sourceLowEnums stage code) ∧
      M.mem sourceLowEnums X ∧ Fn0_d covered sequences₀ sourceLowEnums ∧
      (∀ stage (hstage : M.mem stage S₄) (hcovered : M.mem stage covered)
        sequence, Rd_entry_d stage sequence lowEnums ↔
          sequence = (description stage hstage).lowEnum) ∧
      (∀ stage (hstage : M.mem stage S₄) (hcovered : M.mem stage covered),
        M.mem (description stage hstage).lowEnum X ∧
        Fn0_d ω valuePool (description stage hstage).lowEnum ∧
        M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (description stage hstage).lowEnum) := by
  obtain_dep ⟨covered, descriptionRelation₀, codeTable₀, lowEnums₀,
    hcoveredX, hdescriptionRelation₀X, hcodeTable₀X, hlowEnums₀X,
    hcoveredSubset, hdescriptionRelation₀Rel, hdescriptionRelation₀,
    hcoveredRead₀, hcodeTable₀Fn, hlowEnums₀Fn, hcodeRowRead₀,
    hcodeTotalRow₀, hlowExact₀, hlowData₀⟩ :=
    js_robust_typical_low_family_from_bounded_codes_l V
      hω hX sourceModel theory hS₄X description φ₀ hφ₀ ρ₀ hρ₀
      codes₀Mem sequences₀Mem decoder₀Mem decode₀Fn lowRange codeDecodes₀
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨recordPool, hrecordPoolX, hrecordPool⟩ :=
    algebra.product covered sequences₀ hcoveredX sequences₀Mem
  obtain_dep ⟨decoder, hdecoderX, hdecoderFn, hdecodeRead⟩ :=
    js_robust_typical_stage_record_decoder_l V hω hX sourceModel theory
      hcoveredX sequences₀Mem hrecordPoolX hrecordPool
  let ρ := js_robust_typical_stage_record_env sequences₀ lowEnums₀
  let φ := js_robust_typical_stage_record_schema
  have hρ : ∀ index, M.mem (ρ.bound index) X :=
    Fin.cases sequences₀Mem (fun _ => hlowEnums₀X)
  have hsat (stage code : M.Domain) : φ.denote ρ stage code ↔
      Js_robust_typical_stage_record_d sequences₀ lowEnums₀ stage code :=
    js_robust_typical_stage_record_schema_sat_l (ZFC.models_zf_l V) ρ stage code
  have hcodeDecodes : ∀ stage (hstage : M.mem stage covered) code,
      φ.denote ρ stage code →
      Rd_entry_d code (description stage (hcoveredSubset stage hstage)).lowEnum
        decoder := by
    intro stage hstage code hcode
    obtain_dep ⟨sequence, hsequence, hpair, hlowRow⟩ :=
      (hsat stage code).mp hcode
    have hdecode : Rd_entry_d code sequence decoder :=
      (hdecodeRead code sequence).mpr ⟨stage, hstage, hsequence, hpair⟩
    have heq :=
      (hlowExact₀ stage (hcoveredSubset stage hstage) hstage sequence).mp hlowRow
    exact heq ▸ hdecode
  obtain_dep ⟨covered', descriptionRelation, codeTable, lowEnums,
    hcovered'X, hdescriptionRelationX, hcodeTableX, hlowEnumsX,
    hcovered'Subset, hdescriptionRelationRel, hdescriptionRelation,
    hcoveredRead', hcodeTableFn, hlowEnumsFn, hcodeRowRead,
    hcodeTotalRow, hlowExact, hlowData⟩ :=
    js_robust_typical_low_family_from_bounded_codes_l V
      hω hX sourceModel theory hcoveredX
      (fun stage hstage => description stage (hcoveredSubset stage hstage))
      φ js_robust_typical_stage_record_schema_delta0_l ρ hρ
      hrecordPoolX sequences₀Mem hdecoderX hdecoderFn
      (fun stage hstage => lowRange stage (hcoveredSubset stage hstage))
      hcodeDecodes
  have hcoveredEq : covered' = covered := (ZFC.models_zf_l V).1.eq_of_same_members covered' covered (fun stage => by
    constructor
    · intro hstage
      exact ((hcoveredRead' stage).mp hstage).1
    · intro hstage
      apply (hcoveredRead' stage).mpr
      refine ⟨hstage, ?_⟩
      obtain_dep ⟨sequence, _, hlowRow⟩ := hlowEnums₀Fn.2.1 stage hstage
      have hsequence : M.mem sequence sequences₀ :=
        (hlowEnums₀Fn.bound_l hlowRow).2
      obtain_dep ⟨code, hcode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total stage sequence
      exact ⟨code, (hrecordPool code).mpr ⟨stage, hstage, sequence, hsequence, hcode⟩,
        (hsat stage code).mpr ⟨sequence, hsequence, hcode, hlowRow⟩⟩)
  have hstageCovered' (stage : M.Domain) (hstage : M.mem stage covered) :
      M.mem stage covered' := hcoveredEq.symm ▸ hstage
  have hcodeTableFnCovered : Fn0_d covered recordPool codeTable :=
    hcoveredEq ▸ hcodeTableFn
  have hcodeTableRead : ∀ stage code, Rd_entry_d stage code codeTable ↔
      M.mem stage covered ∧ M.mem code recordPool ∧
        Js_robust_typical_stage_record_d sequences₀ lowEnums₀ stage code := by
    intro stage code
    constructor
    · intro hrow
      have hrow' := hcodeRowRead stage code hrow
      exact ⟨hcoveredEq ▸ hrow'.1, (hcodeTableFnCovered.bound_l hrow).2,
        (hsat stage code).mp hrow'.2⟩
    · rintro ⟨hstage, _, hrecord⟩
      obtain_dep ⟨code', _, hrow', hφ'⟩ :=
        hcodeTotalRow stage (hstageCovered' stage hstage)
      obtain_dep ⟨sequence, _, hpair, hlowRow⟩ := hrecord
      obtain_dep ⟨sequence', _, hpair', hlowRow'⟩ :=
        (hsat stage code').mp hφ'
      have hsequenceEq : sequence' = sequence :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hlowEnums₀Fn).1.2 stage sequence' sequence hlowRow' hlowRow
      subst sequence'
      have sameCode : code' = code := kpair_unique_l M (ZFC.models_zf_l V).1 hpair' hpair
      exact sameCode ▸ hrow'
  have hlowEnumsFnCovered : Fn0_d covered sequences₀ lowEnums :=
    hcoveredEq ▸ hlowEnumsFn
  have hdescriptionRelationRead : ∀ stage code,
      Rd_entry_d stage code descriptionRelation ↔
        M.mem stage covered ∧ M.mem code recordPool ∧
          Js_robust_typical_stage_record_d sequences₀ lowEnums₀ stage code := by
    intro stage code
    refine (hdescriptionRelation stage code).trans ?_
    constructor
    · rintro ⟨hstage, hcode, hφ⟩
      exact ⟨hcoveredEq ▸ hstage, hcode, (hsat stage code).mp hφ⟩
    · rintro ⟨hstage, hcode, hrecord⟩
      exact ⟨hcoveredEq.symm ▸ hstage, hcode, (hsat stage code).mpr hrecord⟩
  have hsourceCodeCoverage : ∀ stage, M.mem stage covered →
      ∃ code, M.mem code codes₀ ∧ φ₀.denote ρ₀ stage code :=
    fun stage hstage => ((hcoveredRead₀ stage).mp hstage).2
  have hfullSourceCodeCoverage : covered = S₄ → ∀ stage, M.mem stage S₄ →
      ∃ code, M.mem code codes₀ ∧ φ₀.denote ρ₀ stage code := by
    intro hfull stage hstage
    exact hsourceCodeCoverage stage (hfull.symm ▸ hstage)
  have hrecordCodeCoverage : ∀ stage, M.mem stage covered →
      ∃ code, M.mem code recordPool ∧
        Js_robust_typical_stage_record_d sequences₀ lowEnums₀ stage code := by
    intro stage hstage
    obtain_dep ⟨code, hcode, hφ⟩ :=
      ((hcoveredRead' stage).mp (hstageCovered' stage hstage)).2
    exact ⟨code, hcode, (hsat stage code).mp hφ⟩
  have hfullRecordCodeCoverage : covered = S₄ → ∀ stage, M.mem stage S₄ →
      ∃ code, M.mem code recordPool ∧
        Js_robust_typical_stage_record_d sequences₀ lowEnums₀ stage code := by
    intro hfull stage hstage
    exact hrecordCodeCoverage stage (hfull.symm ▸ hstage)
  have hlowExactCovered (stage : M.Domain) (hstage : M.mem stage S₄)
      (hcoveredStage : M.mem stage covered) (sequence : M.Domain) :
      Rd_entry_d stage sequence lowEnums ↔
        sequence = (description stage hstage).lowEnum :=
    hlowExact stage hcoveredStage (hstageCovered' stage hcoveredStage) sequence
  have hlowDataCovered (stage : M.Domain) (hstage : M.mem stage S₄)
      (hcoveredStage : M.mem stage covered) :
      M.mem (description stage hstage).lowEnum X ∧
      Fn0_d ω valuePool (description stage hstage).lowEnum ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (description stage hstage).lowEnum :=
    hlowData stage hcoveredStage (hstageCovered' stage hcoveredStage)
  exact ⟨covered, lowEnums₀, descriptionRelation, recordPool, codeTable, lowEnums, decoder,
    hcoveredX, hcoveredSubset, hcoveredRead₀,
    hdescriptionRelationX, hdescriptionRelationRel, hdescriptionRelationRead,
    hrecordPoolX, hrecordPool, hcodeTableX, hcodeTableFnCovered, hcodeTableRead,
    hlowEnumsX, hlowEnumsFnCovered, hdecoderX, hdecoderFn, hdecodeRead,
    hsourceCodeCoverage, hfullSourceCodeCoverage,
    hrecordCodeCoverage, hfullRecordCodeCoverage,
    hlowEnums₀X, hlowEnums₀Fn,
    hlowExactCovered, hlowDataCovered⟩

/-- Consumer on the covered domain.  The finite-record code producer is
first used to reproduce the exact Round 102 family on `covered`; the existing
uniform-graph theorem then reads back every actual low enumeration at every
stage of that same bounded domain. -/
theoremₛ js_robust_typical_stage_record_partial_graph_l
    {ω S₄ source X R u C S T₀ D₀ K T term J
      codes₀ sequences₀ valuePool decoder₀ : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X) (omegaMem : M.mem ω X)
    (description : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_canonical_description_data_d V
        ω source X R u C S T₀ D₀ K T term J sourceModel.1)
    {p₀ : Nat} (φ₀ : BinarySchema p₀)
    (hφ₀ : Formula.IsDelta0 φ₀.code.erase)
    (ρ₀ : Env M p₀) (hρ₀ : ∀ index, M.mem (ρ₀.bound index) X)
    (codes₀Mem : M.mem codes₀ X)
    (sequences₀Mem : M.mem sequences₀ X)
    (valuePoolMem : M.mem valuePool X)
    (decoder₀Mem : M.mem decoder₀ X)
    (decode₀Fn : Fn0_d codes₀ sequences₀ decoder₀)
    (lowRange : ∀ stage hstage,
      M.MemberSubset (description stage hstage).low valuePool)
    (codeDecodes₀ : ∀ stage hstage code,
      φ₀.denote ρ₀ stage code →
      Rd_entry_d code (description stage hstage).lowEnum decoder₀) :
    ∃ (covered pairPool graph : M.Domain),
      M.mem covered X ∧
      M.MemberSubset covered S₄ ∧
      (∀ stage, M.mem stage covered ↔
        M.mem stage S₄ ∧
          ∃ code, M.mem code codes₀ ∧ φ₀.denote ρ₀ stage code) ∧
      M.mem pairPool X ∧ M.mem graph X ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph ∧
      (∀ stage (hstage : M.mem stage S₄), M.mem stage covered →
        M.mem (description stage hstage).lowEnum X) ∧
      ∀ stage (hstage : M.mem stage S₄), M.mem stage covered →
        ∀ index value,
          Rd_entry_d index value (description stage hstage).lowEnum ↔
          M.mem index ω ∧
            ∃ point, KPair_d M point stage index ∧ Rd_entry_d point value graph := by
  obtain_dep ⟨covered, sourceLowEnums, descriptionRelation, recordPool, codeTable,
    lowEnums, decoder,
    hcoveredX, hcoveredSubset, hcoveredRead₀, hdescriptionRelationX,
    hdescriptionRelationRel, hdescriptionRelationRead, hrecordPoolX, hrecordPool,
    hcodeTableX, hcodeTableFn, hcodeTableRead, hlowEnumsX, hlowEnumsFn,
    hdecoderX, hdecoderFn,
    hdecodeRead, hsourceCodeCoverage, hfullSourceCodeCoverage,
    hrecordCodeCoverage, hfullRecordCodeCoverage,
    hsourceLowEnumsX, hsourceLowEnumsFn,
    hlowExact, hlowData⟩ :=
    js_robust_typical_stage_record_coverage_l V
      hω hX sourceModel theory hS₄X description φ₀ hφ₀ ρ₀ hρ₀
      codes₀Mem sequences₀Mem decoder₀Mem decode₀Fn lowRange codeDecodes₀
  have htableRows : ∀ stage (hstage : M.mem stage covered), ∃ table,
      Rd_entry_d stage table lowEnums ∧
      Fn0_d ω valuePool table ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table ∧
      ∀ index value,
        Rd_entry_d index value (description stage (hcoveredSubset stage hstage)).lowEnum →
        Rd_entry_d index value table := by
    intro stage hstage
    refine ⟨(description stage (hcoveredSubset stage hstage)).lowEnum,
      (hlowExact stage (hcoveredSubset stage hstage) hstage _).mpr rfl,
      (hlowData stage (hcoveredSubset stage hstage) hstage).2.1,
      (hlowData stage (hcoveredSubset stage hstage) hstage).2.2, ?_⟩
    intro index value hrow
    exact hrow
  obtain_dep ⟨pairPool, graph, hpairPoolX, hgraphX, hgraphRel, hlowMem, hread⟩ :=
    js_robust_typical_uniform_low_enumeration_exact_readback_l V
      hω hX sourceModel theory hcoveredX omegaMem sequences₀Mem hlowEnumsX
      valuePoolMem hlowEnumsFn
      (description := fun stage hstage => description stage (hcoveredSubset stage hstage))
      (tableRows := htableRows)
  have hlowMem' : ∀ stage (hstage : M.mem stage S₄), M.mem stage covered →
      M.mem (description stage hstage).lowEnum X :=
    fun stage hstage hcovered => hlowMem stage hcovered
  refine ⟨covered, pairPool, graph, hcoveredX, hcoveredSubset, hcoveredRead₀,
    hpairPoolX, hgraphX, hgraphRel, hlowMem', ?_⟩
  intro stage hstage hcovered index value
  exact hread stage hcovered index value

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
