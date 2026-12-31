import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalCollapseLowRows


/-!
# Lemma 4.31: a source-owned low-table family from bounded description codes

The bounded description relation is materialized in the source before any
function graph is chosen. Its actual covered domain is separated next, and
bounded source uniformization first chooses one description code per covered
stage and then composes that choice with the actual source-owned decoder. No
low-enumeration family, source membership of the low enumerations, or coded
stage table is assumed.

The first theorem deliberately makes no coverage assumption: it returns the
exact family on the domain of the bounded description relation. The second
theorem adds the missing canonical coverage hypothesis explicitly and feeds
the resulting family to the Round 101 actual-collapse consumer. This is not a
proof of the paper's ordinal-height conclusion.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Materialize a bounded description relation in the source, choose codes on
its actual covered domain, and decode the chosen codes into the exact low
enumerations of the actual canonical descriptions. The output domain is the
domain of the bounded relation, so canonical code coverage is not hidden in
the local producer. -/
theoremₛ js_robust_typical_low_family_from_bounded_codes_l
    {ω S₄ source X R u C S T₀ D₀ K T term J
      codes sequences valuePool decoder : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X)
    (description : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_canonical_description_data_d V
        ω source X R u C S T₀ D₀ K T term J sourceModel.1)
    {p : Nat} (φ : BinarySchema p)
    (hφ : Formula.IsDelta0 φ.code.erase)
    (ρ : Env M p) (hρ : ∀ index, M.mem (ρ.bound index) X)
    (codesMem : M.mem codes X)
    (sequencesMem : M.mem sequences X)
    (decoderMem : M.mem decoder X)
    (decodeFn : Fn0_d codes sequences decoder)
    (lowRange : ∀ stage hstage,
      M.MemberSubset (description stage hstage).low valuePool)
    (codeDecodes : ∀ stage hstage code,
      φ.denote ρ stage code →
      Rd_entry_d code (description stage hstage).lowEnum decoder) :
    ∃ (covered descriptionRelation codeTable lowEnums : M.Domain),
      M.mem covered X ∧
      M.mem descriptionRelation X ∧
      M.mem codeTable X ∧
      M.mem lowEnums X ∧
      M.MemberSubset covered S₄ ∧
      M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) descriptionRelation ∧
      (∀ stage code, Rd_entry_d stage code descriptionRelation ↔
        M.mem stage S₄ ∧ M.mem code codes ∧ φ.denote ρ stage code) ∧
      (∀ stage, M.mem stage covered ↔
        M.mem stage S₄ ∧
          ∃ code, M.mem code codes ∧ φ.denote ρ stage code) ∧
      Fn0_d covered codes codeTable ∧
      Fn0_d covered sequences lowEnums ∧
      (∀ stage code, Rd_entry_d stage code codeTable →
        M.mem stage covered ∧ φ.denote ρ stage code) ∧
      (∀ stage, M.mem stage covered →
        ∃ code, M.mem code codes ∧
          Rd_entry_d stage code codeTable ∧ φ.denote ρ stage code) ∧
      (∀ stage (hstage : M.mem stage S₄) (hcovered : M.mem stage covered)
        sequence, Rd_entry_d stage sequence lowEnums ↔
          sequence = (description stage hstage).lowEnum) ∧
      (∀ stage (hstage : M.mem stage S₄) (hcovered : M.mem stage covered),
        M.mem (description stage hstage).lowEnum X ∧
        Fn0_d ω valuePool (description stage hstage).lowEnum ∧
        M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (description stage hstage).lowEnum) := by
  obtain_dep ⟨descriptionRelation, hdescriptionRelationX,
    hdescriptionRelationRel, hdescriptionRelation⟩ :=
    sc_relation_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ hφ ρ hρ hS₄X codesMem
  let ψ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  have hψ : Formula.IsDelta0 ψ.code.erase := by
    simp only [schema_read, ψ]
    exact .existsMem _ (rd_entry0_delta_l ..)
  let η : Env M 2 :=
    ⟨Fin.cases descriptionRelation (fun _ => codes), fun _ => descriptionRelation⟩
  have hη : ∀ index, M.mem (η.bound index) X :=
    Fin.cases hdescriptionRelationX (fun _ => codesMem)
  have hψsat (stage : M.Domain) : ψ.denote η stage ↔
      ∃ code, M.mem code codes ∧
        Rd_entry_d stage code descriptionRelation := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff,
      rd_entry0_sat_l (ZFC.models_zf_l V).1, Definitional.Term.eval_newest,
      Definitional.Term.eval_weaken, Term.eval_bound]
    rfl
  obtain_dep ⟨covered, hcoveredX, hcovered⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hX sourceModel theory ψ hψ η hη hS₄X
  have hcoveredRead (stage : M.Domain) : M.mem stage covered ↔
      M.mem stage S₄ ∧
        ∃ code, M.mem code codes ∧ φ.denote ρ stage code := by
    refine (hcovered stage).trans ?_
    rw [hψsat]
    exact ⟨fun ⟨hstage, code, hcode, hrow⟩ =>
        ⟨hstage, code, hcode,
          ((hdescriptionRelation stage code).mp hrow).2.2⟩,
      fun ⟨hstage, code, hcode, hφ⟩ =>
        ⟨hstage, code, hcode,
          (hdescriptionRelation stage code).mpr ⟨hstage, hcode, hφ⟩⟩⟩
  have hcoveredSubset : M.MemberSubset covered S₄ :=
    fun stage hstage => ((hcoveredRead stage).mp hstage).1
  have hcodeTotal : ∀ stage, M.mem stage covered →
      ∃ code, M.mem code codes ∧ φ.denote ρ stage code :=
    fun stage hstage => ((hcoveredRead stage).mp hstage).2
  obtain_dep ⟨codeTable, hcodeTableX, hcodeTableFn, hcodeRows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ hφ ρ hρ
      hcoveredX codesMem hcodeTotal
  have hcodeRowRead (stage code : M.Domain)
      (hrow : Rd_entry_d stage code codeTable) :
      M.mem stage covered ∧ φ.denote ρ stage code :=
    ⟨(hcodeTableFn.bound_l hrow).1, hcodeRows stage code hrow⟩
  have hcodeTotalRow (stage : M.Domain) (hstage : M.mem stage covered) :
      ∃ code, M.mem code codes ∧
        Rd_entry_d stage code codeTable ∧ φ.denote ρ stage code := by
    obtain_dep ⟨code, _, hrow⟩ := hcodeTableFn.2.1 stage hstage
    exact ⟨code, (hcodeTableFn.bound_l hrow).2, hrow,
      hcodeRows stage code hrow⟩
  let χ : BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 3)
      (.conj
        (rd_entry0_m (.bound 2) .newest (.bound 3))
        (rd_entry0_m .newest (.bound 1) (.bound 5))) }
  have hχ : Formula.IsDelta0 χ.code.erase := by
    simp only [schema_read, χ]
    exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  let χρ : Env M 3 :=
    ⟨Fin.cases codeTable (Fin.cases codes (fun _ => decoder)),
      fun _ => codeTable⟩
  have hχρ : ∀ index, M.mem (χρ.bound index) X :=
    Fin.cases hcodeTableX (Fin.cases codesMem (fun _ => decoderMem))
  have hχsat (stage sequence : M.Domain) : χ.denote χρ stage sequence ↔
      ∃ code, M.mem code codes ∧
        Rd_entry_d stage code codeTable ∧
          Rd_entry_d code sequence decoder := by
    simp only [χ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken,
      Term.eval_bound]
    rfl
  have hlowTotal : ∀ stage, M.mem stage covered →
      ∃ sequence, M.mem sequence sequences ∧ χ.denote χρ stage sequence := by
    intro stage hstage
    obtain_dep ⟨code, _, hstageCode, _⟩ := hcodeTotalRow stage hstage
    have hcodeCodes : M.mem code codes := (hcodeTableFn.bound_l hstageCode).2
    obtain_dep ⟨sequence, hsequence, hcodeSequence⟩ :=
      decodeFn.2.1 code hcodeCodes
    exact ⟨sequence, hsequence,
      (hχsat stage sequence).mpr
        ⟨code, hcodeCodes, hstageCode, hcodeSequence⟩⟩
  obtain_dep ⟨lowEnums, hlowEnumsX, hlowEnumsFn, hlowRows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory χ hχ χρ hχρ
      hcoveredX sequencesMem hlowTotal
  have hlowEq (stage : M.Domain) (hstage : M.mem stage S₄)
      (sequence : M.Domain) (hrow : Rd_entry_d stage sequence lowEnums) :
      sequence = (description stage hstage).lowEnum := by
    obtain_dep ⟨code, _, hstageCode, hcodeSequence⟩ :=
      (hχsat stage sequence).mp (hlowRows stage sequence hrow)
    have hφ := hcodeRows stage code hstageCode
    have hdecode := codeDecodes stage hstage code hφ
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) decodeFn).1.2 code sequence
      (description stage hstage).lowEnum hcodeSequence hdecode
  have hlowRow (stage : M.Domain) (hstage : M.mem stage S₄)
      (hcoveredStage : M.mem stage covered) :
      Rd_entry_d stage (description stage hstage).lowEnum lowEnums := by
    obtain_dep ⟨sequence, _, hrow⟩ := hlowEnumsFn.2.1 stage hcoveredStage
    exact (hlowEq stage hstage sequence hrow) ▸ hrow
  have hlowExact (stage : M.Domain) (hstage : M.mem stage S₄)
      (hcoveredStage : M.mem stage covered) (sequence : M.Domain) :
      Rd_entry_d stage sequence lowEnums ↔
        sequence = (description stage hstage).lowEnum := by
    constructor
    · exact hlowEq stage hstage sequence
    · intro heq
      exact heq.symm ▸ hlowRow stage hstage hcoveredStage
  have hlowFn (stage : M.Domain) (hstage : M.mem stage S₄) :
      Fn0_d ω valuePool (description stage hstage).lowEnum :=
    (description stage hstage).lowEnumFn.retarget_l
      (fun index value hrow =>
        lowRange stage hstage value
          ((description stage hstage).lowEnumFn.bound_l hrow).2)
  have hlowData (stage : M.Domain) (hstage : M.mem stage S₄)
      (hcoveredStage : M.mem stage covered) :
      M.mem (description stage hstage).lowEnum X ∧
      Fn0_d ω valuePool (description stage hstage).lowEnum ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (description stage hstage).lowEnum := by
    refine ⟨?_, hlowFn stage hstage, ?_⟩
    · exact hX sequences sequencesMem _
        (hlowEnumsFn.bound_l (hlowRow stage hstage hcoveredStage)).2
    · exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) (hlowFn stage hstage)).1
  refine ⟨covered, descriptionRelation, codeTable, lowEnums,
    hcoveredX, hdescriptionRelationX, hcodeTableX, hlowEnumsX,
    hcoveredSubset, hdescriptionRelationRel, hdescriptionRelation,
    hcoveredRead, hcodeTableFn, hlowEnumsFn, hcodeRowRead, hcodeTotalRow,
    hlowExact, hlowData⟩

/-- Full-stage consumer of the bounded-code producer. Canonical coverage is
an explicit hypothesis; after it identifies the covered domain with `S₄`, the
produced family is passed unchanged to the Round 101 actual-collapse theorem. -/
theoremₛ js_robust_typical_actual_collapse_low_family_from_bounded_codes_l
    {ω Ω S₄ Γ source X R u C S T₀ D₀ K T term J alpha
      codes sequences valuePool decoder : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (hS₄ : Oc_stationary_d Ω S₄)
    (hS₄X : M.mem S₄ X) (omegaMem : M.mem ω X)
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel.1)
    {p : Nat} (φ : BinarySchema p)
    (hφ : Formula.IsDelta0 φ.code.erase)
    (ρ : Env M p) (hρ : ∀ index, M.mem (ρ.bound index) X)
    (codesMem : M.mem codes X)
    (sequencesMem : M.mem sequences X)
    (valuePoolMem : M.mem valuePool X)
    (decoderMem : M.mem decoder X)
    (decodeFn : Fn0_d codes sequences decoder)
    (lowRange : ∀ stage hstage,
      M.MemberSubset (collapseData stage hstage).description.low valuePool)
    (codeDecodes : ∀ stage hstage code,
      φ.denote ρ stage code →
      Rd_entry_d code (collapseData stage hstage).description.lowEnum decoder)
    (codeCoverage : ∀ stage, M.mem stage S₄ →
      ∃ code, M.mem code codes ∧ φ.denote ρ stage code)
    (stageAlpha : ∀ stage hstage,
      (collapseData stage hstage).description.alpha = alpha)
    (gammaTransitive : M.TransitiveSet Γ)
    (carrierMem : ∀ stage hstage,
      M.mem (collapseData stage hstage).description.parameterCarrier Γ)
    (carrierNested : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (_hξν : M.mem ξ ν),
      M.MemberSubset (collapseData ν hν).description.parameterCarrier
        (collapseData ξ hξ).description.parameterCarrier) :
    ∃ (pairPool graph : M.Domain) (ξ ν : M.Domain)
      (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1),
      pair.earlier = (collapseData ξ hξ).description ∧
      pair.later = (collapseData ν hν).description ∧
      M.mem pairPool X ∧ M.mem graph X ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph ∧
      (∀ stage hstage,
        M.mem (collapseData stage hstage).description.lowEnum X) ∧
      ∀ stage hstage index value,
        Rd_entry_d index value (collapseData stage hstage).description.lowEnum ↔
        M.mem index ω ∧
          ∃ point, KPair_d M point stage index ∧ Rd_entry_d point value graph := by
  obtain_dep ⟨covered, _, _, lowEnums, _, _, _, hlowEnumsX,
    _, _, _, hcoveredRead, _, hlowEnumsFn, _, _, hlowExact, hlowData⟩ :=
    js_robust_typical_low_family_from_bounded_codes_l V
      hω hX sourceModel theory hS₄X
      (fun stage hstage => (collapseData stage hstage).description)
      φ hφ ρ hρ codesMem sequencesMem decoderMem decodeFn
      lowRange
      codeDecodes
  have hcoveredEq : covered = S₄ := (ZFC.models_zf_l V).1.eq_of_same_members covered S₄ (fun stage => by
    constructor
    · intro hstage
      exact ((hcoveredRead stage).mp hstage).1
    · intro hstage
      exact (hcoveredRead stage).mpr ⟨hstage, codeCoverage stage hstage⟩)
  have hlowEnumsFnS₄ : Fn0_d S₄ sequences lowEnums :=
    hcoveredEq ▸ hlowEnumsFn
  have hstageCovered (stage : M.Domain) (hstage : M.mem stage S₄) :
      M.mem stage covered :=
    hcoveredEq.symm ▸ hstage
  have hlowRow (stage : M.Domain) (hstage : M.mem stage S₄) :
      Rd_entry_d stage (collapseData stage hstage).description.lowEnum lowEnums :=
    (hlowExact stage hstage (hstageCovered stage hstage)
      (collapseData stage hstage).description.lowEnum).mpr rfl
  have hlowTableFn (stage : M.Domain) (hstage : M.mem stage S₄) :
      Fn0_d ω valuePool (collapseData stage hstage).description.lowEnum :=
    (hlowData stage hstage (hstageCovered stage hstage)).2.1
  have hlowTableFunction (stage : M.Domain) (hstage : M.mem stage S₄) :
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (collapseData stage hstage).description.lowEnum :=
    (hlowData stage hstage (hstageCovered stage hstage)).2.2
  exact js_robust_typical_actual_collapse_uniform_low_enumeration_l V
    hω hX sourceModel theory hΩ hS₄ hS₄X omegaMem
    successor bound collapseData sequencesMem hlowEnumsFnS₄ hlowEnumsX valuePoolMem
    (lowEnumGraph := fun stage hstage => (collapseData stage hstage).description.lowEnum)
    (lowEnumGraphRow := hlowRow)
    (lowEnumTableFunction := hlowTableFunction)
    (lowEnumTableFn := hlowTableFn)
    (lowEnumTableExtends := fun stage hstage index value hrow => hrow)
    (stageAlpha := stageAlpha)
    (gammaTransitive := gammaTransitive)
    (carrierMem := carrierMem)
    (carrierNested := carrierNested)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
