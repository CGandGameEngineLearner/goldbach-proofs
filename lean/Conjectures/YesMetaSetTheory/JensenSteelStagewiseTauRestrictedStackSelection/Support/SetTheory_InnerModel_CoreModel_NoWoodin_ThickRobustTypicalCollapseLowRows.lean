import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalLowEnumerationLocality


/-!
# Lemma 4.31: one bounded source uniform graph for all collapse stages

The native locality theorem already recovers each low enumeration by source
separation from a source-local functional table.  This module does not duplicate
the Round 100 numbered-code construction.  Instead, one source-owned table
family and one common value bound are pulled back to `S₄ × ω` by bounded source
separation.  The resulting single graph belongs to the source carrier and reads
back the original low description at every genuine stage.  Functionality of the
source tables proves the reverse readback; no pointwise range-residence
equivalence is assumed.

The upstream production of the source-owned table family from bounded
description codes, and the stationary thinning and complexity arguments of the
paper, remain separate obligations.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private noncomputable def js_robust_typical_uniform_low_enumeration_row_m {N : Nat}
    (S₄ ω tablePool tables pair value : Term N) : Formula 1 N :=
  .existsMem S₄
    (.existsMem ω.weaken
      (.existsMem tablePool.weaken.weaken
        (.conj
          (kpair0_m pair.weaken.weaken.weaken (.bound 2) (.bound 1))
          (.conj
            (rd_entry0_m (.bound 2) (.bound 0)
              tables.weaken.weaken.weaken)
            (rd_entry0_m (.bound 1) value.weaken.weaken.weaken
              (.bound 0))))))

private theorem js_robust_typical_uniform_low_enumeration_row_m_delta0_l {N : Nat}
    (S₄ ω tablePool tables pair value : Term N) :
    (js_robust_typical_uniform_low_enumeration_row_m S₄ ω tablePool tables
      pair value).IsDelta0 := by
  unfold js_robust_typical_uniform_low_enumeration_row_m
  exact .existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

private noncomputable def js_robust_typical_uniform_low_enumeration_row_env
    (S₄ ω tablePool tables : M.Domain) : Env M 4 :=
  ⟨Fin.cases S₄ (Fin.cases ω (Fin.cases tablePool (fun _ => tables))),
    fun _ => S₄⟩

private noncomputable def js_robust_typical_uniform_low_enumeration_row_schema :
    BinarySchema 4 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_uniform_low_enumeration_row_m,
      Definitional.Formula.FreeClosed]]
    (js_robust_typical_uniform_low_enumeration_row_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)

private theorem js_robust_typical_uniform_low_enumeration_row_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_uniform_low_enumeration_row_schema.code.erase := by
  unfold js_robust_typical_uniform_low_enumeration_row_schema
  exact deltaₛ js_robust_typical_uniform_low_enumeration_row_m_delta0_l ..

private theoremₛ js_robust_typical_uniform_low_enumeration_row_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 4) (pair value : M.Domain) :
    js_robust_typical_uniform_low_enumeration_row_schema.denote ρ pair value ↔
      ∃ stage, M.mem stage (ρ.bound 0) ∧
        ∃ index, M.mem index (ρ.bound 1) ∧
          ∃ table, M.mem table (ρ.bound 2) ∧
            KPair_d M pair stage index ∧
            Rd_entry_d stage table (ρ.bound 3) ∧
            Rd_entry_d index value table := by
  apply (BinarySchema.read_open _ _ ρ pair value).trans
  simp only [js_robust_typical_uniform_low_enumeration_row_m,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    kpair0_sat_l hZF.1, rd_entry0_sat_l hZF.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- Pull one source-owned family of bounded low tables back to `S₄ × ω`.
The output is one graph in the source carrier, with an exact row
characterization at every pair of a genuine stage and an index in `ω`. -/
theoremₛ js_robust_typical_uniform_low_enumeration_graph_in_source_l
    {ω S₄ source X R tablePool tables valuePool : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X) (omegaMem : M.mem ω X)
    (htablePoolX : M.mem tablePool X) (htablesX : M.mem tables X)
    (hvaluePoolX : M.mem valuePool X) :
    ∃ pairPool graph, M.mem pairPool X ∧ M.mem graph X ∧
      M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph ∧
      ∀ pair stage index value, KPair_d M pair stage index →
        (Rd_entry_d pair value graph ↔
          M.mem stage S₄ ∧ M.mem index ω ∧ M.mem value valuePool ∧
          ∃ table, M.mem table tablePool ∧
            Rd_entry_d stage table tables ∧ Rd_entry_d index value table) := by
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨pairPool, hpairPoolX, hpairPool⟩ :=
    algebra.product S₄ ω hS₄X omegaMem
  let ρ := js_robust_typical_uniform_low_enumeration_row_env
    S₄ ω tablePool tables
  let φ := js_robust_typical_uniform_low_enumeration_row_schema
  have hρ : ∀ index, M.mem (ρ.bound index) X := by
    intro index
    exact Fin.cases (motive := fun i => M.mem (ρ.bound i) X) hS₄X
      (fun index => Fin.cases (motive := fun i => M.mem (ρ.bound i.succ) X) omegaMem
        (fun index => Fin.cases (motive := fun i => M.mem (ρ.bound i.succ.succ) X)
          htablePoolX (fun _ => htablesX) index) index) index
  have hsat (pair value : M.Domain) : φ.denote ρ pair value ↔
      ∃ stage, M.mem stage S₄ ∧
        ∃ index, M.mem index ω ∧
          ∃ table, M.mem table tablePool ∧
            KPair_d M pair stage index ∧
            Rd_entry_d stage table tables ∧ Rd_entry_d index value table :=
    js_robust_typical_uniform_low_enumeration_row_schema_sat_l (ZFC.models_zf_l V) ρ pair value
  obtain_dep ⟨graph, hgraphX, hgraphRel, hgraph⟩ :=
    sc_relation_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      js_robust_typical_uniform_low_enumeration_row_schema_delta0_l ρ hρ
      hpairPoolX hvaluePoolX
  refine ⟨pairPool, graph, hpairPoolX, hgraphX, hgraphRel, ?_⟩
  intro pair stage index value hpair
  constructor
  · intro hrow
    obtain_dep ⟨_, hvaluePool, hphi⟩ := (hgraph pair value).mp hrow
    obtain_dep ⟨stage', hstage', index', hindex', table, htablePool,
      hpair', hstageTable, hindexValue⟩ := (hsat pair value).mp hphi
    obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hpair' hpair
    exact ⟨hstage', hindex', hvaluePool, table, htablePool,
      hstageTable, hindexValue⟩
  · rintro ⟨hstage, hindex, hvaluePool, table, htablePool,
      hstageTable, hindexValue⟩
    apply (hgraph pair value).mpr
    exact ⟨(hpairPool pair).mpr ⟨stage, hstage, index, hindex, hpair⟩,
      hvaluePool,
      (hsat pair value).mpr ⟨stage, hstage, index, hindex, table,
        htablePool, hpair, hstageTable, hindexValue⟩⟩

/-- Exact all-stage readback for one canonical description family.  The
canonical low graphs themselves are not assumed to belong to the source:
their membership is proved by the existing separation theorem after the
uniform graph has supplied the exact bounded rows. -/
theoremₛ js_robust_typical_uniform_low_enumeration_exact_readback_l
    {ω S₄ source X R u C S T₀ D₀ K T term J
      tablePool tables valuePool : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X) (omegaMem : M.mem ω X)
    (htablePoolX : M.mem tablePool X) (htablesX : M.mem tables X)
    (hvaluePoolX : M.mem valuePool X)
    (tableFamily : Fn0_d S₄ tablePool tables)
    (description : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_canonical_description_data_d V
        ω source X R u C S T₀ D₀ K T term J sourceModel.1)
    (tableRows : ∀ stage hstage, ∃ table,
      Rd_entry_d stage table tables ∧
      Fn0_d ω valuePool table ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table ∧
      ∀ index value,
        Rd_entry_d index value (description stage hstage).lowEnum →
        Rd_entry_d index value table) :
    ∃ pairPool graph, M.mem pairPool X ∧ M.mem graph X ∧
      M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph ∧
      (∀ stage hstage, M.mem (description stage hstage).lowEnum X) ∧
      ∀ stage hstage index value,
        Rd_entry_d index value (description stage hstage).lowEnum ↔
        M.mem index ω ∧
          ∃ pair, KPair_d M pair stage index ∧ Rd_entry_d pair value graph := by
  obtain_dep ⟨pairPool, graph, hpairPoolX, hgraphX, hgraphRel, hgraph⟩ :=
    js_robust_typical_uniform_low_enumeration_graph_in_source_l V
      hω hX sourceModel theory hS₄X omegaMem htablePoolX htablesX
      hvaluePoolX
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨bound, hboundX, coordinates⟩ := algebra.envelope_l htablesX
  have hlowMem : ∀ stage hstage, M.mem (description stage hstage).lowEnum X := by
    intro stage hstage
    obtain_dep ⟨table, hstageTable, htableFn, htableFunction, hextends⟩ :=
      tableRows stage hstage
    have htableX : M.mem table X :=
      hX bound hboundX table (coordinates stage table hstageTable).2
    exact (js_robust_typical_low_enumeration_of_source_table_l V
      hω hX sourceModel theory omegaMem htableX htableFunction
      (description stage hstage).lowEnumFn hextends).1
  refine ⟨pairPool, graph, hpairPoolX, hgraphX, hgraphRel, hlowMem, ?_⟩
  intro stage hstage index value
  obtain_dep ⟨table, hstageTable, htableFn, _, hextends⟩ :=
    tableRows stage hstage
  have htablePool : M.mem table tablePool := (tableFamily.bound_l hstageTable).2
  constructor
  · intro hlow
    have hindexω : M.mem index ω :=
      ((description stage hstage).lowEnumFn.bound_l hlow).1
    obtain_dep ⟨pair, hpair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total stage index
    refine ⟨hindexω, pair, hpair, (hgraph pair stage index value hpair).mpr ?_⟩
    exact ⟨hstage, hindexω, (htableFn.bound_l (hextends index value hlow)).2,
      table, htablePool, hstageTable, hextends index value hlow⟩
  · rintro ⟨hindexω, pair, hpair, hrow⟩
    obtain_dep ⟨_, _, _, table', _, hstageTable', hindexValue⟩ :=
      (hgraph pair stage index value hpair).mp hrow
    have htableEq : table' = table :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) tableFamily).1.2 stage table' table hstageTable' hstageTable
    subst table'
    obtain_dep ⟨original, _, horiginal⟩ :=
      (description stage hstage).lowEnumFn.2.1 index hindexω
    have horiginalTable : Rd_entry_d index original table :=
      hextends index original horiginal
    have hvalueEq : original = value :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) htableFn).1.2 index original value horiginalTable hindexValue
    exact hvalueEq ▸ horiginal

/-- Actual-collapse consumer.  The same uniform source graph is retained at
every stage of `S₄`; the existing stationary selector only chooses the two
stages exposed to the downstream canonical-output consumer. -/
theoremₛ js_robust_typical_actual_collapse_uniform_low_enumeration_l
    {ω Ω S₄ Γ source X R u C S T₀ D₀ K T term J alpha
      tablePool lowEnumGraphs valuePool : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (hS₄ : Oc_stationary_d Ω S₄)
    (hS₄X : M.mem S₄ X) (omegaMem : M.mem ω X)
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel.1)
    (htablePoolX : M.mem tablePool X)
    (lowEnumTables : Fn0_d S₄ tablePool lowEnumGraphs)
    (lowEnumGraphsMem : M.mem lowEnumGraphs X)
    (valuePoolMem : M.mem valuePool X)
    (lowEnumGraph : ∀ stage, M.mem stage S₄ → M.Domain)
    (lowEnumGraphRow : ∀ stage hstage,
      Rd_entry_d stage (lowEnumGraph stage hstage) lowEnumGraphs)
    (lowEnumTableFunction : ∀ stage hstage,
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (lowEnumGraph stage hstage))
    (lowEnumTableFn : ∀ stage hstage,
      Fn0_d ω valuePool (lowEnumGraph stage hstage))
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
  have tableRows : ∀ stage hstage, ∃ table,
      Rd_entry_d stage table lowEnumGraphs ∧
      Fn0_d ω valuePool table ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table ∧
      ∀ index value,
        Rd_entry_d index value (collapseData stage hstage).description.lowEnum →
        Rd_entry_d index value table :=
    fun stage hstage => ⟨lowEnumGraph stage hstage, lowEnumGraphRow stage hstage,
      lowEnumTableFn stage hstage, lowEnumTableFunction stage hstage,
      lowEnumTableExtends stage hstage⟩
  obtain_dep ⟨pairPool, graph, hpairPoolX, hgraphX, hgraphRel, hlowMem, hread⟩ :=
    js_robust_typical_uniform_low_enumeration_exact_readback_l V
      hω hX sourceModel theory hS₄X omegaMem htablePoolX lowEnumGraphsMem
      valuePoolMem lowEnumTables
      (description := fun stage hstage => (collapseData stage hstage).description)
      (tableRows := tableRows)
  obtain_dep ⟨ξ, ν, hξ, hν, pair, hearlier, hlater, _, _⟩ :=
    js_robust_typical_actual_collapse_readback_pair_l V hΩ hS₄
      successor bound collapseData stageAlpha gammaTransitive carrierMem carrierNested
  exact ⟨pairPool, graph, ξ, ν, hξ, hν, pair, hearlier, hlater,
    hpairPoolX, hgraphX, hgraphRel, hlowMem, hread⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
