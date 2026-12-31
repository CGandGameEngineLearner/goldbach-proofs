import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentTraceSourceSeparation
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageCodeRealization


/-!
# Lemma 4.31: source provenance for the resident query graph

The resident-trace separation consumes the original query graph as an element
of the source.  This module removes that membership premise when a registered
source graph extends the original query rows.  Bounded source separation
recovers the original graph exactly; functionality, rather than an arbitrary
code-decoding assumption, rules out additional rows.

The registered graph may be a bounded original graph containing the actual
stage queries.  Producing that graph from the paper's expansion subcodes is a
separate condensation obligation and is not asserted here.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private noncomputable def js_robust_typical_resident_query_record_m {N : Nat}
    (rawPool queryGraph stage code : Term N) : Formula 1 N :=
  Formula.existsMem rawPool
    (.conj
      (kpair0_m code.weaken stage.weaken .newest)
      (rd_entry0_m stage.weaken .newest queryGraph.weaken))

private theorem js_robust_typical_resident_query_record_m_delta0_l {N : Nat}
    (rawPool queryGraph stage code : Term N) :
    (js_robust_typical_resident_query_record_m rawPool queryGraph stage code).IsDelta0 := by
  unfold js_robust_typical_resident_query_record_m
  exact .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

private noncomputable def js_robust_typical_resident_query_record_env
    (rawPool queryGraph : M.Domain) : Env M 2 :=
  ⟨Fin.cases rawPool (fun _ => queryGraph), fun _ => rawPool⟩

private noncomputable def js_robust_typical_resident_query_record_schema :
    BinarySchema 2 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_resident_query_record_m,
      kpair0_m, rd_entry0_m, Definitional.Formula.FreeClosed]]
    (js_robust_typical_resident_query_record_m
      (.bound 2) (.bound 3) (.bound 1) .newest)

private theorem js_robust_typical_resident_query_record_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_resident_query_record_schema.code.erase := by
  unfold js_robust_typical_resident_query_record_schema
  exact deltaₛ js_robust_typical_resident_query_record_m_delta0_l ..

private theoremₛ js_robust_typical_resident_query_record_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 2) (stage code : M.Domain) :
    js_robust_typical_resident_query_record_schema.denote ρ stage code ↔
      Js_robust_typical_stage_record_d (ρ.bound 0) (ρ.bound 1) stage code := by
  simp only [js_robust_typical_resident_query_record_schema, schema_eval,
    js_robust_typical_resident_query_record_m,
    Js_robust_typical_stage_record_d, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, kpair0_sat_l hZF.1, rd_entry0_sat_l hZF.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

private noncomputable def js_robust_typical_resident_query_decode_m {N : Nat}
    (recordPool codeTable decoder stage query : Term N) : Formula 1 N :=
  Formula.existsMem recordPool
    (.conj
      (rd_entry0_m stage.weaken .newest codeTable.weaken)
      (rd_entry0_m .newest query.weaken decoder.weaken))

private theorem js_robust_typical_resident_query_decode_m_delta0_l {N : Nat}
    (recordPool codeTable decoder stage query : Term N) :
    (js_robust_typical_resident_query_decode_m
      recordPool codeTable decoder stage query).IsDelta0 := by
  unfold js_robust_typical_resident_query_decode_m
  exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

private noncomputable def js_robust_typical_resident_query_decode_env
    (recordPool codeTable decoder : M.Domain) : Env M 4 :=
  ⟨Fin.cases recordPool (Fin.cases codeTable (Fin.cases decoder (fun _ => recordPool))),
    fun _ => recordPool⟩

private noncomputable def js_robust_typical_resident_query_decode_schema :
    BinarySchema 4 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_resident_query_decode_m,
      rd_entry0_m, Definitional.Formula.FreeClosed]]
    (js_robust_typical_resident_query_decode_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)

private theorem js_robust_typical_resident_query_decode_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_resident_query_decode_schema.code.erase := by
  unfold js_robust_typical_resident_query_decode_schema
  exact deltaₛ js_robust_typical_resident_query_decode_m_delta0_l ..

private theoremₛ js_robust_typical_resident_query_decode_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 4) (stage query : M.Domain) :
    js_robust_typical_resident_query_decode_schema.denote ρ stage query ↔
      ∃ code, M.mem code (ρ.bound 0) ∧
        Rd_entry_d stage code (ρ.bound 1) ∧
        Rd_entry_d code query (ρ.bound 2) := by
  simp only [js_robust_typical_resident_query_decode_schema, schema_eval,
    js_robust_typical_resident_query_decode_m,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    rd_entry0_sat_l hZF.1, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- Recover the original query graph inside the source from a registered
source graph that extends its actual rows.  The source graph need only be
bounded by `S × rawPool`; no full query coverage or arbitrary code readback is
assumed. -/
theoremₛ js_robust_typical_raw_queries_of_source_graph_l
    {ω S rawPool rawQueries queryGraph source X R : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS : M.mem S X) (hrawPoolX : M.mem rawPool X)
    (hqueryGraphX : M.mem queryGraph X)
    (hqueryGraphFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hExtends : ∀ stage query, Rd_entry_d stage query rawQueries →
      Rd_entry_d stage query queryGraph) :
    ∃ sourceQueries, M.mem sourceQueries X ∧
      Fn0_d S rawPool sourceQueries ∧ sourceQueries = rawQueries := by
  let ρ : Env M 1 := ⟨fun _ => queryGraph, fun _ => queryGraph⟩
  let φ : BinarySchema 1 :=
    { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  have hsat (stage query : M.Domain) : φ.denote ρ stage query ↔
      Rd_entry_d stage query queryGraph :=
    readₛ rd_entry0_sat_l (ZFC.models_zf_l V).1 ..
  obtain_dep ⟨sourceQueries, hsourceQueriesX, relation, spec⟩ :=
    sc_relation_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      (by
        simp only [schema_read, φ]
        exact rd_entry0_delta_l ..)
      ρ (fun _ => hqueryGraphX) hS hrawPoolX
  have hexact (stage query : M.Domain) : Rd_entry_d stage query rawQueries ↔
      M.mem stage S ∧ Rd_entry_d stage query queryGraph := by
    constructor
    · intro entry
      exact ⟨(hQueries.bound_l entry).1, hExtends stage query entry⟩
    · rintro ⟨hstage, entry⟩
      obtain_dep ⟨original, _, originalEntry⟩ := hQueries.2.1 stage hstage
      have heq : original = query := hqueryGraphFunction.2 stage original query
        (hExtends stage original originalEntry) entry
      exact heq ▸ originalEntry
  have hsame : rawQueries = sourceQueries :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hQueries).1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 relation
      (fun stage query => by
        constructor
        · intro entry
          have hrow := (hexact stage query).mp entry
          exact (spec stage query).mpr
            ⟨hrow.1, (hQueries.bound_l entry).2, (hsat stage query).mpr hrow.2⟩
        · intro entry
          obtain_dep ⟨hstage, _, hread⟩ := (spec stage query).mp entry
          exact (hexact stage query).mpr ⟨hstage, (hsat stage query).mp hread⟩)
  have hsourceFn : Fn0_d S rawPool sourceQueries := hsame ▸ hQueries
  exact ⟨sourceQueries, hsourceQueriesX, hsourceFn, hsame.symm⟩

/-- Construct the finite `(stage, query)` records from the actual query rows,
build their second-coordinate decoder by bounded source uniformization, and
collect the decoded rows back into the source.  Every code is an actual record
of a stage and a registered query-graph row; no free-standing code readback
hypothesis is used. -/
theoremₛ js_robust_typical_raw_queries_of_stage_query_records_l
    {ω S rawPool rawQueries queryGraph source X R : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS : M.mem S X) (hrawPoolX : M.mem rawPool X)
    (hqueryGraphX : M.mem queryGraph X)
    (hqueryGraphFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hExtends : ∀ stage query, Rd_entry_d stage query rawQueries →
      Rd_entry_d stage query queryGraph) :
    ∃ (recordPool codeTable decoder sourceQueries : M.Domain),
      M.mem recordPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) recordPool S rawPool ∧
      M.mem codeTable X ∧ Fn0_d S recordPool codeTable ∧
      (∀ stage code, Rd_entry_d stage code codeTable ↔
        M.mem stage S ∧
          Js_robust_typical_stage_record_d rawPool queryGraph stage code) ∧
      M.mem decoder X ∧ Fn0_d recordPool rawPool decoder ∧
      (∀ code query, Rd_entry_d code query decoder ↔
        ∃ stage, M.mem stage S ∧ M.mem query rawPool ∧
          KPair_d M code stage query) ∧
      M.mem sourceQueries X ∧ Fn0_d S rawPool sourceQueries ∧
      sourceQueries = rawQueries := by
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨recordPool, hrecordPoolX, hrecordPool⟩ :=
    algebra.product S rawPool hS hrawPoolX
  obtain_dep ⟨decoder, hdecoderX, hdecoderFn, hdecoderRead⟩ :=
    js_robust_typical_stage_record_decoder_l V
      hω hX sourceModel theory hS hrawPoolX hrecordPoolX hrecordPool
  let ρ₁ := js_robust_typical_resident_query_record_env rawPool queryGraph
  let φ₁ := js_robust_typical_resident_query_record_schema
  have hρ₁ : ∀ index, M.mem (ρ₁.bound index) X :=
    Fin.cases hrawPoolX (fun _ => hqueryGraphX)
  have hsat₁ (stage code : M.Domain) : φ₁.denote ρ₁ stage code ↔
      Js_robust_typical_stage_record_d rawPool queryGraph stage code :=
    js_robust_typical_resident_query_record_schema_sat_l (ZFC.models_zf_l V) ρ₁ stage code
  have htotal : ∀ stage, M.mem stage S →
      ∃ code, M.mem code recordPool ∧ φ₁.denote ρ₁ stage code := by
    intro stage hstage
    obtain_dep ⟨query, hquery, hrow⟩ := hQueries.2.1 stage hstage
    obtain_dep ⟨code, hcode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total stage query
    refine ⟨code, (hrecordPool code).mpr ⟨stage, hstage, query, hquery, hcode⟩, ?_⟩
    exact (hsat₁ stage code).mpr
      ⟨query, hquery, hcode, hExtends stage query hrow⟩
  obtain_dep ⟨codeTable, hcodeTableX, hcodeTableFn, hcodeTableRows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ₁
      js_robust_typical_resident_query_record_schema_delta0_l ρ₁ hρ₁
      hS hrecordPoolX htotal
  have hcodeTableRead : ∀ stage code, Rd_entry_d stage code codeTable ↔
      M.mem stage S ∧
        Js_robust_typical_stage_record_d rawPool queryGraph stage code := by
    intro stage code
    constructor
    · intro hrow
      exact ⟨(hcodeTableFn.bound_l hrow).1,
        (hsat₁ stage code).mp (hcodeTableRows stage code hrow)⟩
    · rintro ⟨hstage, hrecord⟩
      obtain_dep ⟨code', _, hrow'⟩ := hcodeTableFn.2.1 stage hstage
      obtain_dep ⟨query, _, hpair, hgraph⟩ := hrecord
      obtain_dep ⟨query', _, hpair', hgraph'⟩ := (hsat₁ stage code').mp (hcodeTableRows stage code' hrow')
      have hqueryEq : query' = query :=
        hqueryGraphFunction.2 stage query' query hgraph' hgraph
      subst query'
      have hcodeEq : code' = code := kpair_unique_l M (ZFC.models_zf_l V).1 hpair' hpair
      exact hcodeEq ▸ hrow'
  let ρ₂ := js_robust_typical_resident_query_decode_env recordPool codeTable decoder
  let φ₂ := js_robust_typical_resident_query_decode_schema
  have hρ₂ : ∀ index, M.mem (ρ₂.bound index) X := by
    intro index
    exact Fin.cases (motive := fun i => M.mem (ρ₂.bound i) X) hrecordPoolX
      (fun i => Fin.cases (motive := fun j => M.mem (ρ₂.bound j.succ) X)
        hcodeTableX (fun j => Fin.cases (motive := fun k => M.mem (ρ₂.bound k.succ.succ) X)
          hdecoderX (fun _ => hrecordPoolX) j) i) index
  have hsat₂ (stage query : M.Domain) : φ₂.denote ρ₂ stage query ↔
      ∃ code, M.mem code recordPool ∧
        Rd_entry_d stage code codeTable ∧ Rd_entry_d code query decoder :=
    js_robust_typical_resident_query_decode_schema_sat_l (ZFC.models_zf_l V) ρ₂ stage query
  obtain_dep ⟨sourceQueries, hsourceQueriesX, relation, spec⟩ :=
    sc_relation_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ₂
      js_robust_typical_resident_query_decode_schema_delta0_l ρ₂ hρ₂
      hS hrawPoolX
  have hexact (stage query : M.Domain) :
      Rd_entry_d stage query rawQueries ↔ Rd_entry_d stage query sourceQueries := by
    constructor
    · intro hrow
      have hstage : M.mem stage S := (hQueries.bound_l hrow).1
      have hquery : M.mem query rawPool := (hQueries.bound_l hrow).2
      obtain_dep ⟨code, hcode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total stage query
      have hcodeMem : M.mem code recordPool :=
        (hrecordPool code).mpr ⟨stage, hstage, query, hquery, hcode⟩
      have hcodeRow : Rd_entry_d stage code codeTable :=
        (hcodeTableRead stage code).mpr
          ⟨hstage, query, hquery, hcode, hExtends stage query hrow⟩
      have hdecodeRow : Rd_entry_d code query decoder :=
        (hdecoderRead code query).mpr ⟨stage, hstage, hquery, hcode⟩
      exact (spec stage query).mpr
        ⟨hstage, hquery, (hsat₂ stage query).mpr
          ⟨code, hcodeMem, hcodeRow, hdecodeRow⟩⟩
    · intro hrow
      obtain_dep ⟨hstage, hquery, hdecoded⟩ := (spec stage query).mp hrow
      obtain_dep ⟨code, _, hcodeRow, hdecodeRow⟩ := (hsat₂ stage query).mp hdecoded
      obtain_dep ⟨stage', _, _, hpair⟩ := (hdecoderRead code query).mp hdecodeRow
      obtain_dep ⟨_, queryG, _, hpairG, hgraphG⟩ := (hcodeTableRead stage code).mp hcodeRow
      have hqueryEq : queryG = query := (kpair_injective_l M hpairG hpair).2
      have hgraph : Rd_entry_d stage query queryGraph := hqueryEq ▸ hgraphG
      obtain_dep ⟨original, _, originalEntry⟩ := hQueries.2.1 stage hstage
      have horiginalEq : original = query := hqueryGraphFunction.2 stage original query
        (hExtends stage original originalEntry) hgraph
      exact horiginalEq ▸ originalEntry
  have hsame : rawQueries = sourceQueries :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hQueries).1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 relation hexact
  have hsourceFn : Fn0_d S rawPool sourceQueries := hsame ▸ hQueries
  exact ⟨recordPool, codeTable, decoder, sourceQueries,
    hrecordPoolX, hrecordPool, hcodeTableX, hcodeTableFn, hcodeTableRead,
    hdecoderX, hdecoderFn, hdecoderRead,
    hsourceQueriesX, hsourceFn, hsame.symm⟩

/-- The Round 106 resident-trace separation with its query-graph membership
premise replaced by finite records of the actual stage queries.  The records
and their decoder are constructed inside the source, and the returned set is
still equal to the same original `trace`. -/
theoremₛ js_robust_typical_resident_trace_source_of_stage_query_records_l
    {ω source X R S rawPool rawQueries queryGraph base pairSpace colours
      stage trace : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hωX : M.mem ω X) (hS : M.mem S X)
    (hpairSpaceX : M.mem pairSpace X)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hrawPoolX : M.mem rawPool X)
    (hqueryGraphX : M.mem queryGraph X)
    (hqueryGraphFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hExtends : ∀ stage query, Rd_entry_d stage query rawQueries →
      Rd_entry_d stage query queryGraph)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hstageColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours) :
    ∃ residentTrace, M.mem residentTrace X ∧ residentTrace = trace ∧
      (∀ z, M.mem z residentTrace ↔ M.mem z trace) ∧
      (∀ z, M.mem z residentTrace ↔
        M.mem z base ∧ ∃ q, M.mem q rawPool ∧
          Rd_entry_d stage q rawQueries ∧ M.mem z q) := by
  obtain_dep ⟨_, _, _, sourceQueries, _, _, _, _, _, _, _, _,
    hsourceQueriesX, hsourceQueriesFn, hsame⟩ :=
    js_robust_typical_raw_queries_of_stage_query_records_l V
      hω hX sourceModel theory hS hrawPoolX hqueryGraphX hqueryGraphFunction
      hQueries hExtends
  rw [hsame] at hsourceQueriesX hsourceQueriesFn
  exact js_robust_typical_resident_trace_source_l V
    hω hX sourceModel theory hωX hpairSpaceX hBase hsourceQueriesX
    hsourceQueriesFn hColourRead hstageColour

/-- End-to-end consumer of the source-graph provenance.  The actual stationary
trace supplies the same low-row payload as in Round 106, but the query graph
used by the resident separation is recovered from registered source rows. -/
theoremₛ js_robust_typical_raw_trace_same_payload_subdomain_of_source_graph_l
    {ω Ω S S₄ D X U T K terms params Qparams rawQueries rawPool queryGraph base
      pairSpace colours trace input source R : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hωX : M.mem ω X) (hS : M.mem S X) (hS₄X : M.mem S₄ X)
    (hDX : M.mem D X) (hpairSpaceX : M.mem pairSpace X)
    (hinputX : M.mem input X) (hinputD : M.mem input D)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S Qparams params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hrawPoolX : M.mem rawPool X)
    (hqueryGraphX : M.mem queryGraph X)
    (hqueryGraphFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hExtends : ∀ stage query, Rd_entry_d stage query rawQueries →
      Rd_entry_d stage query queryGraph)
    (hColourRead : ∀ stage colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage colour colours ↔
      M.mem stage S ∧ Js_robust_typical_restriction_d base rawQueries stage colour)
    (hQuerySpec : ∀ stage q, M.mem stage S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries stage q)
    (hconstant : ∀ stage, M.mem stage S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours)
    (stage : M.Domain) (hstage : M.mem stage S₄) :
    ∃ (lowGraph payloadPool stagePayloads : M.Domain),
      M.mem lowGraph X ∧
      (∀ n θ, Rd_entry_d n θ lowGraph ↔
        M.mem n ω ∧ M.mem θ D ∧
          ∃ p, M.mem p pairSpace ∧ (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes p θ input ∧
            M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p trace) ∧
      M.mem input Ω ∧ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U input ∧
      M.mem payloadPool X ∧ M.mem lowGraph payloadPool ∧
      M.mem stagePayloads X ∧ Fn0_d S₄ payloadPool stagePayloads ∧
      (∀ stage payload, Rd_entry_d stage payload stagePayloads ↔
        M.mem stage S₄ ∧ payload = lowGraph) ∧
      ∀ stage, M.mem stage S₄ →
        ∀ q w d, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage q rawQueries →
          Rd_entry_d stage w params → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w →
          ∀ n term θ, Rd_entry_d n term terms → Rd_entry_d n d w →
            (Rd_entry_d n θ lowGraph ↔
              M.mem n ω ∧ M.mem θ D ∧
                Js_gap_term_value_d V ω T K term input d θ) := by
  obtain_dep ⟨sourceQueries, hsourceQueriesX, hsourceQueriesFn, hsame⟩ :=
    js_robust_typical_raw_queries_of_source_graph_l V
      hω hX sourceModel theory hS hrawPoolX hqueryGraphX hqueryGraphFunction
      hQueries hExtends
  rw [hsame] at hsourceQueriesX hsourceQueriesFn
  exact js_robust_typical_raw_trace_same_payload_subdomain_of_source_colour_l V
    hω hX sourceModel theory hωX hS₄X hDX hpairSpaceX
    hinputX hinputD hD hTerms hParams hPair hBase hColourRead hQuerySpec
    hsourceQueriesX hsourceQueriesFn hconstant stage hstage

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
