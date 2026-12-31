import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalTraceStationaryBound


/-!
# Lemma 4.31: source-local payloads from the actual bounded trace

This producer starts from the actual `R^ν` trace used in the S3-to-S4
stationary argument.  It does not take a pre-existing low-enumeration graph,
a stage-to-low-enumeration table, or a full-coverage assertion as input.

The trace is first materialized as a source-owned relation on `ω × D × D`.
A second bounded separation fixes the input coordinate and produces a
source-owned low-row graph on `ω × D`.  The exact raw-query readback then
identifies each row with the corresponding functional-term value.  On the
stationary same-colour domain, one such graph is reused at every stage and
packaged by a constant outer stage graph.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Raw rows of the actual bounded trace.  The code is an element of the
trace set, so this predicate is delta-zero and uses no low-enumeration graph. -/
def Js_robust_typical_raw_trace_row_d
    (ω pairSpace trace n p : M.Domain) : Prop :=
  M.mem n ω ∧ M.mem p pairSpace ∧
    ∃ code, M.mem code trace ∧ KPair_d M code n p

private noncomputable def js_robust_typical_raw_trace_row_m {N : Nat}
    (ω pairSpace trace n p : Term N) : Formula 1 N :=
  .conj (.mem n ω)
    (.conj (.mem p pairSpace)
      (Formula.existsMem trace (kpair0_m .newest n.weaken p.weaken)))

private theorem js_robust_typical_raw_trace_row_m_delta0_l {N : Nat}
    (ω pairSpace trace n p : Term N) :
    (js_robust_typical_raw_trace_row_m ω pairSpace trace n p).IsDelta0 := by
  unfold js_robust_typical_raw_trace_row_m
  exact .conj (.mem _ _)
    (.conj (.mem _ _) (.existsMem _ (kpair0_delta_l ..)))

private noncomputable def js_robust_typical_raw_trace_row_env
    (ω pairSpace trace : M.Domain) : Env M 3 :=
  ⟨Fin.cases ω (Fin.cases pairSpace (fun _ => trace)), fun _ => trace⟩

private noncomputable def js_robust_typical_raw_trace_row_schema :
    BinarySchema 3 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_raw_trace_row_m, kpair0_m,
      Definitional.Formula.FreeClosed]]
    (js_robust_typical_raw_trace_row_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)

private theorem js_robust_typical_raw_trace_row_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_raw_trace_row_schema.code.erase := by
  unfold js_robust_typical_raw_trace_row_schema
  exact deltaₛ js_robust_typical_raw_trace_row_m_delta0_l ..

private theoremₛ js_robust_typical_raw_trace_row_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 3) (n p : M.Domain) :
    js_robust_typical_raw_trace_row_schema.denote ρ n p ↔
      Js_robust_typical_raw_trace_row_d
        (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) n p := by
  apply (BinarySchema.read_open _ _ ρ n p).trans
  simp only [js_robust_typical_raw_trace_row_m,
    Js_robust_typical_raw_trace_row_d, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff,
    kpair0_sat_l hZF.1, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- Materialize the actual trace as a source-owned relation.  This is the
first concrete closure step: no canonical low enumeration is presupposed. -/
theoremₛ js_robust_typical_raw_trace_graph_l
    {ω pairSpace trace source X R : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hωX : M.mem ω X) (hpairSpaceX : M.mem pairSpace X)
    (htraceX : M.mem trace X) :
    ∃ traceGraph, M.mem traceGraph X ∧
      ∀ n p, Rd_entry_d n p traceGraph ↔
        Js_robust_typical_raw_trace_row_d ω pairSpace trace n p := by
  let ρ := js_robust_typical_raw_trace_row_env ω pairSpace trace
  let φ := js_robust_typical_raw_trace_row_schema
  have hρ : ∀ index, M.mem (ρ.bound index) X :=
    Fin.cases hωX (Fin.cases hpairSpaceX (fun _ => htraceX))
  have hsat (n p : M.Domain) : φ.denote ρ n p ↔
      Js_robust_typical_raw_trace_row_d ω pairSpace trace n p :=
    js_robust_typical_raw_trace_row_schema_sat_l (ZFC.models_zf_l V) ρ n p
  obtain_dep ⟨traceGraph, htraceGraphX, _, htraceGraph⟩ :=
    sc_relation_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      js_robust_typical_raw_trace_row_schema_delta0_l ρ hρ hωX hpairSpaceX
  refine ⟨traceGraph, htraceGraphX, ?_⟩
  intro n p
  constructor
  · intro row
    exact (hsat n p).mp ((htraceGraph n p).mp row).2.2
  · intro shape
    exact (htraceGraph n p).mpr ⟨shape.1, shape.2.1, (hsat n p).mpr shape⟩

/-- A low row obtained by fixing the input coordinate of the actual trace.
The witness `p` codes the pair of the output and the fixed input. -/
def Js_robust_typical_raw_trace_low_row_d
    (ω D pairSpace traceGraph input n θ : M.Domain) : Prop :=
  M.mem n ω ∧ M.mem θ D ∧
    ∃ p, M.mem p pairSpace ∧ KPair_d M p θ input ∧
      Rd_entry_d n p traceGraph

private noncomputable def js_robust_typical_raw_trace_low_row_m {N : Nat}
    (ω D pairSpace traceGraph input n θ : Term N) : Formula 1 N :=
  .conj (.mem n ω)
    (.conj (.mem θ D)
      (Formula.existsMem pairSpace
        (.conj
          (kpair0_m .newest θ.weaken input.weaken)
          (rd_entry0_m n.weaken .newest traceGraph.weaken))))

private theorem js_robust_typical_raw_trace_low_row_m_delta0_l {N : Nat}
    (ω D pairSpace traceGraph input n θ : Term N) :
    (js_robust_typical_raw_trace_low_row_m ω D pairSpace traceGraph input n θ).IsDelta0 := by
  unfold js_robust_typical_raw_trace_low_row_m
  exact .conj (.mem _ _) (.conj (.mem _ _)
    (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))

private noncomputable def js_robust_typical_raw_trace_low_row_env
    (ω D pairSpace traceGraph input : M.Domain) : Env M 5 :=
  ⟨Fin.cases ω (Fin.cases D (Fin.cases pairSpace
    (Fin.cases traceGraph (fun _ => input)))), fun _ => input⟩

private noncomputable def js_robust_typical_raw_trace_low_row_schema :
    BinarySchema 5 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_raw_trace_low_row_m, kpair0_m, rd_entry0_m,
      Definitional.Formula.FreeClosed]]
    (js_robust_typical_raw_trace_low_row_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)

private theorem js_robust_typical_raw_trace_low_row_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_raw_trace_low_row_schema.code.erase := by
  unfold js_robust_typical_raw_trace_low_row_schema
  exact deltaₛ js_robust_typical_raw_trace_low_row_m_delta0_l ..

private theoremₛ js_robust_typical_raw_trace_low_row_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 5) (n θ : M.Domain) :
    js_robust_typical_raw_trace_low_row_schema.denote ρ n θ ↔
      Js_robust_typical_raw_trace_low_row_d
        (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) n θ := by
  apply (BinarySchema.read_open _ _ ρ n θ).trans
  simp only [js_robust_typical_raw_trace_low_row_m,
    Js_robust_typical_raw_trace_low_row_d, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff,
    kpair0_sat_l hZF.1, rd_entry0_sat_l hZF.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- Produce the source-owned low-row graph on the fixed `Def^W` carrier.
The graph is bounded by `ω × D`; totality and equality with a separately named
canonical low enumeration are not asserted here. -/
theoremₛ js_robust_typical_raw_trace_low_graph_shape_l
    {ω D pairSpace traceGraph input source X R : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hωX : M.mem ω X) (hDX : M.mem D X)
    (hpairSpaceX : M.mem pairSpace X) (htraceGraphX : M.mem traceGraph X)
    (hinputX : M.mem input X) :
    ∃ lowGraph, M.mem lowGraph X ∧
      ∀ n θ, Rd_entry_d n θ lowGraph ↔
        Js_robust_typical_raw_trace_low_row_d
          ω D pairSpace traceGraph input n θ := by
  let ρ := js_robust_typical_raw_trace_low_row_env ω D pairSpace traceGraph input
  let φ := js_robust_typical_raw_trace_low_row_schema
  have hρ : ∀ index, M.mem (ρ.bound index) X :=
    Fin.cases hωX (Fin.cases hDX (Fin.cases hpairSpaceX
      (Fin.cases htraceGraphX (fun _ => hinputX))))
  have hsat (n θ : M.Domain) : φ.denote ρ n θ ↔
      Js_robust_typical_raw_trace_low_row_d
        ω D pairSpace traceGraph input n θ :=
    js_robust_typical_raw_trace_low_row_schema_sat_l (ZFC.models_zf_l V) ρ n θ
  obtain_dep ⟨lowGraph, hlowGraphX, _, hlowGraph⟩ :=
    sc_relation_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      js_robust_typical_raw_trace_low_row_schema_delta0_l ρ hρ hωX hDX
  refine ⟨lowGraph, hlowGraphX, ?_⟩
  intro n θ
  constructor
  · intro row
    exact (hsat n θ).mp ((hlowGraph n θ).mp row).2.2
  · intro shape
    exact (hlowGraph n θ).mpr ⟨shape.1, shape.2.1, (hsat n θ).mpr shape⟩

/-- Direct readback from the produced low-row graph to the actual trace row at
the fixed input.  This is the stage-graph correspondence before any Skolem-term
decoding is used. -/
theoremₛ js_robust_typical_raw_trace_low_graph_stage_readback_l
    {ω D pairSpace traceGraph lowGraph trace input : M.Domain}
    (hlowShape : ∀ index value, Rd_entry_d index value lowGraph ↔
      Js_robust_typical_raw_trace_low_row_d
        ω D pairSpace traceGraph input index value)
    (htraceRead : ∀ index p, Rd_entry_d index p traceGraph ↔
      Js_robust_typical_raw_trace_row_d ω pairSpace trace index p) :
    ∀ n θ, Rd_entry_d n θ lowGraph ↔
      M.mem n ω ∧ M.mem θ D ∧
        ∃ p, M.mem p pairSpace ∧ (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes p θ input ∧
          M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p trace := by
  intro n θ
  constructor
  · intro hlow
    obtain_dep ⟨hnω, hθD, p, hpPair, hpθinput, htraceRow⟩ :=
      (hlowShape n θ).mp hlow
    obtain_dep ⟨_, _, code, hcodeTrace, hcode⟩ :=
      (htraceRead n p).mp htraceRow
    exact ⟨hnω, hθD, p, hpPair, hpθinput, code, hcode, hcodeTrace⟩
  · rintro ⟨hnω, hθD, p, hpPair, hpθinput, code, hcode, hcodeTrace⟩
    have htraceRow : Rd_entry_d n p traceGraph :=
      (htraceRead n p).mpr ⟨hnω, hpPair, code, hcodeTrace, hcode⟩
    exact (hlowShape n θ).mpr ⟨hnω, hθD, p, hpPair, hpθinput, htraceRow⟩

/-- Concrete matrix readback for the produced low-row graph.  The actual raw
query specification is used in both directions; functionality of the term,
parameter, and assignment tables identifies the existential decoders with the
actual term row and assignment supplied by the selected stage. -/
theoremₛ js_robust_typical_raw_trace_low_graph_readback_l
    {ω S D T K terms params Qparams rawQueries base pairSpace colours
      traceGraph lowGraph trace input w d ν : M.Domain}
    (hTerms : Fn0_d ω T terms)
    (hParams : Fn0_d S Qparams params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourRead : ∀ stage colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage colour colours ↔
      M.mem stage S ∧ Js_robust_typical_restriction_d base rawQueries stage colour)
    (hQuerySpec : ∀ stage q, M.mem stage S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries stage q)
    (hstageColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν trace colours)
    (hstageQuery : ∃ q, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν q rawQueries)
    (hstageParam : Rd_entry_d ν w params)
    (hassignFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w)
    (hinputD : M.mem input D)
    (hlowShape : ∀ index value, Rd_entry_d index value lowGraph ↔
      Js_robust_typical_raw_trace_low_row_d
        ω D pairSpace traceGraph input index value)
    (htraceRead : ∀ index p, Rd_entry_d index p traceGraph ↔
      Js_robust_typical_raw_trace_row_d ω pairSpace trace index p) :
    ∀ n term θ, Rd_entry_d n term terms → Rd_entry_d n d w →
      (Rd_entry_d n θ lowGraph ↔
        M.mem n ω ∧ M.mem θ D ∧
          Js_gap_term_value_d V ω T K term input d θ) := by
  intro n term θ htermRow hassignRow
  constructor
  · intro hlow
    obtain_dep ⟨hnω, hθD, p, hpPair, hpθinput, htraceRow⟩ :=
      (hlowShape n θ).mp hlow
    obtain_dep ⟨_, _, code, hcodeTrace, hcode⟩ :=
      (htraceRead n p).mp htraceRow
    have hnp : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p trace := ⟨code, hcode, hcodeTrace⟩
    have hread := js_robust_typical_colour_exact_readback_l V
      (n := n) (p := p) (θ := θ) (μ := input)
      hTerms hPair hBase hColourRead hQuerySpec hstageColour hpθinput
    obtain_dep ⟨_, _, term', d', w', q, hq, hterm', hw', hd', hvalue⟩ :=
      hread.mp hnp
    have htermEq : term' = term :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).1.2 n term' term hterm' htermRow
    have hwEq : w' = w :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hParams).1.2 ν w' w hw' hstageParam
    subst w'
    have hdEq : d' = d :=
      hassignFunction.2 n d' d hd' hassignRow
    subst term'
    subst d'
    exact ⟨hnω, hθD, hvalue⟩
  · rintro ⟨hnω, hθD, hvalue⟩
    obtain_dep ⟨p, hpθinput⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total θ input
    have hpPair : M.mem p pairSpace :=
      (hPair p).mpr ⟨θ, hθD, input, hinputD, hpθinput⟩
    obtain_dep ⟨q, hq⟩ := hstageQuery
    have hνS : M.mem ν S := ((hColourRead ν trace).mp hstageColour).1
    have hnpq : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p q :=
      (hQuerySpec ν q hνS hq n p θ input hpθinput).mpr
        ⟨term, d, w, htermRow, hstageParam, hassignRow, hvalue⟩
    obtain_dep ⟨code, hcode, hcodeq⟩ := hnpq
    have hcodeBase : M.mem code base :=
      (hBase code).mpr ⟨n, hnω, p, hpPair, hcode⟩
    have hrestrict := ((hColourRead ν trace).mp hstageColour).2
    have hcodeTrace : M.mem code trace :=
      (hrestrict code).mpr ⟨hcodeBase, q, hq, hcodeq⟩
    have htraceRow : Rd_entry_d n p traceGraph :=
      (htraceRead n p).mpr ⟨hnω, hpPair, code, hcodeTrace, hcode⟩
    exact (hlowShape n θ).mpr ⟨hnω, hθD, p, hpPair, hpθinput, htraceRow⟩

private noncomputable def js_robust_typical_constant_payload_row_m {N : Nat}
    (stageDomain payload stage value : Term N) : Formula 1 N :=
  .conj (.mem stage stageDomain)
    (Formula.extensionalEq value payload)

private theorem js_robust_typical_constant_payload_row_m_delta0_l {N : Nat}
    (stageDomain payload stage value : Term N) :
    (js_robust_typical_constant_payload_row_m stageDomain payload stage value).IsDelta0 := by
  unfold js_robust_typical_constant_payload_row_m
  exact .conj (.mem _ _) (.atom ..)

private noncomputable def js_robust_typical_constant_payload_row_env
    (stageDomain payload : M.Domain) : Env M 2 :=
  ⟨Fin.cases stageDomain (fun _ => payload), fun _ => payload⟩

private noncomputable def js_robust_typical_constant_payload_row_schema :
    BinarySchema 2 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_constant_payload_row_m,
      Definitional.Formula.FreeClosed]]
    (js_robust_typical_constant_payload_row_m
      (.bound 2) (.bound 3) (.bound 1) .newest)

private theorem js_robust_typical_constant_payload_row_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_constant_payload_row_schema.code.erase := by
  unfold js_robust_typical_constant_payload_row_schema
  exact deltaₛ js_robust_typical_constant_payload_row_m_delta0_l ..

private theoremₛ js_robust_typical_constant_payload_row_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 2) (stage value : M.Domain) :
    js_robust_typical_constant_payload_row_schema.denote ρ stage value ↔
      M.mem stage (ρ.bound 0) ∧ value = ρ.bound 1 := by
  apply (BinarySchema.read_open _ _ ρ stage value).trans
  simp only [js_robust_typical_constant_payload_row_m,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq hZF.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- Package one produced payload as a constant source-owned outer stage graph.
The pool is supplied by the caller after the payload has been produced. -/
theoremₛ js_robust_typical_constant_payload_stage_graph_l
    {ω stageDomain payload payloadPool source X R : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hstageDomainX : M.mem stageDomain X) (hpayloadX : M.mem payload X)
    (hpayloadPoolX : M.mem payloadPool X) (hpayloadPool : M.mem payload payloadPool) :
    ∃ stagePayloads, M.mem stagePayloads X ∧
      Fn0_d stageDomain payloadPool stagePayloads ∧
      ∀ stage value, Rd_entry_d stage value stagePayloads ↔
        M.mem stage stageDomain ∧ value = payload := by
  let ρ := js_robust_typical_constant_payload_row_env stageDomain payload
  let φ := js_robust_typical_constant_payload_row_schema
  have hρ : ∀ index, M.mem (ρ.bound index) X :=
    Fin.cases hstageDomainX (fun _ => hpayloadX)
  have hsat (stage value : M.Domain) : φ.denote ρ stage value ↔
      M.mem stage stageDomain ∧ value = payload :=
    js_robust_typical_constant_payload_row_schema_sat_l (ZFC.models_zf_l V) ρ stage value
  obtain_dep ⟨stagePayloads, hstagePayloadsX, hstagePayloadsFn, hrows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      js_robust_typical_constant_payload_row_schema_delta0_l ρ hρ
      hstageDomainX hpayloadPoolX
      (fun stage hstage => ⟨payload, hpayloadPool,
        (hsat stage payload).mpr ⟨hstage, rfl⟩⟩)
  refine ⟨stagePayloads, hstagePayloadsX, hstagePayloadsFn, ?_⟩
  intro stage value
  constructor
  · intro hrow
    exact (hsat stage value).mp (hrows stage value hrow)
  · rintro ⟨hstage, hvalue⟩
    obtain_dep ⟨payload', _, hrow'⟩ := hstagePayloadsFn.2.1 stage hstage
    have hpayload' : payload' = payload := ((hsat stage payload').mp (hrows stage payload' hrow')).2
    subst payload'
    rw [hvalue]
    exact hrow'

/-- Stage keys are unique because the outer payload assignment is functional.
This statement says nothing about injectivity in the payload coordinate. -/
theoremₛ js_robust_typical_bounded_payload_stage_key_unique_l
    {stageDomain payloadPool payloadGraph stage payload₁ payload₂ : M.Domain}
    (hpayloadGraph : Fn0_d stageDomain payloadPool payloadGraph)
    (hrow₁ : Rd_entry_d stage payload₁ payloadGraph)
    (hrow₂ : Rd_entry_d stage payload₂ payloadGraph) :
    payload₁ = payload₂ := by
  obtain ⟨hstage, hvalue₁⟩ := hpayloadGraph.bound_l hrow₁
  exact hpayloadGraph.2.2 stage hstage payload₁ hvalue₁ payload₂
    (hpayloadGraph.bound_l hrow₂).2 hrow₁ hrow₂

/-- A permitted repetition of one payload at two distinct stage keys. -/
def Js_robust_typical_bounded_payload_repetition_d
    (stage₁ stage₂ payload payloadGraph : M.Domain) : Prop :=
  stage₁ ≠ stage₂ ∧
    Rd_entry_d stage₁ payload payloadGraph ∧
    Rd_entry_d stage₂ payload payloadGraph

/-- The constant outer graph realizes payload repetition at every pair of
distinct stages.  No payload-injectivity hypothesis is used. -/
theoremₛ js_robust_typical_bounded_payload_constant_repetition_l
    {stageDomain payload payloadGraph stage₁ stage₂ : M.Domain}
    (hpayloadGraphRead : ∀ stage value,
      Rd_entry_d stage value payloadGraph ↔
        M.mem stage stageDomain ∧ value = payload)
    (hstage₁ : M.mem stage₁ stageDomain)
    (hstage₂ : M.mem stage₂ stageDomain)
    (hstageNe : stage₁ ≠ stage₂) :
    Js_robust_typical_bounded_payload_repetition_d
      stage₁ stage₂ payload payloadGraph := by
  exact ⟨hstageNe,
    (hpayloadGraphRead stage₁ payload).mpr ⟨hstage₁, rfl⟩,
    (hpayloadGraphRead stage₂ payload).mpr ⟨hstage₂, rfl⟩⟩

/-- End-to-end producer for a consumable same-payload subdomain.  The actual
stationary trace supplies one common low-row graph on the fixed `Def^W`
carrier.  A constant outer graph retains every stage key, and the raw-query
readback gives the concrete functional-term row at each selected stage. -/
theoremₛ js_robust_typical_raw_trace_same_payload_subdomain_l
    {ω Ω S S₄ D X U T K terms params Qparams rawQueries base pairSpace colours
      trace input source R : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hωX : M.mem ω X) (hS₄X : M.mem S₄ X) (hDX : M.mem D X)
    (hpairSpaceX : M.mem pairSpace X) (htraceX : M.mem trace X)
    (hinputX : M.mem input X) (hinputD : M.mem input D)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S Qparams params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourRead : ∀ stage colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage colour colours ↔
      M.mem stage S ∧ Js_robust_typical_restriction_d base rawQueries stage colour)
    (hQuerySpec : ∀ stage q, M.mem stage S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries stage q)
    (hconstant : ∀ stage, M.mem stage S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours) :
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
  obtain_dep ⟨traceGraph, htraceGraphX, htraceRead⟩ :=
    js_robust_typical_raw_trace_graph_l V hω hX sourceModel theory
      hωX hpairSpaceX htraceX
  obtain_dep ⟨lowGraph, hlowGraphX, hlowShape⟩ :=
    js_robust_typical_raw_trace_low_graph_shape_l V hω hX sourceModel theory
      hωX hDX hpairSpaceX htraceGraphX hinputX
  have hlowStageRead :=
    js_robust_typical_raw_trace_low_graph_stage_readback_l V hlowShape htraceRead
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨payloadPool, hpayloadPoolX, hpayloadPoolSpec⟩ :=
    algebra.pair lowGraph lowGraph hlowGraphX hlowGraphX
  have hlowPool : M.mem lowGraph payloadPool :=
    (hpayloadPoolSpec lowGraph).mpr (Or.inl rfl)
  obtain_dep ⟨stagePayloads, hstagePayloadsX, hstagePayloadsFn, hstagePayloadsRead⟩ :=
    js_robust_typical_constant_payload_stage_graph_l V hω hX sourceModel theory
      hS₄X hlowGraphX hpayloadPoolX hlowPool
  have hinputDef := (hD input).mp hinputD
  refine ⟨lowGraph, payloadPool, stagePayloads, hlowGraphX,
    hlowStageRead, hinputDef.1, hinputDef.2, hpayloadPoolX, hlowPool,
    hstagePayloadsX, hstagePayloadsFn, hstagePayloadsRead, ?_⟩
  intro stage hstage q w d hq hw hwFn
  exact js_robust_typical_raw_trace_low_graph_readback_l V
    hTerms hParams hPair hBase hColourRead hQuerySpec (hconstant stage hstage)
    ⟨q, hq⟩ hw hwFn hinputD hlowShape htraceRead

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
