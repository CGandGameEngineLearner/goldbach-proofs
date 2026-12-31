import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalBoundedDescriptionPayload


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

theoremₛ js_robust_typical_resident_trace_source_l
    {ω source X R S rawPool base pairSpace rawQueries colours stage trace : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hωX : M.mem ω X) (hpairSpaceX : M.mem pairSpace X)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hrawQueriesX : M.mem rawQueries X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hstageColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours) :
    ∃ residentTrace, M.mem residentTrace X ∧ residentTrace = trace ∧
      (∀ z, M.mem z residentTrace ↔ M.mem z trace) ∧
      (∀ z, M.mem z residentTrace ↔
        M.mem z base ∧ ∃ q, M.mem q rawPool ∧
          Rd_entry_d stage q rawQueries ∧ M.mem z q) := by
  have hSX : M.mem S X :=
    sc_function_domain_mem_l (ZFC.models_zf_l V) hω hX sourceModel theory hrawQueriesX hQueries
  have hstageS : M.mem stage S := ((hColourRead stage trace).mp hstageColour).1
  have hstageX : M.mem stage X := hX S hSX stage hstageS
  obtain_dep ⟨queryBound, hqueryBoundX, hqueryBound⟩ :=
    sc_range_source_l (ZFC.models_zf_l V) hω hX sourceModel theory hrawQueriesX
  obtain_dep ⟨base₀, hbase₀X, hbase₀⟩ :=
    (theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel).product ω pairSpace hωX hpairSpaceX
  have hbaseEq : base = base₀ := (ZFC.models_zf_l V).1.eq_of_same_members base base₀ (fun z => by
    constructor
    · intro hz
      obtain_dep ⟨n, hn, p, hp, hpair⟩ := (hBase z).mp hz
      exact (hbase₀ z).mpr ⟨n, hn, p, hp, hpair⟩
    · intro hz
      obtain_dep ⟨n, hn, p, hp, hpair⟩ := (hbase₀ z).mp hz
      exact (hBase z).mpr ⟨n, hn, p, hp, hpair⟩)
  have hbaseX : M.mem base X := hbaseEq.symm ▸ hbase₀X
  have hrestrict := ((hColourRead stage trace).mp hstageColour).2
  have htraceRead (z : M.Domain) : M.mem z trace ↔
      M.mem z base ∧ ∃ q, M.mem q queryBound ∧
        Rd_entry_d stage q rawQueries ∧ M.mem z q := by
    constructor
    · intro hz
      obtain_dep ⟨hzbase, q, hq, hzq⟩ := (hrestrict z).mp hz
      exact ⟨hzbase, q, (hqueryBound q).mpr ⟨stage, hq⟩, hq, hzq⟩
    · rintro ⟨hzbase, q, _, hq, hzq⟩
      exact (hrestrict z).mpr ⟨hzbase, q, hq, hzq⟩
  let ψ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (.conj (rd_entry0_m (.bound 4) .newest (.bound 3))
        (.mem (.bound 1) .newest)) }
  have hψ : Formula.IsDelta0 ψ.code.erase := by
    simp only [schema_read, ψ]
    exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))
  let η : Env M 3 :=
    ⟨Fin.cases queryBound (Fin.cases rawQueries (fun _ => stage)), fun _ => stage⟩
  have hη : ∀ index, M.mem (η.bound index) X :=
    Fin.cases hqueryBoundX (Fin.cases hrawQueriesX (fun _ => hstageX))
  have hψsat (z : M.Domain) : ψ.denote η z ↔
      ∃ q, M.mem q queryBound ∧ Rd_entry_d stage q rawQueries ∧ M.mem z q := by
    simp only [ψ, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff,
      rd_entry0_sat_l (ZFC.models_zf_l V).1, Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨residentTrace, hresidentTraceX, hresidentTrace⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hX sourceModel theory ψ hψ η hη hbaseX
  have hresidentRead (z : M.Domain) : M.mem z residentTrace ↔ M.mem z trace :=
    (hresidentTrace z).trans ((and_congr_right fun _ => hψsat z).trans (htraceRead z).symm)
  have heq : residentTrace = trace :=
    (ZFC.models_zf_l V).1.eq_of_same_members residentTrace trace hresidentRead
  have hboundedRead (z : M.Domain) : M.mem z residentTrace ↔
      M.mem z base ∧ ∃ q, M.mem q rawPool ∧
        Rd_entry_d stage q rawQueries ∧ M.mem z q := by
    rw [hresidentTrace z, hψsat]
    constructor
    · rintro ⟨hzbase, q, _, hq, hzq⟩
      exact ⟨hzbase, q, (hQueries.bound_l hq).2, hq, hzq⟩
    · rintro ⟨hzbase, q, _, hq, hzq⟩
      exact ⟨hzbase, q, (hqueryBound q).mpr ⟨stage, hq⟩, hq, hzq⟩
  exact ⟨residentTrace, hresidentTraceX, heq, hresidentRead, hboundedRead⟩

theoremₛ js_robust_typical_raw_trace_same_payload_subdomain_of_source_colour_l
    {ω Ω S S₄ D X U T K terms params Qparams rawQueries rawPool base pairSpace colours
      trace input source R : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hωX : M.mem ω X) (hS₄X : M.mem S₄ X) (hDX : M.mem D X)
    (hpairSpaceX : M.mem pairSpace X) (hinputX : M.mem input X)
    (hinputD : M.mem input D)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S Qparams params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourRead : ∀ stage colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage colour colours ↔
      M.mem stage S ∧ Js_robust_typical_restriction_d base rawQueries stage colour)
    (hQuerySpec : ∀ stage q, M.mem stage S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries stage q)
    (hrawQueriesX : M.mem rawQueries X)
    (hQueries : Fn0_d S rawPool rawQueries)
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
  obtain_dep ⟨residentTrace, hresidentTraceX, heq, _, _⟩ :=
    js_robust_typical_resident_trace_source_l V
      hω hX sourceModel theory hωX hpairSpaceX hBase hrawQueriesX hQueries
      hColourRead (hconstant stage hstage)
  have htraceX : M.mem trace X := by
    rw [← heq]
    exact hresidentTraceX
  exact js_robust_typical_raw_trace_same_payload_subdomain_l V
    hω hX sourceModel theory hωX hS₄X hDX hpairSpaceX htraceX
    hinputX hinputD hD hTerms hParams hPair hBase hColourRead hQuerySpec hconstant

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
