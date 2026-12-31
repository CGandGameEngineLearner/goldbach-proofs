import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentBoundedOrigin
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageCodeRealization
import YesMetaZFC.SetTheory.Replacement


/-!
# Lemma 4.31: a common original graph on an actual bounded stage cut

The input is a source-owned function selecting one actual bounded resident
record at each stage of a bounded cut.  Genuine ZF replacement forms the image
of those selected record codes.  The source-owned exact range is constructed
by source separation after two genuine unions form a coordinate envelope, so
the replacement image is proved to be a member of the source set `X`.

The resulting rows are exactly the selected actual records.  They are fed to
the existing bounded-origin producer, whose exact readback gives one common
original query graph on the whole cut.  No union of stage query graphs, full
stage coverage, or full query-range coverage is assumed.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Form the actual bounded origin rows on a cut from a source-owned choice of
actual resident record codes.  The returned set is the genuine replacement
image, and its exact source-owned range representative proves internal
membership in `X`. -/
theoremₛ js_robust_typical_resident_limit_segment_origin_rows_l
    {ω source X R cut rawPool rawQueries codePool residentCodes : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hresidentCodesX : M.mem residentCodes X)
    (residentCodesFn : Fn0_d cut codePool residentCodes)
    (hrecords : ∀ stage code, Rd_entry_d stage code residentCodes →
      Js_robust_typical_stage_record_d rawPool rawQueries stage code) :
    ∃ rows, M.mem rows X ∧
      Js_robust_typical_resident_bounded_origin_rows_d
        X cut rawPool rawQueries rows ∧
      (∀ code, M.mem code rows ↔
        ∃ stage, M.mem stage cut ∧
          Rd_entry_d stage code residentCodes) := by
  let ρ : Env M 1 := ⟨fun _ => residentCodes, fun _ => residentCodes⟩
  let φ : BinarySchema 1 :=
    { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  have hsat (stage code : M.Domain) : φ.denote ρ stage code ↔
      Rd_entry_d stage code residentCodes :=
    readₛ rd_entry0_sat_l (ZFC.models_zf_l V).1 ..
  obtain_dep ⟨replacement, hreplacement⟩ :=
    ZF.exists_functionalImageOn (ZFC.models_zf_l V) φ ρ cut
      (fun stage hstage => by
        obtain_dep ⟨code, _, hrow⟩ := residentCodesFn.2.1 stage hstage
        exact ⟨code, (hsat stage code).mpr hrow⟩)
      (fun stage _ first second hfirst hsecond => by
        exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) residentCodesFn).1.2 stage first second
          ((hsat stage first).mp hfirst) ((hsat stage second).mp hsecond))
  obtain_dep ⟨range, hrangeX, hrange⟩ :=
    sc_range_source_l (ZFC.models_zf_l V) hω hX sourceModel theory hresidentCodesX
  have hreplacementRead (code : M.Domain) : M.mem code replacement ↔
      ∃ stage, M.mem stage cut ∧ Rd_entry_d stage code residentCodes := by
    constructor
    · intro hcode
      obtain_dep ⟨stage, hstage, hrow⟩ := (hreplacement code).mp hcode
      exact ⟨stage, hstage, (hsat stage code).mp hrow⟩
    · rintro ⟨stage, hstage, hrow⟩
      exact (hreplacement code).mpr ⟨stage, hstage, (hsat stage code).mpr hrow⟩
  have hrangeRead (code : M.Domain) : M.mem code range ↔
      ∃ stage, M.mem stage cut ∧ Rd_entry_d stage code residentCodes := by
    constructor
    · intro hcode
      obtain_dep ⟨stage, hrow⟩ := (hrange code).mp hcode
      exact ⟨stage, (residentCodesFn.bound_l hrow).1, hrow⟩
    · rintro ⟨stage, _hstage, hrow⟩
      exact (hrange code).mpr ⟨stage, hrow⟩
  have hreplacementEq : replacement = range :=
    (ZFC.models_zf_l V).1.eq_of_same_members replacement range (fun code =>
      (hreplacementRead code).trans (hrangeRead code).symm)
  have hreplacementX : M.mem replacement X := by
    rw [hreplacementEq]
    exact hrangeX
  have horigin : Js_robust_typical_resident_bounded_origin_rows_d
      X cut rawPool rawQueries replacement := by
    refine ⟨hreplacementX, ?_, ?_, ?_⟩
    · intro stage query hrow
      obtain_dep ⟨code, hpair, hcode⟩ := hrow
      obtain_dep ⟨stage', hstage', hcodeRow⟩ :=
        (hreplacementRead code).mp hcode
      obtain_dep ⟨query', hquery', hcodePair, _hraw⟩ :=
        hrecords stage' code hcodeRow
      obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hcodePair hpair
      exact ⟨hstage', hquery'⟩
    · intro stage query hrow
      obtain_dep ⟨code, hpair, hcode⟩ := hrow
      obtain_dep ⟨stage', hstage', hcodeRow⟩ :=
        (hreplacementRead code).mp hcode
      obtain_dep ⟨query', _hquery', hcodePair, hraw⟩ :=
        hrecords stage' code hcodeRow
      obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hcodePair hpair
      exact hraw
    · intro stage hstage
      obtain_dep ⟨code, _, hcodeRow⟩ := residentCodesFn.2.1 stage hstage
      obtain_dep ⟨query', _hquery', hpair, _hraw⟩ :=
        hrecords stage code hcodeRow
      exact ⟨query', ⟨code, hpair,
        (hreplacementRead code).mpr ⟨stage, hstage, hcodeRow⟩⟩⟩
  exact ⟨replacement, hreplacementX, horigin, hreplacementRead⟩

/-- The bounded-origin producer turns the replacement rows into one common
original query graph on the actual cut.  Exact readback is against the same
original `rawQueries`; no query at a different stage is identified. -/
theoremₛ js_robust_typical_resident_limit_segment_query_graph_l
    {ω source X R S cut rawPool rawQueries codePool residentCodes : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hcutX : M.mem cut X) (hrawPoolX : M.mem rawPool X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hresidentCodesX : M.mem residentCodes X)
    (residentCodesFn : Fn0_d cut codePool residentCodes)
    (hrecords : ∀ stage code, Rd_entry_d stage code residentCodes →
      Js_robust_typical_stage_record_d rawPool rawQueries stage code) :
    ∃ (rows queryGraph queryPool : M.Domain),
      M.mem rows X ∧
      Js_robust_typical_resident_bounded_origin_rows_d
        X cut rawPool rawQueries rows ∧
      (∀ code, M.mem code rows ↔
        ∃ stage, M.mem stage cut ∧
          Rd_entry_d stage code residentCodes) ∧
      M.mem queryGraph X ∧ M.mem queryPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryPool cut rawPool ∧
      Fn0_d cut rawPool queryGraph ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph ∧
      (∀ code, M.mem code queryGraph → M.mem code queryPool) ∧
      (∀ stage, M.mem stage cut → M.mem stage S) ∧
      (∀ stage query, Rd_entry_d stage query queryGraph ↔
        M.mem stage cut ∧ Rd_entry_d stage query rawQueries) := by
  obtain_dep ⟨rows, hrowsX, origin, hrowsRead⟩ :=
    js_robust_typical_resident_limit_segment_origin_rows_l V
      hω hX sourceModel theory hresidentCodesX residentCodesFn hrecords
  obtain_dep ⟨queryGraph, queryPool, hqueryGraphX, hqueryPoolX,
    hqueryPoolSpec, hqueryGraphFn, hqueryGraphFunction, hqueryGraphBound,
    hcutStages, hlocal⟩ :=
    js_robust_typical_resident_query_graph_of_bounded_origin_rows_l V
      hω hX sourceModel theory hcutX hrawPoolX hQueries origin
  exact ⟨rows, queryGraph, queryPool, hrowsX, origin, hrowsRead,
    hqueryGraphX, hqueryPoolX, hqueryPoolSpec, hqueryGraphFn,
    hqueryGraphFunction, hqueryGraphBound, hcutStages, hlocal⟩

/-- End-to-end consumer at an actual stage of the cut.  The same common graph
is used by the original resident-trace consumer, which returns both the
restriction to the supplied colour trace and its original-query payload. -/
theoremₛ js_robust_typical_resident_limit_segment_same_trace_l
    {ω source X R S cut rawPool rawQueries codePool residentCodes
      base colours stage trace : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hcutX : M.mem cut X) (hrawPoolX : M.mem rawPool X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hresidentCodesX : M.mem residentCodes X)
    (residentCodesFn : Fn0_d cut codePool residentCodes)
    (hrecords : ∀ stage code, Rd_entry_d stage code residentCodes →
      Js_robust_typical_stage_record_d rawPool rawQueries stage code)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hstageCut : M.mem stage cut)
    (hstageColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours) :
    ∃ (rows queryGraph : M.Domain),
      M.mem rows X ∧
      Js_robust_typical_resident_bounded_origin_rows_d
        X cut rawPool rawQueries rows ∧
      (∀ code, M.mem code rows ↔
        ∃ stage, M.mem stage cut ∧
          Rd_entry_d stage code residentCodes) ∧
      M.mem queryGraph X ∧
      Fn0_d cut rawPool queryGraph ∧
      (∀ stage' query', Rd_entry_d stage' query' queryGraph ↔
        M.mem stage' cut ∧ Rd_entry_d stage' query' rawQueries) ∧
      Js_robust_typical_restriction_d base queryGraph stage trace ∧
      (∀ z, M.mem z trace ↔
        M.mem z base ∧ ∃ q, M.mem q rawPool ∧
          Rd_entry_d stage q rawQueries ∧ M.mem z q) := by
  obtain_dep ⟨rows, hrowsX, origin, hrowsRead⟩ :=
    js_robust_typical_resident_limit_segment_origin_rows_l V
      hω hX sourceModel theory hresidentCodesX residentCodesFn hrecords
  obtain_dep ⟨queryGraph, hqueryGraphX, hqueryGraphFn, hlocal,
    hrestriction, hpayload⟩ :=
    js_robust_typical_resident_bounded_origin_same_trace_l V (stage := stage)
      hω hX sourceModel theory hcutX hrawPoolX hQueries origin
      hColourRead stage hstageCut hstageColour
  exact ⟨rows, queryGraph, hrowsX, origin, hrowsRead,
    hqueryGraphX, hqueryGraphFn, hlocal, hrestriction, hpayload⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
