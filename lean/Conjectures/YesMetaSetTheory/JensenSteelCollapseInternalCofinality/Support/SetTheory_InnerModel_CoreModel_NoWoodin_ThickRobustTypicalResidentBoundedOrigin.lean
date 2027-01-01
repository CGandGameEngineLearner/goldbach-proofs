import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentTraceSourceSeparation


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

structure Js_robust_typical_resident_bounded_origin_rows_d
    (X cut rawPool rawQueries rows : M.Domain) : Prop where
  rowsMem : M.mem rows X
  rowBound : ∀ stage query, Rd_entry_d stage query rows →
    M.mem stage cut ∧ M.mem query rawPool
  rowOriginal : ∀ stage query, Rd_entry_d stage query rows →
    Rd_entry_d stage query rawQueries
  rowCover : ∀ stage, M.mem stage cut →
    ∃ query, Rd_entry_d stage query rows

theoremₛ js_robust_typical_resident_query_graph_of_bounded_origin_rows_l
    {ω source X R S cut rawPool rawQueries rows : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hcutX : M.mem cut X) (hrawPoolX : M.mem rawPool X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (origin : Js_robust_typical_resident_bounded_origin_rows_d
      X cut rawPool rawQueries rows) :
    ∃ (queryGraph queryPool : M.Domain),
      M.mem queryGraph X ∧ M.mem queryPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryPool cut rawPool ∧
      Fn0_d cut rawPool queryGraph ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph ∧
      (∀ code, M.mem code queryGraph → M.mem code queryPool) ∧
      (∀ stage', M.mem stage' cut → M.mem stage' S) ∧
      (∀ stage' query', Rd_entry_d stage' query' queryGraph ↔
        M.mem stage' cut ∧ Rd_entry_d stage' query' rawQueries) := by
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨queryPool, hqueryPoolX, hqueryPool⟩ :=
    algebra.product cut rawPool hcutX hrawPoolX
  let ρ : Env M 1 := ⟨fun _ => rows, fun _ => rows⟩
  let φ : BinarySchema 1 :=
    { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  have hρ : ∀ index, M.mem (ρ.bound index) X := fun _ => origin.rowsMem
  have hsat (stage query : M.Domain) : φ.denote ρ stage query ↔
      Rd_entry_d stage query rows :=
    readₛ rd_entry0_sat_l (ZFC.models_zf_l V).1 ..
  have hφ : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact rd_entry0_delta_l ..
  have htotal : ∀ stage, M.mem stage cut →
      ∃ query, M.mem query rawPool ∧ φ.denote ρ stage query := by
    intro stage hstage
    obtain_dep ⟨query, hrow⟩ := origin.rowCover stage hstage
    exact ⟨query, (origin.rowBound stage query hrow).2,
      (hsat stage query).mpr hrow⟩
  obtain_dep ⟨queryGraph, hqueryGraphX, hqueryGraphFn, hqueryGraphRows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ hφ ρ hρ
      hcutX hrawPoolX htotal
  have hActual (stage query : M.Domain)
      (hrow : Rd_entry_d stage query queryGraph) :
      M.mem stage cut ∧ Rd_entry_d stage query rawQueries := by
    have hrowOrigin := (hsat stage query).mp (hqueryGraphRows stage query hrow)
    exact ⟨(hqueryGraphFn.bound_l hrow).1,
      origin.rowOriginal stage query hrowOrigin⟩
  have hlocal (stage query : M.Domain) : Rd_entry_d stage query queryGraph ↔
      M.mem stage cut ∧ Rd_entry_d stage query rawQueries := by
    constructor
    · exact hActual stage query
    · rintro ⟨hstage, hraw⟩
      obtain_dep ⟨chosen, _, hchosen⟩ := hqueryGraphFn.2.1 stage hstage
      have hchosenActual := (hActual stage chosen hchosen).2
      have heq : chosen = query :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hQueries).1.2 stage chosen query hchosenActual hraw
      exact heq ▸ hchosen
  have hcutStages (stage : M.Domain) (hstage : M.mem stage cut) :
      M.mem stage S := by
    obtain_dep ⟨query, hrow⟩ := origin.rowCover stage hstage
    exact (hQueries.bound_l (origin.rowOriginal stage query hrow)).1
  have hbound (code : M.Domain) (hcode : M.mem code queryGraph) :
      M.mem code queryPool := by
    obtain_dep ⟨stage, hstage, query, hquery, hpair⟩ :=
      hqueryGraphFn.1 code hcode
    exact (hqueryPool code).mpr ⟨stage, hstage, query, hquery, hpair⟩
  exact ⟨queryGraph, queryPool, hqueryGraphX, hqueryPoolX, hqueryPool,
    hqueryGraphFn, (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hqueryGraphFn).1, hbound,
    hcutStages, hlocal⟩

theoremₛ js_robust_typical_resident_query_graph_of_single_origin_row_l
    {ω source X R S rawPool rawQueries stage query : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hstageX : M.mem stage X) (hrawPoolX : M.mem rawPool X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hqueryPool : M.mem query rawPool)
    (hrow : Rd_entry_d stage query rawQueries) :
    ∃ (cut queryGraph queryPool : M.Domain),
      M.mem cut X ∧ M.mem stage cut ∧
      M.mem queryGraph X ∧ M.mem queryPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryPool cut rawPool ∧
      Fn0_d cut rawPool queryGraph ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph ∧
      (∀ code, M.mem code queryGraph → M.mem code queryPool) ∧
      (∀ stage', M.mem stage' cut → M.mem stage' S) ∧
      (∀ stage' query', Rd_entry_d stage' query' queryGraph ↔
        M.mem stage' cut ∧ Rd_entry_d stage' query' rawQueries) := by
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  have hqueryX : M.mem query X := hX rawPool hrawPoolX query hqueryPool
  obtain_dep ⟨cut, hcutX, hcutSpec⟩ :=
    algebra.pair stage stage hstageX hstageX
  have hstageCut : M.mem stage cut := (hcutSpec stage).mpr (Or.inl rfl)
  obtain_dep ⟨querySingleton, hquerySingletonX, hquerySingletonSpec⟩ :=
    algebra.pair query query hqueryX hqueryX
  have hquerySingleton : M.mem query querySingleton :=
    (hquerySingletonSpec query).mpr (Or.inl rfl)
  obtain_dep ⟨recordPool, hrecordPoolX, hrecordPool⟩ :=
    algebra.product cut querySingleton hcutX hquerySingletonX
  obtain_dep ⟨code, hcode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total stage query
  have hcodeRecord : M.mem code recordPool :=
    (hrecordPool code).mpr
      ⟨stage, hstageCut, query, hquerySingleton, hcode⟩
  have hcodeX : M.mem code X := hX recordPool hrecordPoolX code hcodeRecord
  obtain_dep ⟨rows, hrowsX, hrowsSpec⟩ :=
    algebra.pair code code hcodeX hcodeX
  have hcodeRows : M.mem code rows := (hrowsSpec code).mpr (Or.inl rfl)
  have hrowRows : Rd_entry_d stage query rows := ⟨code, hcode, hcodeRows⟩
  have origin : Js_robust_typical_resident_bounded_origin_rows_d
      X cut rawPool rawQueries rows := by
    refine ⟨hrowsX, ?_, ?_, ?_⟩
    · intro stage' query' hrow'
      obtain_dep ⟨point, hpair, hpoint⟩ := hrow'
      have hpointEq : point = code := by
        have hpointMem := (hrowsSpec point).mp hpoint
        exact hpointMem.elim id id
      subst point
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpair hcode
      exact ⟨hstageCut, hqueryPool⟩
    · intro stage' query' hrow'
      obtain_dep ⟨point, hpair, hpoint⟩ := hrow'
      have hpointEq : point = code := by
        have hpointMem := (hrowsSpec point).mp hpoint
        exact hpointMem.elim id id
      subst point
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpair hcode
      exact hrow
    · intro stage' hstage'
      have hstageEq : stage' = stage := by
        have hstageMem := (hcutSpec stage').mp hstage'
        exact hstageMem.elim id id
      subst stage'
      exact ⟨query, hrowRows⟩
  obtain_dep ⟨queryGraph, queryPool, hqueryGraphX, hqueryPoolX,
    hqueryPoolSpec, hqueryGraphFn, hqueryGraphFunction, hqueryGraphBound,
    hcutStages, hlocal⟩ :=
    js_robust_typical_resident_query_graph_of_bounded_origin_rows_l V
      hω hX sourceModel theory hcutX hrawPoolX hQueries origin
  exact ⟨cut, queryGraph, queryPool, hcutX, hstageCut,
    hqueryGraphX, hqueryPoolX, hqueryPoolSpec, hqueryGraphFn,
    hqueryGraphFunction, hqueryGraphBound, hcutStages, hlocal⟩

theoremₛ js_robust_typical_resident_bounded_origin_same_trace_l
    {ω source X R S cut rawPool rawQueries rows base colours
      stage trace : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hcutX : M.mem cut X)
    (hrawPoolX : M.mem rawPool X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (origin : Js_robust_typical_resident_bounded_origin_rows_d
      X cut rawPool rawQueries rows)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (stage : M.Domain) (hstageCut : M.mem stage cut)
    (hstageColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours) :
    ∃ queryGraph, M.mem queryGraph X ∧
      Fn0_d cut rawPool queryGraph ∧
      (∀ stage' query', Rd_entry_d stage' query' queryGraph ↔
        M.mem stage' cut ∧ Rd_entry_d stage' query' rawQueries) ∧
      Js_robust_typical_restriction_d base queryGraph stage trace ∧
      (∀ z, M.mem z trace ↔
        M.mem z base ∧ ∃ q, M.mem q rawPool ∧
          Rd_entry_d stage q rawQueries ∧ M.mem z q) := by
  obtain_dep ⟨queryGraph, _, hqueryGraphX, _, _, hqueryGraphFn, _, _,
    _, hlocal⟩ :=
    js_robust_typical_resident_query_graph_of_bounded_origin_rows_l V
      hω hX sourceModel theory hcutX hrawPoolX hQueries origin
  have hglobal := ((hColourRead stage trace).mp hstageColour).2
  have hstageRestriction :
      Js_robust_typical_restriction_d base queryGraph stage trace := by
    intro z
    constructor
    · intro hz
      obtain_dep ⟨hzbase, q, hq, hzq⟩ := (hglobal z).mp hz
      exact ⟨hzbase, q, (hlocal stage q).mpr ⟨hstageCut, hq⟩, hzq⟩
    · rintro ⟨hzbase, q, hq, hzq⟩
      exact (hglobal z).mpr ⟨hzbase, q, ((hlocal stage q).mp hq).2, hzq⟩
  refine ⟨queryGraph, hqueryGraphX, hqueryGraphFn, hlocal, hstageRestriction, ?_⟩
  intro z
  constructor
  · intro hz
    obtain_dep ⟨hb, q, hq, hzq⟩ := (hglobal z).mp hz
    exact ⟨hb, q, (hQueries.bound_l hq).2, hq, hzq⟩
  · rintro ⟨hb, q, _, hq, hzq⟩
    exact (hglobal z).mpr ⟨hb, q, hq, hzq⟩

theoremₛ js_robust_typical_resident_trace_source_of_full_origin_rows_l
    {ω source X R S rawPool rawQueries rows base pairSpace colours
      stage trace : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hSX : M.mem S X) (hωX : M.mem ω X)
    (hpairSpaceX : M.mem pairSpace X)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hrawPoolX : M.mem rawPool X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (origin : Js_robust_typical_resident_bounded_origin_rows_d
      X S rawPool rawQueries rows)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hstageColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours) :
    ∃ residentTrace, M.mem residentTrace X ∧ residentTrace = trace ∧
      (∀ z, M.mem z residentTrace ↔ M.mem z trace) ∧
      (∀ z, M.mem z residentTrace ↔
        M.mem z base ∧ ∃ q, M.mem q rawPool ∧
          Rd_entry_d stage q rawQueries ∧ M.mem z q) := by
  obtain_dep ⟨queryGraph, _, hqueryGraphX, _, _, hqueryGraphFn, _, _,
    _, hlocal⟩ :=
    js_robust_typical_resident_query_graph_of_bounded_origin_rows_l V
      hω hX sourceModel theory hSX hrawPoolX hQueries origin
  have hColourReadGraph : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base queryGraph ν colour := by
    intro ν colour
    constructor
    · intro hcolour
      have hglobal := (hColourRead ν colour).mp hcolour
      refine ⟨hglobal.1, ?_⟩
      intro z
      constructor
      · intro hz
        obtain_dep ⟨hzbase, q, hq, hzq⟩ := (hglobal.2 z).mp hz
        exact ⟨hzbase, q, (hlocal ν q).mpr ⟨hglobal.1, hq⟩, hzq⟩
      · rintro ⟨hzbase, q, hq, hzq⟩
        exact (hglobal.2 z).mpr
          ⟨hzbase, q, ((hlocal ν q).mp hq).2, hzq⟩
    · rintro ⟨hν, hrestrict⟩
      apply (hColourRead ν colour).mpr
      refine ⟨hν, ?_⟩
      intro z
      constructor
      · intro hz
        obtain_dep ⟨hzbase, q, hq, hzq⟩ := (hrestrict z).mp hz
        exact ⟨hzbase, q, ((hlocal ν q).mp hq).2, hzq⟩
      · rintro ⟨hzbase, q, hq, hzq⟩
        exact (hrestrict z).mpr
          ⟨hzbase, q, (hlocal ν q).mpr ⟨hν, hq⟩, hzq⟩
  obtain_dep ⟨residentTrace, hresidentTraceX, heq, hresidentRead,
    hbounded⟩ :=
    js_robust_typical_resident_trace_source_l V hω hX sourceModel theory
      hωX hpairSpaceX hBase hqueryGraphX hqueryGraphFn hColourReadGraph
      hstageColour
  have hstageS : M.mem stage S :=
    ((hColourRead stage trace).mp hstageColour).1
  refine ⟨residentTrace, hresidentTraceX, heq, hresidentRead, ?_⟩
  intro z
  rw [hbounded z]
  constructor
  · rintro ⟨hzbase, q, hqPool, hqGraph, hzq⟩
    exact ⟨hzbase, q, hqPool, ((hlocal stage q).mp hqGraph).2, hzq⟩
  · rintro ⟨hzbase, q, hqPool, hqRaw, hzq⟩
    exact ⟨hzbase, q, hqPool, (hlocal stage q).mpr ⟨hstageS, hqRaw⟩, hzq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
