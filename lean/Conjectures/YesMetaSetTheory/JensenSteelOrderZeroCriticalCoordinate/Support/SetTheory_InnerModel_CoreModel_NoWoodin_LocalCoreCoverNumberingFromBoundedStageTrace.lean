import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverNumberingActualStageHistory


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

section CutoffTrace

variable {ω A X C Carrier Stage E c R : M.Domain}

theoremₛ js_cover_numbering_cutoff_agreement_l
    (cut : Ra_cut_d A X C) :
    (∀ z, M.mem z Stage → (M.mem z C ↔ M.mem z A)) ↔
      (∀ z, M.mem z Stage → M.mem z A → M.mem z X) := by
  constructor
  · intro agree z hz hA
    exact ((ra_cut_iff_l.mp cut z).mp ((agree z hz).mpr hA)).1
  · intro closed z hz
    constructor
    · intro hC
      exact ((ra_cut_iff_l.mp cut z).mp hC).2
    · intro hA
      exact (ra_cut_iff_l.mp cut z).mpr ⟨closed z hz hA, hA⟩

theoremₛ js_cover_numbering_cutoff_trace_l
    (cut : Ra_cut_d A X C) (cX : M.mem C X)
    (chart : Ra_chart_d (kp_pair_l (ZF.modelsKP Z)) ω X R E Carrier)
    (closed : ∀ z, M.mem z Stage → M.mem z A → M.mem z X) :
    ∃ W, M.mem W Carrier ∧
      ∀ z, M.mem z Stage → (M.mem z W ↔ M.mem z A) := by
  refine ⟨C, chart.2.1 C cX, ?_⟩
  exact (js_cover_numbering_cutoff_agreement_l cut).mpr closed

end CutoffTrace

section NamedTrace

variable {ω A a X Y x U c R E : M.Domain}

theoremₛ js_cover_numbering_named_step_of_trace_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (lev : Ja_value_d A a X) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X U R)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (trace : ∀ {Carrier Stage : M.Domain}, Ra_chart_d (kp_pair_l (ZF.modelsKP Z)) ω X R E Carrier →
      M.mem Stage Carrier → M.TransitiveSet Stage →
      ∃ W, M.mem W Carrier ∧ ∀ z, M.mem z Stage → (M.mem z W ↔ M.mem z A))
    (step : Ja_step_d A X Y) (xy : M.mem x Y) :
    Ra_named_d (kp_pair_l (ZF.modelsKP Z)) ω X R E x := by
  have family := ra_chart_family_l Z hw oa lev hs space
  apply family.cover_l Z hw (ja_value_trans_l (ZF.models_kpi_l Z) lev)
    (ra_named_base_l Z hw oa lev hs space) ?_ ?_ step xy
  · intro Carrier Stage chart stageMem transStage
    obtain_dep ⟨W, hW, agrees⟩ := trace chart stageMem transStage
    exact ⟨Carrier, W, chart, stageMem, hW, agrees⟩
  · intro F
    obtainₛ P, sep := ⟪i ∈ ω | ∀ S, rd_entry0_sat_l(i,S,F) → Ra_named_d(ω,X,R,E,S)⟫ using (kp_pair_l (ZF.modelsKP Z))
    exact ⟨P, sep⟩

end NamedTrace

section DefinableTrace

variable {ω A a X Y U c R D f : M.Domain}

theoremₛ js_cover_numbering_def_of_step_of_trace_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (lev : Ja_value_d A a X) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X U R)
    (trace : ∀ {Carrier Stage E : M.Domain}, Ra_chart_d (kp_pair_l (ZF.modelsKP Z)) ω X R E Carrier →
      M.mem Stage Carrier → M.TransitiveSet Stage →
      ∃ W, M.mem W Carrier ∧ ∀ z, M.mem z Stage → (M.mem z W ↔ M.mem z A))
    (step : Ja_step_d A X Y) (fy : M.mem f Y)
    (fD : M.MemberSubset f D) (dX : M.MemberSubset D X) :
    Ra_def_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X D f := by
  obtainₛ E, space := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  have traceE : ∀ {Carrier Stage : M.Domain}, Ra_chart_d (kp_pair_l (ZF.modelsKP Z)) ω X R E Carrier →
      M.mem Stage Carrier → M.TransitiveSet Stage →
      ∃ W, M.mem W Carrier ∧ ∀ z, M.mem z Stage → (M.mem z W ↔ M.mem z A) := by
    intro Carrier Stage chart stageMem transStage
    exact trace chart stageMem transStage
  exact (js_cover_numbering_named_step_of_trace_l Z hw oa lev hs space traceE step fy).def_l
    Z hw oa lev hs space fD dX

end DefinableTrace

include Z in
private theoremₛ js_cover_numbering_bounded_successor_value_l
    {A a p X Y : M.Domain}
    (op : M.IsOrdinal p) (successor : M.SuccessorOf a p)
    (previous : Ja_value_d A p X) (step : Ja_step_d A X Y) :
    Ja_value_d A a Y := by
  obtain_dep ⟨W, hW⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A a
  have hStep : Ja_step_d A X W :=
    ja_successor_l (ZF.models_kpi_l Z) op successor previous hW
  have hEq : Y = W := ja_step_unique_l (ZF.models_kpi_l Z) step hStep
  exact hEq.symm ▸ hW

section BoundedStageTrace

variable {ω A s t T β μ f : M.Domain}

structure Js_cover_numbering_bounded_stage_trace_d
    (Z : M.Models ZF) (ω A s t T β μ f : M.Domain) : Prop where
  omega : M.IsOmega ω
  top_bounded : M.mem t s
  top_layer : Ja_value_d A t T
  appears : M.mem f T
  support_at : ∀ p a X Y,
    M.IsOrdinal p → M.SuccessorOf a p → Ja_value_d A p X → Ja_step_d A X Y →
    M.mem f Y → ¬ M.mem f X → M.mem a s →
    M.mem β X ∧ M.mem μ X
  cutoff_at : ∀ p a X Y,
    M.IsOrdinal p → M.SuccessorOf a p → Ja_value_d A p X → Ja_step_d A X Y →
    M.mem f Y → ¬ M.mem f X → M.mem a s →
    ∃ C c R, Ra_cut_d A X C ∧ M.mem C X ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X C R
  cutoff_closure_at : ∀ p a X Y,
    M.IsOrdinal p → M.SuccessorOf a p → Ja_value_d A p X → Ja_step_d A X Y →
    M.mem f Y → ¬ M.mem f X → M.mem a s →
    ∀ {Carrier Stage E R : M.Domain}, Ra_chart_d (kp_pair_l (ZF.modelsKP Z)) ω X R E Carrier →
      M.mem Stage Carrier → M.TransitiveSet Stage →
      ∀ z, M.mem z Stage → M.mem z A → M.mem z X
  β_bounded : M.mem β s
  μ_bounded : M.mem μ s
  injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ

end BoundedStageTrace

section BoundedStageCode

variable {ω A s t T β μ f B : M.Domain}

theoremₛ js_cover_numbering_code_of_bounded_stage_trace_l
    (trace : Js_cover_numbering_bounded_stage_trace_d Z ω A s t T β μ f)
    (os : M.IsOrdinal s) (segment_level : Ja_value_d A s B) :
    ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n) (Q : M.Domain),
      Formula.IsDelta0 φ.code.erase ∧ M.mem Q B ∧
      (∀ i, M.mem (ρ.bound i) B) ∧
      ∀ p, M.mem p f ↔ M.mem p Q ∧ φ.denote ρ p := by
  have appearance := js_cover_first_appearance_l Z (os.mem trace.top_bounded)
    trace.top_layer trace.appears
  obtain_dep ⟨a, p, X, Y, edge⟩ := appearance.edge
  have as : M.mem a s := by
    rcases edge.bound with equal | small
    · exact equal ▸ trace.top_bounded
    · exact os.transitive t trace.top_bounded a small
  obtain_dep ⟨βX, μX⟩ := trace.support_at p a X Y
    edge.predecessor_ordinal edge.successor edge.previous_layer edge.step
    edge.appears edge.fresh as
  obtain_dep ⟨C, c, R, cut, cX, hs⟩ := trace.cutoff_at p a X Y
    edge.predecessor_ordinal edge.successor edge.previous_layer edge.step
    edge.appears edge.fresh as
  have localTrace : ∀ {Carrier Stage E : M.Domain},
      Ra_chart_d (kp_pair_l (ZF.modelsKP Z)) ω X R E Carrier → M.mem Stage Carrier → M.TransitiveSet Stage →
      ∃ W, M.mem W Carrier ∧ ∀ z, M.mem z Stage → (M.mem z W ↔ M.mem z A) := by
    intro Carrier Stage E chart stageMem transStage
    exact js_cover_numbering_cutoff_trace_l Z cut cX chart
      (trace.cutoff_closure_at p a X Y edge.predecessor_ordinal edge.successor
        edge.previous_layer edge.step edge.appears edge.fresh as
        (E := E) (R := R) chart stageMem transStage)
  have closed : Ra_closed_d A X :=
    ja_value_closed_l (ZF.models_kpi_l Z) edge.predecessor_ordinal edge.previous_layer
  obtain_dep ⟨D, dX, _dBound, fD⟩ :=
    js_cover_numbering_product_carrier_l Z closed os βX μX
      trace.β_bounded trace.μ_bounded trace.injection
  have dx : M.MemberSubset D X :=
    fun x hx => ja_value_trans_l (ZF.models_kpi_l Z) edge.previous_layer D dX x hx
  have definable : Ra_def_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X D f :=
    js_cover_numbering_def_of_step_of_trace_l Z trace.omega edge.predecessor_ordinal
      edge.previous_layer hs localTrace edge.step edge.appears fD dx
  have oa : M.IsOrdinal a :=
    KP.successor_isOrdinal (ZF.modelsKP Z) edge.predecessor_ordinal edge.successor
  have valueY : Ja_value_d A a Y :=
    js_cover_numbering_bounded_successor_value_l Z edge.predecessor_ordinal
      edge.successor edge.previous_layer edge.step
  have xY : M.mem X Y := (ja_step_spec_l (ZF.models_kpi_l Z) edge.step).2.2
  have cY : M.mem C Y :=
    ja_step_trans_l (ZF.models_kpi_l Z) (ja_value_trans_l (ZF.models_kpi_l Z) edge.previous_layer) edge.step X xY C cX
  have RY : M.mem R Y := ja_rel_mem_l Z oa valueY xY cY hs
  have ps : M.mem p s :=
    os.transitive a as p edge.successor.predecessor_mem
  have xB : M.mem X B := ja_value_mem_l (ZF.models_kpi_l Z) ps edge.previous_layer segment_level
  have dB : M.mem D B := ja_value_trans_l (ZF.models_kpi_l Z) segment_level X xB D dX
  have RB : M.mem R B :=
    ja_value_mono_l (ZF.models_kpi_l Z) (os.transitive a as) valueY segment_level R RY
  obtain_dep ⟨n, φ, ρ, hΔ, hρ, hchar⟩ :=
    js_cover_def_subset_code_l Z trace.omega os segment_level xB RB dB dx hs.1 definable
  exact ⟨n, φ, ρ, D, hΔ, dB, hρ, hchar⟩

end BoundedStageCode

section BoundedSelectedNumbering

variable {ω μ Ω c K₀ X R K' B R' A s : M.Domain}

theoremₛ js_cover_selected_early_numbering_codes_of_bounded_stage_trace_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (segment_level : Ja_value_d A s B)
    (bounded : ∀ {β f : M.Domain}, M.mem β Ω → M.mem μ β →
      M.mem f X → M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ →
      ∃ t T, Js_cover_numbering_bounded_stage_trace_d Z ω A s t T β μ f) :
    Js_cover_selected_early_numbering_codes_d Z X B c R' Ω μ := by
  have numbering := js_phalanx_internal_successor_numbering_l Z source next
  have oΩ : M.IsOrdinal Ω := numbering.1
  have μΩ : M.mem μ Ω := numbering.2.1
  have oμ : M.IsOrdinal μ := oΩ.mem μΩ
  refine ⟨model, subset, ?_⟩
  intro β βΩ
  have oβ : M.IsOrdinal β := oΩ.mem βΩ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ oμ with equal | small | large
  · obtain_dep ⟨f, fB, inj⟩ :=
      js_cover_small_numbering_mem_l Z segment oΩ μΩ height βΩ (Or.inl equal)
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_mem_l Z segment height βΩ fB inj
    exact ⟨f, subset f fB, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩
  · obtain_dep ⟨f, fB, inj⟩ :=
      js_cover_small_numbering_mem_l Z segment oΩ μΩ height βΩ (Or.inr small)
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_mem_l Z segment height βΩ fB inj
    exact ⟨f, subset f fB, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩
  · obtain_dep ⟨f, fX, inj⟩ := numbering.2.2.2.2 β βΩ
    obtain_dep ⟨t, T, trace⟩ := bounded βΩ large fX inj
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_bounded_stage_trace_l Z trace os segment_level
    exact ⟨f, fX, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩

end BoundedSelectedNumbering

section BoundedLargestCardinalConsumer

variable {ω μ Ω c K₀ X R K' B R' A s : M.Domain}

theoremₛ js_cover_truncation_largest_cardinal_of_bounded_stage_trace_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (segment_level : Ja_value_d A s B)
    (bounded : ∀ {β f : M.Domain}, M.mem β Ω → M.mem μ β →
      M.mem f X → M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ →
      ∃ t T, Js_cover_numbering_bounded_stage_trace_d Z ω A s t T β μ f)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z B μ := by
  have early := js_cover_selected_early_numbering_codes_of_bounded_stage_trace_l Z source next
    segment model height subset os Ωs segment_level bounded
  exact js_cover_selected_truncation_largest_cardinal_l Z source next segment height early cardμ

end BoundedLargestCardinalConsumer

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
