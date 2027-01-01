import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentBoundedOrigin
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageCodeRealization


/-!
# Lemma 4.31: a common bounded origin graph on two actual stages

This draft does not assert resident coverage of the full stationary stage
domain.  It starts with two actual stage records, forms their finite stage
union, and feeds the resulting bounded original rows to the Round 108
bounded-origin producer.  The final consumer runs the original bounded-origin
trace consumer at both stages and proves agreement on the finite union.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Pack the two actual stage records into one bounded original-row source.
The cut is the internal pair of the two stages, and the row pool is the
internal pair of their two record codes.  No full-stage coverage is used. -/
theoremₛ js_robust_typical_resident_two_stage_origin_rows_l
    {ω source X R S₄ rawPool rawQueries stageEarlier stageLater
      codeEarlier codeLater : M.Domain}
    (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X)
    (hstageEarlierS₄ : M.mem stageEarlier S₄)
    (hstageLaterS₄ : M.mem stageLater S₄)
    (hstageEarlierOrd : M.IsOrdinal stageEarlier)
    (hstageLaterOrd : M.IsOrdinal stageLater)
    (hstageBelow : M.mem stageEarlier stageLater)
    (hrawPoolX : M.mem rawPool X)
    (recordEarlier : Js_robust_typical_stage_record_d rawPool rawQueries
      stageEarlier codeEarlier)
    (recordLater : Js_robust_typical_stage_record_d rawPool rawQueries
      stageLater codeLater) :
    ∃ (cut recordPool rows : M.Domain),
      M.mem cut X ∧
      (∀ stage, M.mem stage cut ↔ stage = stageEarlier ∨ stage = stageLater) ∧
      M.mem stageEarlier cut ∧ M.mem stageLater cut ∧
      stageEarlier ≠ stageLater ∧
      M.mem stageEarlier stageLater ∧
      M.IsOrdinal stageEarlier ∧ M.IsOrdinal stageLater ∧
      M.mem recordPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) recordPool cut rawPool ∧
      M.mem codeEarlier recordPool ∧ M.mem codeLater recordPool ∧
      M.mem rows X ∧
      Js_robust_typical_resident_bounded_origin_rows_d
        X cut rawPool rawQueries rows := by
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  have hstageEarlierX : M.mem stageEarlier X :=
    hX S₄ hS₄X stageEarlier hstageEarlierS₄
  have hstageLaterX : M.mem stageLater X :=
    hX S₄ hS₄X stageLater hstageLaterS₄
  obtain_dep ⟨queryEarlier, hqueryEarlier, hpairEarlier, hrowEarlier⟩ := recordEarlier
  obtain_dep ⟨queryLater, hqueryLater, hpairLater, hrowLater⟩ := recordLater
  obtain_dep ⟨cut, hcutX, hcutRead⟩ :=
    algebra.pair stageEarlier stageLater hstageEarlierX hstageLaterX
  have hstageEarlierCut : M.mem stageEarlier cut :=
    (hcutRead stageEarlier).mpr (Or.inl rfl)
  have hstageLaterCut : M.mem stageLater cut :=
    (hcutRead stageLater).mpr (Or.inr rfl)
  have hstagesNe : stageEarlier ≠ stageLater := by
    intro hstagesEq
    have hself : M.mem stageLater stageLater := hstagesEq ▸ hstageBelow
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) stageLater hself
  obtain_dep ⟨recordPool, hrecordPoolX, hrecordPool⟩ :=
    algebra.product cut rawPool hcutX hrawPoolX
  have hcodeEarlierPool : M.mem codeEarlier recordPool :=
    (hrecordPool codeEarlier).mpr
      ⟨stageEarlier, hstageEarlierCut, queryEarlier, hqueryEarlier, hpairEarlier⟩
  have hcodeLaterPool : M.mem codeLater recordPool :=
    (hrecordPool codeLater).mpr
      ⟨stageLater, hstageLaterCut, queryLater, hqueryLater, hpairLater⟩
  have hcodeEarlierX : M.mem codeEarlier X :=
    hX recordPool hrecordPoolX codeEarlier hcodeEarlierPool
  have hcodeLaterX : M.mem codeLater X :=
    hX recordPool hrecordPoolX codeLater hcodeLaterPool
  obtain_dep ⟨rows, hrowsX, hrowsRead⟩ :=
    algebra.pair codeEarlier codeLater hcodeEarlierX hcodeLaterX
  have horigin : Js_robust_typical_resident_bounded_origin_rows_d
      X cut rawPool rawQueries rows := by
    refine ⟨hrowsX, ?_, ?_, ?_⟩
    · intro stage query hrow
      obtain_dep ⟨point, hpair, hpoint⟩ := hrow
      rcases (hrowsRead point).mp hpoint with hpointEq | hpointEq
      · subst point
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpairEarlier hpair
        exact ⟨hstageEarlierCut, hqueryEarlier⟩
      · subst point
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpairLater hpair
        exact ⟨hstageLaterCut, hqueryLater⟩
    · intro stage query hrow
      obtain_dep ⟨point, hpair, hpoint⟩ := hrow
      rcases (hrowsRead point).mp hpoint with hpointEq | hpointEq
      · subst point
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpairEarlier hpair
        exact hrowEarlier
      · subst point
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpairLater hpair
        exact hrowLater
    · intro stage hstage
      rcases (hcutRead stage).mp hstage with hstageEq | hstageEq
      · subst stage
        exact ⟨queryEarlier, codeEarlier, hpairEarlier,
          (hrowsRead codeEarlier).mpr (Or.inl rfl)⟩
      · subst stage
        exact ⟨queryLater, codeLater, hpairLater,
          (hrowsRead codeLater).mpr (Or.inr rfl)⟩
  exact ⟨cut, recordPool, rows, hcutX, hcutRead,
    hstageEarlierCut, hstageLaterCut, hstagesNe, hstageBelow,
    hstageEarlierOrd, hstageLaterOrd, hrecordPoolX, hrecordPool,
    hcodeEarlierPool, hcodeLaterPool, hrowsX, horigin⟩

/-- The Round 108 bounded-origin producer applied to the two-stage row source.
The returned graph is internal, functional, bounded by `cut × rawPool`, and
has exact readback against the same original query relation on the whole cut. -/
theoremₛ js_robust_typical_resident_two_stage_query_graph_l
    {ω source X R S S₄ rawPool rawQueries stageEarlier stageLater
      codeEarlier codeLater : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X)
    (hstageEarlierS₄ : M.mem stageEarlier S₄)
    (hstageLaterS₄ : M.mem stageLater S₄)
    (hstageEarlierOrd : M.IsOrdinal stageEarlier)
    (hstageLaterOrd : M.IsOrdinal stageLater)
    (hstageBelow : M.mem stageEarlier stageLater)
    (hrawPoolX : M.mem rawPool X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (recordEarlier : Js_robust_typical_stage_record_d rawPool rawQueries
      stageEarlier codeEarlier)
    (recordLater : Js_robust_typical_stage_record_d rawPool rawQueries
      stageLater codeLater) :
    ∃ (cut rows queryGraph queryPool : M.Domain),
      M.mem cut X ∧
      (∀ stage, M.mem stage cut ↔ stage = stageEarlier ∨ stage = stageLater) ∧
      M.mem stageEarlier cut ∧ M.mem stageLater cut ∧
      M.mem rows X ∧
      Js_robust_typical_resident_bounded_origin_rows_d
        X cut rawPool rawQueries rows ∧
      M.mem queryGraph X ∧ M.mem queryPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryPool cut rawPool ∧
      Fn0_d cut rawPool queryGraph ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph ∧
      (∀ code, M.mem code queryGraph → M.mem code queryPool) ∧
      (∀ stage, M.mem stage cut → M.mem stage S) ∧
      (∀ stage query, Rd_entry_d stage query queryGraph ↔
        M.mem stage cut ∧ Rd_entry_d stage query rawQueries) := by
  obtain_dep ⟨cut, recordPool, rows, hcutX, hcutRead, hstageEarlierCut,
    hstageLaterCut, _hstagesNe, _hstageBelow, _hstageEarlierOrd,
    _hstageLaterOrd, _hrecordPoolX, _hrecordPool, _hcodeEarlierPool,
    _hcodeLaterPool, hrowsX, origin⟩ :=
    js_robust_typical_resident_two_stage_origin_rows_l V
      hX sourceModel theory hS₄X hstageEarlierS₄ hstageLaterS₄
      hstageEarlierOrd hstageLaterOrd hstageBelow hrawPoolX
      recordEarlier recordLater
  obtain_dep ⟨queryGraph, queryPool, hqueryGraphX, hqueryPoolX,
    hqueryPoolSpec, hqueryGraphFn, hqueryGraphFunction, hqueryGraphBound,
    hcutStages, hlocal⟩ :=
    js_robust_typical_resident_query_graph_of_bounded_origin_rows_l V
      hω hX sourceModel theory hcutX hrawPoolX hQueries origin
  exact ⟨cut, rows, queryGraph, queryPool, hcutX, hcutRead,
    hstageEarlierCut, hstageLaterCut, hrowsX, origin,
    hqueryGraphX, hqueryPoolX, hqueryPoolSpec, hqueryGraphFn,
    hqueryGraphFunction, hqueryGraphBound, hcutStages, hlocal⟩

/-- Any two graphs with exact bounded-origin readback agree on the finite
two-stage union.  This is the graph-consistency step for the same original
query relation; it does not identify queries at different stages. -/
theoremₛ js_robust_typical_resident_two_stage_graph_agreement_l
    {cut rawQueries graphEarlier graphLater stageEarlier stageLater : M.Domain}
    (hcutRead : ∀ stage, M.mem stage cut ↔ stage = stageEarlier ∨ stage = stageLater)
    (hgraphEarlier : ∀ stage query, Rd_entry_d stage query graphEarlier ↔
      M.mem stage cut ∧ Rd_entry_d stage query rawQueries)
    (hgraphLater : ∀ stage query, Rd_entry_d stage query graphLater ↔
      M.mem stage cut ∧ Rd_entry_d stage query rawQueries)
    (stage query : M.Domain)
    (hstage : stage = stageEarlier ∨ stage = stageLater) :
    Rd_entry_d stage query graphEarlier ↔ Rd_entry_d stage query graphLater := by
  have hstageCut : M.mem stage cut := (hcutRead stage).mpr hstage
  exact (hgraphEarlier stage query).trans (hgraphLater stage query).symm

/-- Transport one actual colour trace through any graph having exact
bounded-origin readback at the selected stage. -/
theoremₛ js_robust_typical_resident_bounded_graph_same_trace_at_stage_l
    {S cut rawPool rawQueries queryGraph base colours stage trace : M.Domain}
    (hQueries : Fn0_d S rawPool rawQueries)
    (hgraph : ∀ stage query, Rd_entry_d stage query queryGraph ↔
      M.mem stage cut ∧ Rd_entry_d stage query rawQueries)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hstageCut : M.mem stage cut)
    (hstageColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours) :
    Js_robust_typical_restriction_d base queryGraph stage trace ∧
      (∀ z, M.mem z trace ↔
        M.mem z base ∧ ∃ q, M.mem q rawPool ∧
          Rd_entry_d stage q rawQueries ∧ M.mem z q) := by
  have hglobal := ((hColourRead stage trace).mp hstageColour).2
  have hrestriction : Js_robust_typical_restriction_d base queryGraph stage trace := by
    intro z
    constructor
    · intro hz
      obtain_dep ⟨hzbase, q, hq, hzq⟩ := (hglobal z).mp hz
      exact ⟨hzbase, q, (hgraph stage q).mpr ⟨hstageCut, hq⟩, hzq⟩
    · rintro ⟨hzbase, q, hq, hzq⟩
      exact (hglobal z).mpr ⟨hzbase, q, ((hgraph stage q).mp hq).2, hzq⟩
  refine ⟨hrestriction, ?_⟩
  intro z
  constructor
  · intro hz
    obtain_dep ⟨hzbase, q, hq, hzq⟩ := (hglobal z).mp hz
    exact ⟨hzbase, q, (hQueries.bound_l hq).2, hq, hzq⟩
  · rintro ⟨hzbase, q, _hqPool, hq, hzq⟩
    exact (hglobal z).mpr ⟨hzbase, q, hq, hzq⟩

/-- End-to-end two-stage consumer.  The common graph is constructed by the
Round 108 bounded-origin producer.  The original Round 108 trace consumer is
then run at both actual stages; its two graphs are proved to agree with the
common graph, and with each other, on the finite stage union. -/
theoremₛ js_robust_typical_resident_two_stage_same_trace_l
    {ω source X R S S₄ rawPool rawQueries base colours traceEarlier traceLater
      stageEarlier stageLater codeEarlier codeLater : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X)
    (hstageEarlierS₄ : M.mem stageEarlier S₄)
    (hstageLaterS₄ : M.mem stageLater S₄)
    (hstageEarlierOrd : M.IsOrdinal stageEarlier)
    (hstageLaterOrd : M.IsOrdinal stageLater)
    (hstageBelow : M.mem stageEarlier stageLater)
    (hrawPoolX : M.mem rawPool X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (recordEarlier : Js_robust_typical_stage_record_d rawPool rawQueries
      stageEarlier codeEarlier)
    (recordLater : Js_robust_typical_stage_record_d rawPool rawQueries
      stageLater codeLater)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hstageEarlierColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stageEarlier traceEarlier colours)
    (hstageLaterColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stageLater traceLater colours) :
    ∃ (cut rows queryGraph queryPool consumerGraphEarlier consumerGraphLater : M.Domain),
      M.mem cut X ∧
      (∀ stage, M.mem stage cut ↔ stage = stageEarlier ∨ stage = stageLater) ∧
      M.mem stageEarlier cut ∧ M.mem stageLater cut ∧
      M.mem rows X ∧
      Js_robust_typical_resident_bounded_origin_rows_d
        X cut rawPool rawQueries rows ∧
      M.mem queryGraph X ∧ M.mem queryPool X ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryPool cut rawPool ∧
      Fn0_d cut rawPool queryGraph ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) queryGraph ∧
      (∀ code, M.mem code queryGraph → M.mem code queryPool) ∧
      (∀ stage, M.mem stage cut → M.mem stage S) ∧
      (∀ stage query, Rd_entry_d stage query queryGraph ↔
        M.mem stage cut ∧ Rd_entry_d stage query rawQueries) ∧
      M.mem consumerGraphEarlier X ∧
      Fn0_d cut rawPool consumerGraphEarlier ∧
      M.mem consumerGraphLater X ∧
      Fn0_d cut rawPool consumerGraphLater ∧
      (∀ stage query, stage = stageEarlier ∨ stage = stageLater →
        (Rd_entry_d stage query queryGraph ↔
          Rd_entry_d stage query consumerGraphEarlier)) ∧
      (∀ stage query, stage = stageEarlier ∨ stage = stageLater →
        (Rd_entry_d stage query queryGraph ↔
          Rd_entry_d stage query consumerGraphLater)) ∧
      (∀ stage query, stage = stageEarlier ∨ stage = stageLater →
        (Rd_entry_d stage query consumerGraphEarlier ↔
          Rd_entry_d stage query consumerGraphLater)) ∧
      Js_robust_typical_restriction_d base queryGraph stageEarlier traceEarlier ∧
      Js_robust_typical_restriction_d base queryGraph stageLater traceLater ∧
      (∀ z, M.mem z traceEarlier ↔
        M.mem z base ∧ ∃ q, M.mem q rawPool ∧
          Rd_entry_d stageEarlier q rawQueries ∧ M.mem z q) ∧
      (∀ z, M.mem z traceLater ↔
        M.mem z base ∧ ∃ q, M.mem q rawPool ∧
          Rd_entry_d stageLater q rawQueries ∧ M.mem z q) := by
  obtain_dep ⟨cut, rows, queryGraph, queryPool, hcutX, hcutRead,
    hstageEarlierCut, hstageLaterCut, hrowsX, origin,
    hqueryGraphX, hqueryPoolX, hqueryPoolSpec, hqueryGraphFn,
    hqueryGraphFunction, hqueryGraphBound, hcutStages, hlocal⟩ :=
    js_robust_typical_resident_two_stage_query_graph_l V
      hω hX sourceModel theory hS₄X hstageEarlierS₄ hstageLaterS₄
      hstageEarlierOrd hstageLaterOrd hstageBelow hrawPoolX hQueries
      recordEarlier recordLater
  obtain_dep ⟨consumerGraphEarlier, hconsumerGraphEarlierX,
    hconsumerGraphEarlierFn, hconsumerLocalEarlier, _hrestrictEarlier,
    _hpayloadEarlier⟩ :=
    js_robust_typical_resident_bounded_origin_same_trace_l V (stage := stageEarlier)
      hω hX sourceModel theory hcutX hrawPoolX hQueries origin
      hColourRead stageEarlier hstageEarlierCut hstageEarlierColour
  obtain_dep ⟨consumerGraphLater, hconsumerGraphLaterX,
    hconsumerGraphLaterFn, hconsumerLocalLater, _hrestrictLater,
    _hpayloadLater⟩ :=
    js_robust_typical_resident_bounded_origin_same_trace_l V (stage := stageLater)
      hω hX sourceModel theory hcutX hrawPoolX hQueries origin
      hColourRead stageLater hstageLaterCut hstageLaterColour
  have hagreeEarlier := js_robust_typical_resident_two_stage_graph_agreement_l
    hcutRead hlocal hconsumerLocalEarlier
  have hagreeLater := js_robust_typical_resident_two_stage_graph_agreement_l
    hcutRead hlocal hconsumerLocalLater
  have hagreeConsumers (stage query : M.Domain)
      (hstage : stage = stageEarlier ∨ stage = stageLater) :
      Rd_entry_d stage query consumerGraphEarlier ↔
        Rd_entry_d stage query consumerGraphLater :=
    (hagreeEarlier stage query hstage).symm.trans (hagreeLater stage query hstage)
  have hcommonEarlier :=
    js_robust_typical_resident_bounded_graph_same_trace_at_stage_l V
      hQueries hlocal hColourRead hstageEarlierCut hstageEarlierColour
  have hcommonLater :=
    js_robust_typical_resident_bounded_graph_same_trace_at_stage_l V
      hQueries hlocal hColourRead hstageLaterCut hstageLaterColour
  exact ⟨cut, rows, queryGraph, queryPool, consumerGraphEarlier, consumerGraphLater,
    hcutX, hcutRead, hstageEarlierCut, hstageLaterCut, hrowsX, origin,
    hqueryGraphX, hqueryPoolX, hqueryPoolSpec, hqueryGraphFn,
    hqueryGraphFunction, hqueryGraphBound, hcutStages, hlocal,
    hconsumerGraphEarlierX, hconsumerGraphEarlierFn,
    hconsumerGraphLaterX, hconsumerGraphLaterFn,
    hagreeEarlier, hagreeLater, hagreeConsumers,
    hcommonEarlier.1, hcommonLater.1, hcommonEarlier.2, hcommonLater.2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
