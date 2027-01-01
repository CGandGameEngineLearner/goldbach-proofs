import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverNumberingModestJensenHistory


/-!
# Actual bounded stages for the local covering-numbering history

This draft replaces the `modest` history premise by actual Jensen stages.  The
upper stage contains the selected original numbering graph.  A strictly lower
stage contains the set parameter and the two ordinal parameters, but not the
graph.  Minimality of the graph's first appearance orders that lower stage
before the unique fresh macrostep.  The predecessor's predicate structure is
then constructed on that actual layer, rather than assumed through
`support_at` or `predicate_at`.

The last theorem treats a general predicate only on its actual bounded
truncation.  It produces the predecessor predicate code, but does not claim
that the predicate itself is an element of the predecessor layer.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

section EdgeGeometry

include Z

variable {A a p X Y : M.Domain}

private theorem js_cover_numbering_successor_value_l
    (op : M.IsOrdinal p) (successor : M.SuccessorOf a p)
    (previous : Ja_value_d A p X) (step : Ja_step_d A X Y) :
    Ja_value_d A a Y := by
  obtain_dep ⟨W, hW⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A a
  have hStep : Ja_step_d A X W :=
    ja_successor_l (ZF.models_kpi_l Z) op successor previous hW
  have hEq : Y = W := ja_step_unique_l (ZF.models_kpi_l Z) step hStep
  exact hEq.symm ▸ hW

private theorem js_cover_numbering_below_successor_l
    {b a p : M.Domain}
    (_ob : M.IsOrdinal b) (op : M.IsOrdinal p)
    (successor : M.SuccessorOf a p) (ba : M.mem b a) :
    M.MemberSubset b p := by
  rcases (successor b).mp ba with hb | same
  · exact op.transitive b hb
  · have eq : b = p := Z.1.eq_of_same_members b p same
    subst p
    exact fun _ h => h

private theorem js_cover_numbering_fresh_edge_eq_l
    {A f s a₀ p₀ X₀ Y₀ : M.Domain}
    (edge₀ : Js_cover_numbering_first_appearance_step_d A f s a₀ p₀ X₀ Y₀)
    {p a X Y : M.Domain}
    (op : M.IsOrdinal p) (successor : M.SuccessorOf a p)
    (previous : Ja_value_d A p X) (step : Ja_step_d A X Y)
    (appears : M.mem f Y) (fresh : ¬ M.mem f X) :
    a = a₀ ∧ p = p₀ ∧ X = X₀ ∧ Y = Y₀ := by
  have oa : M.IsOrdinal a := KP.successor_isOrdinal (ZF.modelsKP Z) op successor
  have oa₀ : M.IsOrdinal a₀ :=
    KP.successor_isOrdinal (ZF.modelsKP Z) edge₀.predecessor_ordinal edge₀.successor
  have valueY : Ja_value_d A a Y :=
    js_cover_numbering_successor_value_l Z op successor previous step
  have valueY₀ : Ja_value_d A a₀ Y₀ :=
    js_cover_numbering_successor_value_l Z edge₀.predecessor_ordinal
      edge₀.successor edge₀.previous_layer edge₀.step
  have notSmall : ¬ M.mem a a₀ := by
    intro haa
    exact edge₀.minimal a haa Y valueY appears
  have notLarge : ¬ M.mem a₀ a := by
    intro ha₀a
    have sub : M.MemberSubset a₀ p :=
      js_cover_numbering_below_successor_l Z oa₀ op successor ha₀a
    obtain_dep ⟨W, hW⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A p
    have fW : M.mem f W :=
      ja_value_mono_l (ZF.models_kpi_l Z) sub valueY₀ hW f edge₀.appears
    have e : X = W := ja_value_unique_l (ZF.models_kpi_l Z) previous hW
    exact fresh (e.symm ▸ fW)
  have aa₀ : a = a₀ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa oa₀ with eq | lt | gt
    · exact eq
    · exact (notSmall lt).elim
    · exact (notLarge gt).elim
  cases aa₀
  have pp₀ : p = p₀ :=
    Structure.SuccessorOf.predecessor_eq Z.1 op successor edge₀.successor
  cases pp₀
  have xx₀ : X = X₀ := ja_value_unique_l (ZF.models_kpi_l Z) previous edge₀.previous_layer
  cases xx₀
  have yy₀ : Y = Y₀ := ja_step_unique_l (ZF.models_kpi_l Z) step edge₀.step
  exact ⟨rfl, rfl, rfl, yy₀⟩

/-- Construct the actual predicate relation in the successor layer using its
    cutoff of the predicate and bounded separation in its rudimentary closure. -/
private theorem js_cover_numbering_predicate_relation_mem_l
    {A X Y c P : M.Domain} (trans : M.TransitiveSet X)
    (step : Ja_step_d A X Y) (hP : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A P) : M.mem P Y := by
  obtain_dep ⟨closed, _, XY⟩ := ja_step_spec_l (ZF.models_kpi_l Z) step
  obtain_dep ⟨B, BY, cut⟩ := ja_next_trace_l (ZF.models_kpi_l Z) step
  obtain_dep ⟨T, TY, transT, XT, pairs⟩ := rd_kpair_bound_l (ZF.modelsKP Z) closed.1 XY trans
  let φ : Delta0UnarySchema 2 :=
    { code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2) (.conj
        (kpair0_m (.bound 2) (.bound 1) .newest)
        (.disj (.mem (.bound 1) .newest)
          (.conj (Formula.extensionalEq (.bound 1) .newest) (.mem (.bound 1) (.bound 4))))))
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
        (.disj (.mem ..) (.conj (.atom ..) (.mem ..))))) }
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => B), fun _ => X⟩
  have read (p : M.Domain) : φ.toUnarySchema.denote ρ p ↔
      ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ KPair_d M p x y ∧
        (M.mem x y ∨ x = y ∧ M.mem x B) := by
    simp only [schema_eval, φ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff, Formula.satisfies_mem_iff, kpair0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have bounds (i : Fin 2) : M.mem (ρ.bound i) Y ∧ M.MemberSubset (ρ.bound i) T := by
    rcases Fin.eq_zero_or_eq_succ i with eq | ⟨j, eq⟩
    · subst i
      exact ⟨XY, XT⟩
    · subst i
      exact ⟨BY, fun x hx => XT x (cut.1 x hx).1⟩
  obtain_dep ⟨Q, QY, hQ⟩ := rd_bounded_filter_l (ZF.modelsKP Z) closed.1
    (ja_step_trans_l (ZF.models_kpi_l Z) trans step) TY transT φ ρ bounds
  have same : Q = P := Z.1.eq_of_same_members Q P fun p => by
    constructor
    · intro hp
      obtain_dep ⟨x, xX, y, yX, pair, h⟩ := (read p).mp ((hQ p).mp hp).2
      have atom : M.mem x y ∨ x = y ∧ M.mem x A :=
        h.elim Or.inl (fun ⟨e, hB⟩ => Or.inr ⟨e, (cut.1 x hB).2⟩)
      obtain_dep ⟨q, qpair, qP⟩ := (hP.2.2 x y).mpr ⟨xX, yX, atom⟩
      exact ((kp_pair_l (ZF.modelsKP Z)).unique pair qpair).symm ▸ qP
    · intro hp
      obtain_dep ⟨x, y, pair⟩ := hP.1.2.2.1 p hp
      have ⟨xX, yX, atom⟩ := (hP.2.2 x y).mp ⟨p, pair, hp⟩
      have h : M.mem x y ∨ x = y ∧ M.mem x B :=
        atom.elim Or.inl (fun ⟨e, hA⟩ => Or.inr ⟨e, cut.2 x xX hA⟩)
      exact (hQ p).mpr ⟨pairs x y p xX yX pair, (read p).mpr ⟨x, xX, y, yX, pair, h⟩⟩
  exact same ▸ QY

end EdgeGeometry

section ActualSetParameterStages

variable {ω A s t T b L β μ f : M.Domain}

/-- A lower actual parameter stage and an upper appearance stage produce the
    modest history without either history field as an input. -/
theoremₛ js_cover_numbering_modest_history_of_actual_layers_l
    (hω : M.IsOmega ω)
    (os : M.IsOrdinal s)
    (top_bounded : M.mem t s)
    (top_layer : Ja_value_d A t T)
    (appears : M.mem f T)
    (lower_bounded : M.mem b t)
    (lower_layer : Ja_value_d A b L)
    (A_L : M.mem A L) (β_L : M.mem β L) (μ_L : M.mem μ L)
    (lower_fresh : ¬ M.mem f L)
    (βs : M.mem β s) (μs : M.mem μ s)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ) :
    ∃ c P, Js_cover_numbering_modest_history_d Z ω A P s c t T β μ f ∧
      M.mem P T := by
  have ot : M.IsOrdinal t := os.mem top_bounded
  have appearance := js_cover_first_appearance_l Z ot top_layer appears
  obtain_dep ⟨a, p, X, Y, edge⟩ := appearance.edge
  have valueY : Ja_value_d A a Y :=
    js_cover_numbering_successor_value_l Z edge.predecessor_ordinal
      edge.successor edge.previous_layer edge.step
  have oa : M.IsOrdinal a :=
    KP.successor_isOrdinal (ZF.modelsKP Z) edge.predecessor_ordinal edge.successor
  have ob : M.IsOrdinal b := ot.mem lower_bounded
  have ba : M.mem b a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ob oa with eq | lt | gt
    · subst b
      have e : Y = L := ja_value_unique_l (ZF.models_kpi_l Z) valueY lower_layer
      exact (lower_fresh (e ▸ edge.appears)).elim
    · exact lt
    · have fL : M.mem f L :=
        ja_value_mono_l (ZF.models_kpi_l Z) (ob.transitive a gt) valueY lower_layer f edge.appears
      exact (lower_fresh fL).elim
  have bp : M.MemberSubset b p :=
    js_cover_numbering_below_successor_l Z ob edge.predecessor_ordinal edge.successor ba
  have supportX := ja_value_mono_l (ZF.models_kpi_l Z) bp lower_layer edge.previous_layer
  have AX : M.mem A X := supportX A A_L
  have βX : M.mem β X := supportX β β_L
  have μX : M.mem μ X := supportX μ μ_L
  have A_subset_X : M.MemberSubset A X :=
    fun x hx => ja_value_trans_l (ZF.models_kpi_l Z) edge.previous_layer A AX x hx
  obtain_dep ⟨c, P, hP⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨β, βX⟩ A_subset_X
  have PY : M.mem P Y := js_cover_numbering_predicate_relation_mem_l Z
    (ja_value_trans_l (ZF.models_kpi_l Z) edge.previous_layer) edge.step hP
  have aT : M.MemberSubset a t := by
    rcases edge.bound with eq | small
    · exact eq ▸ fun _ h => h
    · exact ot.transitive a small
  have PT : M.mem P T :=
    ja_value_mono_l (ZF.models_kpi_l Z) aT valueY top_layer P PY
  refine ⟨c, P, {
    omega := hω
    top_bounded := top_bounded
    top_layer := top_layer
    appears := appears
    support_at := ?_
    predicate_at := ?_
    β_bounded := βs
    μ_bounded := μs
    injection := inj
  }, PT⟩
  · intro p' a' X' Y' op' successor' previous' step' appears' fresh' as'
    have eqs := js_cover_numbering_fresh_edge_eq_l Z edge
      op' successor' previous' step' appears' fresh'
    exact ⟨b, L, eqs.1.symm ▸ ba, lower_layer, A_L, β_L, μ_L⟩
  · intro p' a' X' Y' op' successor' previous' step' appears' fresh' as'
    have eqs := js_cover_numbering_fresh_edge_eq_l Z edge
      op' successor' previous' step' appears' fresh'
    exact eqs.2.2.1.symm ▸ hP

end ActualSetParameterStages

section ActualNumberingCode

variable {ω μ Ω A s B t T b L β f : M.Domain}

/-- The actual-stage history immediately produces the selected graph's bounded
    `Δ₀` code in the terminal Jensen layer. -/
theoremₛ js_cover_actual_stage_numbering_code_l
    (hω : M.IsOmega ω)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (μΩ : M.mem μ Ω) (βΩ : M.mem β Ω)
    (segment_level : Ja_value_d A s B)
    (top_bounded : M.mem t s)
    (top_layer : Ja_value_d A t T)
    (appears : M.mem f T)
    (lower_bounded : M.mem b t)
    (lower_layer : Ja_value_d A b L)
    (A_L : M.mem A L) (β_L : M.mem β L) (μ_L : M.mem μ L)
    (lower_fresh : ¬ M.mem f L)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ) :
    ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n) (Q : M.Domain),
      Formula.IsDelta0 φ.code.erase ∧ M.mem Q B ∧
      (∀ i, M.mem (ρ.bound i) B) ∧
      ∀ p, M.mem p f ↔ M.mem p Q ∧ φ.denote ρ p := by
  obtain_dep ⟨cH, P, history, PT⟩ :=
    js_cover_numbering_modest_history_of_actual_layers_l Z hω os top_bounded
      top_layer appears lower_bounded lower_layer A_L β_L μ_L lower_fresh
      (Ωs β βΩ) (Ωs μ μΩ) inj
  have PB : M.mem P B :=
    ja_value_mono_l (ZF.models_kpi_l Z) (os.transitive t top_bounded) top_layer segment_level P PT
  obtain_dep ⟨_a, _p, _X, _Y, _D, _dX, _dBound, _fD, _definable, _firstStep,
    n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
    js_cover_numbering_modest_history_production_l Z history os segment_level PB
  exact ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩

end ActualNumberingCode

section ActualSelectedNumbering

variable {ω μ Ω c K₀ X R K' B R' A s : M.Domain}

/-- The original successor numbering is coded from actual upper and lower
    stages; no `modest` history premise remains. -/
theoremₛ js_cover_selected_early_numbering_codes_of_actual_stages_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (segment_level : Ja_value_d A s B)
    (actualStages : ∀ {β f : M.Domain}, M.mem β Ω → M.mem μ β →
      M.mem f X → M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ →
      ∃ t T b L, M.mem t s ∧ Ja_value_d A t T ∧ M.mem f T ∧
        M.mem b t ∧ Ja_value_d A b L ∧
        M.mem A L ∧ M.mem β L ∧ M.mem μ L ∧ ¬ M.mem f L) :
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
    obtain_dep ⟨t, T, b, L, ts, top, appears, bt, lower, A_L, β_L, μ_L, fresh⟩ :=
      actualStages βΩ large fX inj
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_actual_stage_numbering_code_l Z source.omega os Ωs μΩ βΩ
        segment_level ts top appears bt lower A_L β_L μ_L fresh inj
    exact ⟨f, fX, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩

end ActualSelectedNumbering

section ActualLargestCardinalConsumer

variable {ω μ Ω c K₀ X R K' B R' A s : M.Domain}

/-- The actual-stage selected codes feed the original truncation consumer and
    yield the same largest internal cardinal conclusion. -/
theoremₛ js_cover_truncation_largest_cardinal_of_actual_stages_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (segment_level : Ja_value_d A s B)
    (actualStages : ∀ {β f : M.Domain}, M.mem β Ω → M.mem μ β →
      M.mem f X → M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ →
      ∃ t T b L, M.mem t s ∧ Ja_value_d A t T ∧ M.mem f T ∧
        M.mem b t ∧ Ja_value_d A b L ∧
        M.mem A L ∧ M.mem β L ∧ M.mem μ L ∧ ¬ M.mem f L)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z B μ := by
  have early := js_cover_selected_early_numbering_codes_of_actual_stages_l Z source next
    segment model height subset os Ωs segment_level actualStages
  exact js_cover_selected_truncation_largest_cardinal_l Z source next segment height early cardμ

end ActualLargestCardinalConsumer

section ActualBoundedPredicate

variable {A f s t T B : M.Domain}

/-- For a general predicate, the actual first predecessor carries the correct
    bounded predicate code.  This theorem deliberately does not assert
    `A ∈ X`; that membership is available only in the set-parameter theorem. -/
theoremₛ js_cover_actual_bounded_predicate_code_l
    (os : M.IsOrdinal s) (ts : M.mem t s)
    (top : Ja_value_d A t T) (fT : M.mem f T)
    (bounded : ∀ p a X Y,
      M.IsOrdinal p → M.SuccessorOf a p →
      Ja_value_d A p X → Ja_step_d A X Y →
      M.mem f Y → ¬ M.mem f X →
      (∃ x, M.mem x X) ∧ M.MemberSubset A X)
    (segment_level : Ja_value_d A s B) :
    ∃ a p X Y c P,
      Js_cover_numbering_first_appearance_step_d A f t a p X Y ∧
      Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A P ∧ M.mem P B := by
  have ot : M.IsOrdinal t := os.mem ts
  have appearance := js_cover_first_appearance_l Z ot top fT
  obtain_dep ⟨a, p, X, Y, edge⟩ := appearance.edge
  obtain_dep ⟨nonempty, A_subset_X⟩ := bounded p a X Y
    edge.predecessor_ordinal edge.successor edge.previous_layer edge.step
    edge.appears edge.fresh
  obtain_dep ⟨c, P, hP⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z nonempty A_subset_X
  have PY : M.mem P Y := js_cover_numbering_predicate_relation_mem_l Z
    (ja_value_trans_l (ZF.models_kpi_l Z) edge.previous_layer) edge.step hP
  have valueY : Ja_value_d A a Y :=
    js_cover_numbering_successor_value_l Z edge.predecessor_ordinal
      edge.successor edge.previous_layer edge.step
  have aT : M.MemberSubset a t := by
    rcases edge.bound with eq | small
    · exact eq ▸ fun _ h => h
    · exact ot.transitive a small
  have PT : M.mem P T :=
    ja_value_mono_l (ZF.models_kpi_l Z) aT valueY top P PY
  have PB : M.mem P B :=
    ja_value_mono_l (ZF.models_kpi_l Z) (os.transitive t ts) top segment_level P PT
  exact ⟨a, p, X, Y, c, P, edge, hP, PB⟩

end ActualBoundedPredicate

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
