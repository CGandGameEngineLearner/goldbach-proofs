import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreInductiveCutFromNativeComparison
import Conjectures.YesMetaSetTheory.SharpMomegaBoundedSequenceGraph.IndexedTreeCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed


/-! # Active extender queries at a retained local core cut

A comparison of the larger carriers supplies the images of a selected-row
table and an operation key. The two original indexed applications identify the
completed extenders at the same index. An active query with fixed coordinates
then has the same answer on the two extenders. The bounded Jensen presentation
uses these answers and the passive predicate readback in its successor steps.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The test set `B` belongs to the component at support `a` in the complete
extender graph `H`. The pair bounds give the query a bounded formula. -/
set_predicate Js_local_core_active_measure_d / js_local_core_active_measure_m (H a B) in M :=
  ⟪∃ p ∈ H, ∃ s ∈ p, ∃ U ∈ s, kpair0_sat_l(p, a, U) ∧ B ∈ U⟫

private theorem js_local_core_active_measure_delta_l {n : Nat} (H a B : Term n) :
    (js_local_core_active_measure_m H a B).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.mem ..))))

/-- The bounded formula reads a component of the original complete graph. -/
theoremₛ js_local_core_active_measure_read_l {H a B : M.Domain} :
    Js_local_core_active_measure_d H a B ↔ ∃ U, Rd_entry_d a U H ∧ M.mem B U := by
  constructor
  · rintro ⟨p, hp, _, _, U, _, pair, hB⟩
    exact ⟨U, ⟨p, pair, hp⟩, hB⟩
  · rintro ⟨U, ⟨p, pair, hp⟩, hB⟩
    obtain ⟨s, hsp, hUs⟩ := (kpair_union_l M pair U).mpr (Or.inr rfl)
    exact ⟨p, hp, s, hsp, U, hUs, pair, hB⟩

/-- Original tree, selected-row function, and indexed application at one
operation. `index` is the completed extender index of that application. -/
def Js_local_core_native_indexed_operation_d (ω rows stage index : M.Domain) : Prop :=
  ∃ root length order models maps moves owners,
    It_tree_core_d Z ω root length order models maps moves ∧
    Steel_indexed_moves_d Z ω models moves owners rows ∧
    Steel_indexed_application_d ω models moves owners rows stage index

/-- Query the completed graph in the original selected row. -/
def Js_local_core_indexed_active_query_d (rows stage index a B : M.Domain) : Prop :=
  ∃ r κ H U, Rd_entry_d stage r rows ∧ Rd_triple_d r index κ H ∧
    Rd_entry_d a U H ∧ M.mem B U

private theoremₛ js_local_core_indexed_active_query_read_l
    {rows stage index r κ H : M.Domain} (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows)
    (entry : Rd_entry_d stage r rows) (tag : Rd_triple_d r index κ H) (a B : M.Domain) :
    Js_local_core_indexed_active_query_d rows stage index a B ↔
      Js_local_core_active_measure_d H a B := by
  constructor
  · rintro ⟨s, ξ, G, U, otherEntry, otherTag, component, measured⟩
    have rowEq := fn.2 stage s r otherEntry entry
    subst s
    have graphEq := (otherTag.unique_l tag).2.2
    exact js_local_core_active_measure_read_l.mpr ⟨U, graphEq ▸ component, measured⟩
  · intro query
    obtain ⟨U, component, measured⟩ := js_local_core_active_measure_read_l.mp query
    exact ⟨r, κ, H, U, entry, tag, component, measured⟩

/-- Transport the table entry, use target row uniqueness, then read the image
of the completed graph through the two Kuratowski pairs of the row. -/
private theoremₛ js_local_core_native_active_graph_image_l
    {ω c d X R Y S j rows rows' stage stage' index index' r r' κ κ' H H' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (tableImage : Rd_entry_d rows rows' j) (stageImage : Rd_entry_d stage stage' j)
    (rightFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows')
    (leftEntry : Rd_entry_d stage r rows) (rightEntry : Rd_entry_d stage' r' rows')
    (leftTag : Rd_triple_d r index κ H) (rightTag : Rd_triple_d r' index' κ' H') :
    Rd_entry_d index index' j ∧ Rd_entry_d H H' j := by
  have rX : M.mem r X := by
    obtain ⟨p, pair, hp⟩ := leftEntry
    have rowsX := map.1.1.input_mem_of_pairMember tableImage
    exact (pair.mem_l M tX (tX rows rowsX p hp)).2
  obtain_dep ⟨rImage, _, rowEdge⟩ := map.1.1.2.2 r rX
  have imageEntry := (map.entry_l Z hω tX tY source target stageImage rowEdge tableImage).mp leftEntry
  have rowEq := rightFn.2 stage' rImage r' imageEntry rightEntry
  subst rImage
  obtain_dep ⟨s, inner, outer⟩ := leftTag
  obtain ⟨indexX, sX⟩ := outer.mem_l M tX rX
  obtain ⟨κX, HX⟩ := inner.mem_l M tX sX
  obtain_dep ⟨indexImage, _, indexEdge⟩ := map.1.1.2.2 index indexX
  obtain_dep ⟨sImage, _, innerEdge⟩ := map.1.1.2.2 s sX
  obtain_dep ⟨κImage, _, criticalEdge⟩ := map.1.1.2.2 κ κX
  obtain_dep ⟨HImage, _, graphEdge⟩ := map.1.1.2.2 H HX
  have targetOuter := (map.kpair_l Z hω tX tY source target rowEdge indexEdge innerEdge).mp outer
  have targetInner := (map.kpair_l Z hω tX tY source target innerEdge criticalEdge graphEdge).mp inner
  have imageTag : Rd_triple_d r' indexImage κImage HImage := ⟨sImage, targetInner, targetOuter⟩
  have coordinates := imageTag.unique_l rightTag
  exact ⟨coordinates.1 ▸ indexEdge, coordinates.2.2 ▸ graphEdge⟩

/-- Same-index agreement on every retained test whose support and test set are
fixed by the actual comparison. For a fixed original index, the transported
row determines the second index. The original steps also identify the
completed graphs when the applied payload is a proper short restriction. -/
theoremₛ js_local_core_native_same_index_query_agreement_l
    {ω c d X R Y S j rows rows' stage stage' index index' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (tableImage : Rd_entry_d rows rows' j) (stageImage : Rd_entry_d stage stage' j)
    (indexRead : index = index' ∨ Rd_entry_d index index j)
    (left : Js_local_core_native_indexed_operation_d Z ω rows stage index)
    (right : Js_local_core_native_indexed_operation_d Z ω rows' stage' index') :
    index = index' ∧ ∀ a B, Rd_entry_d a a j → Rd_entry_d B B j →
      (Js_local_core_indexed_active_query_d rows stage index a B ↔
        Js_local_core_indexed_active_query_d rows' stage' index' a B) := by
  obtain_dep ⟨_, _, _, _, _, _, _, leftTree, leftMoves, leftApplication⟩ := left
  obtain_dep ⟨_, _, _, _, _, _, _, rightTree, rightMoves, rightApplication⟩ := right
  obtain_dep ⟨_, _, _, _, _, _, _, κ, _, _, _, r, H,
    _, _, _, _, _, _, _, _, _, _, _, leftEntry, _, leftTag, _⟩ :=
    leftApplication.original_step_l Z leftTree
  obtain_dep ⟨_, _, _, _, _, _, _, κ', _, _, _, r', H',
    _, _, _, _, _, _, _, _, _, _, _, rightEntry, _, rightTag, _⟩ :=
    rightApplication.original_step_l Z rightTree
  obtain ⟨indexEdge, graphEdge⟩ := js_local_core_native_active_graph_image_l Z hω tX tY source target
    map tableImage stageImage rightMoves.row_function leftEntry rightEntry leftTag rightTag
  have indexEq : index = index' :=
    indexRead.elim id (fun edge => map.1.1.1.2 index index index' edge indexEdge)
  refine ⟨indexEq, ?_⟩
  intro a B ha hB
  let ρ (F : M.Domain) : Env M 3 := ⟨Fin.cases B (Fin.cases a (fun _ => F)), fun _ => F⟩
  let φ : Formula 1 3 := js_local_core_active_measure_m (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := js_local_core_active_measure_m_freeClosed _ _ _ rfl rfl rfl
  have bounded : φ.IsDelta0 := js_local_core_active_measure_delta_l ..
  have read (F : M.Domain) : Formula.satisfies (ρ F) φ ↔ Js_local_core_active_measure_d F a B :=
    js_local_core_active_measure_sat_l Z.1 (ρ F) (.bound 2) (.bound 1) .newest
  have comparison := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tX tY source target map φ closed bounded
    (ρ H) (ρ H') (Fin.cases hB (Fin.cases ha (fun _ => graphEdge)))
  exact (js_local_core_indexed_active_query_read_l Z leftMoves.row_function leftEntry leftTag a B).trans
    ((read H).symm.trans (comparison.trans ((read H').trans
      (js_local_core_indexed_active_query_read_l Z rightMoves.row_function rightEntry rightTag a B).symm)))

/-- The actual predicate for the bounded Jensen presentation is read on the
retained test set. Active tests use a pair of a support and a test set. -/
def Js_local_core_indexed_successor_predicate_d
    (tests passive rows stage index A : M.Domain) : Prop :=
  ∀ x, M.mem x A ↔ M.mem x tests ∧ (M.mem x passive ∨
    ∃ a B, KPair_d M x a B ∧ Js_local_core_indexed_active_query_d rows stage index a B)

/-- Read both successor predicates using the retained passive and active tests. -/
theoremₛ js_local_core_indexed_successor_predicates_agree_l
    {tests P E F rows rows' stage stage' index A A' j : M.Domain}
    (transitiveP : M.TransitiveSet P) (testsInside : M.MemberSubset tests P)
    (fixed : ∀ x, M.mem x P → Rd_entry_d x x j)
    (passive : ∀ x, M.mem x P → (M.mem x E ↔ M.mem x F))
    (active : ∀ a B, Rd_entry_d a a j → Rd_entry_d B B j →
      (Js_local_core_indexed_active_query_d rows stage index a B ↔
        Js_local_core_indexed_active_query_d rows' stage' index a B))
    (leftRead : Js_local_core_indexed_successor_predicate_d tests E rows stage index A)
    (rightRead : Js_local_core_indexed_successor_predicate_d tests F rows' stage' index A') :
    ∀ x, M.mem x A ↔ M.mem x A' := by
  intro x
  have agree (hx : M.mem x tests) :
      (M.mem x E ∨ ∃ a B, KPair_d M x a B ∧ Js_local_core_indexed_active_query_d rows stage index a B) ↔
      (M.mem x F ∨ ∃ a B, KPair_d M x a B ∧ Js_local_core_indexed_active_query_d rows' stage' index a B) := by
    have xP := testsInside x hx
    apply or_congr (passive x xP)
    apply exists_congr
    intro a
    apply exists_congr
    intro B
    apply and_congr_right
    intro code
    obtain ⟨aP, BP⟩ := code.mem_l M transitiveP xP
    exact active a B (fixed a aP) (fixed B BP)
  exact (leftRead x).trans ((and_congr_right agree).trans (rightRead x).symm)

/-- The separate stage graphs supply their own Jensen successor equations.
The predecessor carriers lie inside the carrier used by bounded induction. -/
structure Js_local_core_parallel_jensen_rows_d
    (carrier length left right A A' : M.Domain) : Prop where
  step : ∀ {i a b}, M.mem i length → Rd_entry_d i a left → Rd_entry_d i b right →
    (∀ j, ¬ M.mem j i) ∧ a = b ∨
    (∃ j c d, M.SuccessorOf i j ∧ Rd_entry_d j c left ∧ Rd_entry_d j d right ∧
      M.MemberSubset c carrier ∧ M.MemberSubset d carrier ∧
      Ja_step_d A c a ∧ Ja_step_d A' d b) ∨
    (M.IsLimitOrdinal i ∧
      (∀ x, M.mem x a ↔ ∃ j c, M.mem j i ∧ Rd_entry_d j c left ∧ M.mem x c) ∧
      (∀ x, M.mem x b ↔ ∃ j d, M.mem j i ∧ Rd_entry_d j d right ∧ M.mem x d))

include Z in
/-- Run the left Jensen successor on the restriction of its input to `carrier`.
The predicate agreement reinterprets the right successor by Jensen closure
congruence. This yields the stage interface for the existing induction. -/
private theoremₛ js_local_core_parallel_stages_of_jensen_l
    {carrier length left right A A' : M.Domain}
    (rows : Js_local_core_parallel_jensen_rows_d carrier length left right A A')
    (predicateAgreement : ∀ x, M.mem x A ↔ M.mem x A') :
    ∃ choose : M.Domain → M.Domain → Prop,
      Js_local_core_parallel_stages_d carrier length left right choose := by
  let K := ZF.models_kpi_l Z
  let choose (stage x : M.Domain) : Prop :=
    ∃ base next, Ra_cut_d carrier stage base ∧ Ja_step_d A base next ∧ M.mem x next
  have locality {a b : M.Domain}
      (same : ∀ x, M.mem x carrier → (M.mem x a ↔ M.mem x b)) :
      ∀ x, choose a x → choose b x := by
    intro x
    rintro ⟨base, next, cut, step, hx⟩
    have cut' : Ra_cut_d carrier b base := ra_cut_iff_l.mpr fun z =>
      ((ra_cut_iff_l.mp cut) z).trans (and_congr_left fun hz => same z hz)
    exact ⟨base, next, cut', step, hx⟩
  have read {base next : M.Domain} (sub : M.MemberSubset base carrier)
      (step : Ja_step_d A base next) (x : M.Domain) : M.mem x next ↔ choose base x := by
    have cut : Ra_cut_d carrier base base := ra_cut_iff_l.mpr fun z =>
      ⟨fun hz => ⟨hz, sub z hz⟩, And.left⟩
    constructor
    · intro hx
      exact ⟨base, next, cut, step, hx⟩
    · rintro ⟨base', next', cut', step', hx⟩
      have baseEq := ra_cut_unique_l Z.1 cut' cut
      subst base'
      exact ja_step_unique_l K step' step ▸ hx
  refine ⟨choose, ?_⟩
  constructor
  · intro a b same x _
    exact ⟨locality same x, locality (fun z hz => (same z hz).symm) x⟩
  · intro i a b hi ha hb
    rcases rows.step hi ha hb with zero | next | limit
    · exact Or.inl zero
    · obtain_dep ⟨j, c, d, successor, rowC, rowD, subC, subD, stepA, stepB⟩ := next
      have stepB' : Ja_step_d A d b := ja_step_congr_l K stepB fun _ _ z _ =>
        (predicateAgreement z).symm
      exact Or.inr (Or.inl ⟨j, c, d, successor, rowC, rowD,
        fun x _ => read subC stepA x, fun x _ => read subD stepB' x⟩)
    · exact Or.inr (Or.inr limit)

/-- The bounded Jensen stage consumer uses the active query answers and the
round-120 comparison-produced passive agreement on the actual local cuts. -/
theoremₛ js_local_core_inductive_active_cut_from_native_comparison_l
    {n m : Nat} {passive : UnarySchema n} {passive' : UnarySchema m}
    {ρ : Env M n} {σ : Env M m}
    {carrier length left right leftRange rightRange i P Q E F tests A A' : M.Domain}
    {ω c d R S j : M.Domain}
    {c₀ d₀ X R₀ Y S₀ k rows rows' stage stage' index index' : M.Domain}
    (lengthOrdinal : M.IsOrdinal length)
    (leftGraph : Fn0_d length leftRange left)
    (rightGraph : Fn0_d length rightRange right)
    (stages : Js_local_core_parallel_jensen_rows_d carrier length left right A A')
    (hi : M.mem i length) (rowP : Rd_entry_d i P left) (rowQ : Rd_entry_d i Q right)
    (subP : M.MemberSubset P carrier) (subQ : M.MemberSubset Q carrier)
    (predP : Js_local_core_passive_extender_predicate_d passive ρ carrier E)
    (predQ : Js_local_core_passive_extender_predicate_d passive' σ carrier F)
    (comparison : Js_local_core_native_passive_comparison_d
      (n := n) (ω := ω) (c := c) (d := d) (R := R) (S := S) (j := j) Z P Q E F)
    (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X R₀) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ d₀ X Y k) (fixed : ∀ x, M.mem x P → Rd_entry_d x x k)
    (tableImage : Rd_entry_d rows rows' k) (stageImage : Rd_entry_d stage stage' k)
    (indexRetained : index = index' ∨ M.mem index P)
    (leftOperation : Js_local_core_native_indexed_operation_d Z ω rows stage index)
    (rightOperation : Js_local_core_native_indexed_operation_d Z ω rows' stage' index')
    (testsInside : M.MemberSubset tests P)
    (leftRead : Js_local_core_indexed_successor_predicate_d tests E rows stage index A)
    (rightRead : Js_local_core_indexed_successor_predicate_d tests F rows' stage' index' A') :
    ∃ segment E' F', segment = P ∧ segment = Q ∧
      M.TransitiveSet segment ∧ M.MemberSubset segment carrier ∧
      (∀ x, M.mem x E' ↔ M.mem x segment ∧ M.mem x E) ∧
      (∀ x, M.mem x F' ↔ M.mem x segment ∧ M.mem x F) ∧ E' = F' := by
  have indexRead : index = index' ∨ Rd_entry_d index index k :=
    indexRetained.elim Or.inl (fun below => Or.inr (fixed index below))
  obtain ⟨sameIndex, active⟩ := js_local_core_native_same_index_query_agreement_l Z comparison.hω tX tY
    source target map tableImage stageImage indexRead leftOperation rightOperation
  subst index'
  have passiveAgreement := js_local_core_native_passive_agreement_l Z comparison
  have agreement := js_local_core_indexed_successor_predicates_agree_l comparison.sourceTransitive
    testsInside fixed passiveAgreement active leftRead rightRead
  obtain ⟨_, parallel⟩ := js_local_core_parallel_stages_of_jensen_l Z stages agreement
  exact js_local_core_inductive_cut_from_native_comparison_l Z lengthOrdinal leftGraph rightGraph
    parallel hi rowP rowQ subP subQ comparison.sourceTransitive predP predQ comparison

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
