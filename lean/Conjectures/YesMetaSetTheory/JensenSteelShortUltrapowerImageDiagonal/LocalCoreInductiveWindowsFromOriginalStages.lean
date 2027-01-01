import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.LocalCoreInductiveActiveRowsFromWindow


/-! # Windows of the original local tree archive

The archive uses two disjoint labels on the original move and selected-row
tables. Its stage graph records the tags retained by each tree initialSegment. Two
rows of this graph supply the comparison bound and its cover. Taking the
label fibers of the covering row gives the window used in the bounded
transport of the original active queries.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The disjoint sum of the original graph codes, using the archive's order
of coordinates `(graph pair, label)`. -/
def Js_local_core_tagged_archive_d
    (moves rows moveLabel rowLabel archive : M.Domain) : Prop :=
  ∃ moveLabels rowLabels moveTags rowTags,
    Rd_fun_d .pair moveLabel moveLabel moveLabel moveLabels ∧
    Rd_fun_d .pair rowLabel rowLabel rowLabel rowLabels ∧
    Rd_fun_d .prod moves moveLabels moves moveTags ∧
    Rd_fun_d .prod rows rowLabels rows rowTags ∧
    M.IsUnionOfTwo archive moveTags rowTags

include Z in
private theoremₛ js_local_core_tagged_archive_exists_l
    (moves rows moveLabel rowLabel : M.Domain) :
    ∃ archive, Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive := by
  obtain_dep ⟨moveLabels, ml⟩ := rd_fun_exists_l (ZF.modelsKP Z) .pair moveLabel moveLabel moveLabel
  obtain_dep ⟨rowLabels, rl⟩ := rd_fun_exists_l (ZF.modelsKP Z) .pair rowLabel rowLabel rowLabel
  obtain_dep ⟨moveTags, mt⟩ := rd_fun_exists_l (ZF.modelsKP Z) .prod moves moveLabels moves
  obtain_dep ⟨rowTags, rt⟩ := rd_fun_exists_l (ZF.modelsKP Z) .prod rows rowLabels rows
  obtainₛ archive, join := ⟪moveTags ∪ rowTags⟫
  exact ⟨archive, moveLabels, rowLabels, moveTags, rowTags, ml, rl, mt, rt, join⟩

private theoremₛ js_local_core_tagged_product_read_l
    {original label labels tags p tag : M.Domain}
    (single : Rd_fun_d .pair label label label labels)
    (product : Rd_fun_d .prod original labels original tags)
    (code : KPair_d M tag p label) : M.mem tag tags ↔ M.mem p original := by
  constructor
  · intro ht
    obtain_dep ⟨a, b, ha, _, pair⟩ := (product tag).mp ht
    exact (kpair_injective_l M pair code).1 ▸ ha
  · intro hp
    exact (product tag).mpr ⟨p, label, hp, (single label).mpr (Or.inl rfl), code⟩

private theoremₛ js_local_core_tagged_product_other_l
    {original label labels tags other p tag : M.Domain}
    (single : Rd_fun_d .pair label label label labels)
    (product : Rd_fun_d .prod original labels original tags)
    (distinct : other ≠ label) (code : KPair_d M tag p other) : ¬ M.mem tag tags := by
  intro ht
  obtain_dep ⟨a, b, _, hb, pair⟩ := (product tag).mp ht
  have h : b = label := ((single b).mp hb).elim id id
  exact distinct ((kpair_injective_l M pair code).2.symm.trans h)

private theoremₛ js_local_core_tagged_archive_members_l
    {moves rows moveLabel rowLabel archive : M.Domain}
    (code : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (distinct : moveLabel ≠ rowLabel) :
    (∀ p t, KPair_d M t p moveLabel → (M.mem t archive ↔ M.mem p moves)) ∧
    (∀ p t, KPair_d M t p rowLabel → (M.mem t archive ↔ M.mem p rows)) := by
  obtain_dep ⟨_, _, _, _, moveSingleton, rowSingleton, moveProduct, rowProduct, join⟩ := code
  constructor
  · intro p tag pair
    refine (join tag).trans ⟨?_, fun h => Or.inl
      ((js_local_core_tagged_product_read_l moveSingleton moveProduct pair).mpr h)⟩
    intro entered
    exact entered.elim (js_local_core_tagged_product_read_l moveSingleton moveProduct pair).mp
      (fun h => (js_local_core_tagged_product_other_l rowSingleton rowProduct distinct pair h).elim)
  · intro p tag pair
    refine (join tag).trans ⟨?_, fun h => Or.inr
      ((js_local_core_tagged_product_read_l rowSingleton rowProduct pair).mpr h)⟩
    intro entered
    exact entered.elim
      (fun h => (js_local_core_tagged_product_other_l moveSingleton moveProduct (Ne.symm distinct) pair h).elim)
      (js_local_core_tagged_product_read_l rowSingleton rowProduct pair).mp

/-- Decode both labels of the original archive on any bound. -/
theorem js_local_core_tagged_archive_read_l
    {moves rows moveLabel rowLabel archive : M.Domain}
    (code : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (distinct : moveLabel ≠ rowLabel) (bound : M.Domain) :
    Js_local_core_archive_column_read_d bound archive moveLabel moves ∧
    Js_local_core_archive_column_read_d bound archive rowLabel rows := by
  obtain ⟨move, row⟩ := js_local_core_tagged_archive_members_l code distinct
  exact ⟨fun p t pair _ => move p t pair, fun p t pair _ => row p t pair⟩

private set_predicate Js_local_core_archive_tag_before_d / js_local_core_archive_tag_before_m
    (β tag) in M :=
  ⟪∃ s ∈ β, ∃ p i x l, kpair0_sat_l(tag, p, l) ∧ kpair0_sat_l(p, i, x) ∧ KP.succ0_sat_l(s, i)⟫

private theorem js_local_core_archive_tag_before_read_l
    {β tag p i x label : M.Domain} (tagCode : KPair_d M tag p label)
    (entryCode : KPair_d M p i x) :
    Js_local_core_archive_tag_before_d β tag ↔ ∃ s, M.mem s β ∧ M.SuccessorOf s i := by
  constructor
  · rintro ⟨s, hs, q, j, v, l, outer, inner, succ⟩
    have qEq := (kpair_injective_l M outer tagCode).1
    subst q
    have jEq := (kpair_injective_l M inner entryCode).1
    exact ⟨s, hs, jEq ▸ succ⟩
  · rintro ⟨s, hs, succ⟩
    exact ⟨s, hs, p, i, x, label, tagCode, entryCode, succ⟩

/-- The original tags retained by a tree initialSegment ending before `β`. -/
set_predicate Js_local_core_archive_prefix_tags_d / js_local_core_archive_prefix_tags_m
    (archive β tags) in M :=
  ⟪∀ t, t ∈ tags ↔ t ∈ archive ∧ Js_local_core_archive_tag_before_d(β, t)⟫

include Z in
private theoremₛ js_local_core_archive_prefix_tags_exists_l (archive β : M.Domain) :
    ∃ tags, Js_local_core_archive_prefix_tags_d archive β tags := by
  obtainₛ tags, read := ⟪t ∈ archive | Js_local_core_archive_tag_before_d(β, t)⟫
  exact ⟨tags, read⟩

private theorem js_local_core_archive_prefix_tags_subset_l
    {archive β tags : M.Domain} (read : Js_local_core_archive_prefix_tags_d archive β tags) :
    M.MemberSubset tags archive :=
  fun t ht => ((read t).mp ht).1

private theorem js_local_core_archive_prefix_tags_mono_l
    {archive β γ small large : M.Domain} (sub : M.MemberSubset β γ)
    (smallRead : Js_local_core_archive_prefix_tags_d archive β small)
    (largeRead : Js_local_core_archive_prefix_tags_d archive γ large) :
    M.MemberSubset small large := by
  intro t ht
  obtain_dep ⟨ha, s, hs, p, i, x, l, outer, inner, succ⟩ := (smallRead t).mp ht
  exact (largeRead t).mpr ⟨ha, s, sub s hs, p, i, x, l, outer, inner, succ⟩

/-- The stage graph registers the original tagged initialSegment at each ordinal
strictly below the registration limit. -/
structure Js_local_core_original_archive_stages_d (limit archive graph : M.Domain) : Prop where
  ordinal : M.IsOrdinal limit
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) graph
  entry : ∀ β tags, Rd_entry_d β tags graph ↔
    M.mem β limit ∧ Js_local_core_archive_prefix_tags_d archive β tags

include Z in
private theoremₛ js_local_core_original_archive_stages_exists_l
    {limit : M.Domain} (archive : M.Domain) (ordinal : M.IsOrdinal limit) :
    ∃ graph, Js_local_core_original_archive_stages_d Z limit archive graph := by
  obtainₛ range, _rangeRead, graph, fn, read :=
    ⟪β ∈ limit ↦ tags | Js_local_core_archive_prefix_tags_d(archive, β, tags)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β _
    exact js_local_core_archive_prefix_tags_exists_l Z archive β
  case unique =>
    intro β _ a b ha hb
    exact Z.1.eq_of_same_members a b (fun t => (ha t).trans (hb t).symm)
  exact ⟨graph, ordinal, fn.1, read⟩

/-- Construct the original archive and its stage graph using precisely the
length and two graph tables of the indexed tree. -/
theoremₛ js_local_core_original_tree_archive_exists_l
    {ω root len order models maps moves rows moveLabel rowLabel limit : M.Domain}
    (tree : It_tree_core_d Z ω root len order models maps moves) (hLimit : M.mem limit len) :
    ∃ archive graph, Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive ∧
      Js_local_core_original_archive_stages_d Z limit archive graph := by
  obtain_dep ⟨archive, code⟩ := js_local_core_tagged_archive_exists_l Z moves rows moveLabel rowLabel
  obtain_dep ⟨graph, stages⟩ := js_local_core_original_archive_stages_exists_l Z archive
    (tree.diagram.order.ordinal.mem hLimit)
  exact ⟨archive, graph, code, stages⟩

private theorem js_local_core_archived_column_of_prefix_l
    {archive β bound original label : M.Domain}
    (read : Js_local_core_archive_column_read_d bound archive label original)
    (allTags : ∀ p t, KPair_d M t p label → M.mem p original → M.mem t archive)
    (prefixRead : Js_local_core_archive_prefix_tags_d archive β bound) :
    Js_local_core_archived_operation_column_d β bound archive label original := by
  refine ⟨read, ?_⟩
  intro i x p t pair code hp
  exact (prefixRead t).trans ((and_iff_right (allTags p t code hp)).trans
    (js_local_core_archive_tag_before_read_l code pair))

private theorem js_local_core_window_of_prefix_fiber_l
    {archive β cover original label window : M.Domain}
    (prefixRead : Js_local_core_archive_prefix_tags_d archive β cover)
    (read : Js_local_core_archive_column_read_d cover archive label original)
    (fiber : Rd_fun_d .fiber cover label cover window) :
    Js_local_core_archive_window_d cover label original window := by
  intro p
  constructor
  · intro hp
    obtain_dep ⟨tag, code, ht⟩ := (fiber p).mp hp
    exact ⟨(read p tag code ht).mp (js_local_core_archive_prefix_tags_subset_l prefixRead tag ht), tag, ht, code⟩
  · rintro ⟨_, tag, ht, code⟩
    exact (fiber p).mpr ⟨tag, code, ht⟩

private theoremₛ js_local_core_original_archive_stage_image_l
    {ω c d X R Y S k archive archive' limit limit' stages stages' β : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (left : Js_local_core_original_archive_stages_d Z limit archive stages)
    (right : Js_local_core_original_archive_stages_d Z limit' archive' stages')
    (stagesEdge : Rd_entry_d stages stages' k) (hβ : M.mem β limit) :
    ∃ β' tags tags', Rd_entry_d β β' k ∧ Rd_entry_d tags tags' k ∧
      Js_local_core_archive_prefix_tags_d archive β tags ∧
      Js_local_core_archive_prefix_tags_d archive' β' tags' := by
  obtain_dep ⟨tags, read⟩ := js_local_core_archive_prefix_tags_exists_l Z archive β
  have row := (left.entry β tags).mpr ⟨hβ, read⟩
  obtain ⟨βX, tagsX⟩ := rd_entry_transitive_l tX
    (map.1.1.input_mem_of_pairMember stagesEdge) row
  obtain_dep ⟨β', _, keyEdge⟩ := map.1.1.2.2 β βX
  obtain_dep ⟨tags', _, tagsEdge⟩ := map.1.1.2.2 tags tagsX
  have row' := (map.entry_l Z hω tX tY source target keyEdge tagsEdge stagesEdge).mp row
  exact ⟨β', tags, tags', keyEdge, tagsEdge, read, ((right.entry β' tags').mp row').2⟩

private theoremₛ js_local_core_original_archive_rud_image_l
    {ω c d X R Y S k a a' b b' e e' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (closed : Rd_closed_d X)
    (op : Rd_sym)
    (ha : Rd_entry_d a a' k) (hb : Rd_entry_d b b' k) (he : Rd_entry_d e e' k) :
    ∃ v v', Rd_entry_d v v' k ∧ Rd_fun_d op a b e v ∧ Rd_fun_d op a' b' e' v' := by
  let input {x y : M.Domain} (edge : Rd_entry_d x y k) : M.mem x X :=
    map.1.1.input_mem_of_pairMember edge
  obtain_dep ⟨v, hX, h⟩ := closed.exists_l (ZF.modelsKP Z) op (input ha) (input hb) (input he)
  obtain_dep ⟨v', _, hv⟩ := map.1.1.2.2 v hX
  let ρ (a b e v : M.Domain) : Env M 4 :=
    ⟨Fin.cases v (Fin.cases e (Fin.cases b (fun _ => a))), fun _ => a⟩
  let φ : Formula 1 4 := rd_graph_m op (.bound 3) (.bound 2) (.bound 1) .newest
  have read (a b e v : M.Domain) :
      Formula.satisfies (ρ a b e v) φ ↔ Rd_fun_d op a b e v :=
    rd_graph_sat_l (ZF.modelsKP Z) (ρ a b e v) op (.bound 3) (.bound 2) (.bound 1) .newest
  have transport := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tX tY source target map φ
    (rd_graph_closed_l op _ _ _ _ rfl rfl rfl rfl) (rd_graph_delta_l ..)
    (ρ a b e v) (ρ a' b' e' v') (Fin.cases hv (Fin.cases he (Fin.cases hb (fun _ => ha))))
  exact ⟨v, v', hv, h, (read a' b' e' v').mp (transport.mp ((read a b e v).mpr h))⟩

private theoremₛ js_local_core_original_archive_pair_image_l
    {ω c d X R Y S k a a' b b' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (closed : Rd_closed_d X)
    (ha : Rd_entry_d a a' k) (hb : Rd_entry_d b b' k) :
    ∃ p p', Rd_entry_d p p' k ∧ KPair_d M p a b ∧ KPair_d M p' a' b' := by
  obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a b
  have aX := map.1.1.input_mem_of_pairMember ha
  have bX := map.1.1.input_mem_of_pairMember hb
  have pX := closed .opair a b a aX bX aX p (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨p', _, hp⟩ := map.1.1.2.2 p pX
  exact ⟨p, p', hp, pair, (map.kpair_l Z hω tX tY source target hp ha hb).mp pair⟩

include Z in
private theorem js_local_core_original_archive_window_unique_l
    {cover moveLabel rowLabel moves rows p q : M.Domain}
    (hp : Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows p)
    (hq : Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows q) : p = q := by
  obtain_dep ⟨A, B, pair, hA, hB⟩ := hp
  obtain_dep ⟨A', B', pair', hA', hB'⟩ := hq
  have sameA := Z.1.eq_of_same_members A A' (fun t => (hA t).trans (hA' t).symm)
  have sameB := Z.1.eq_of_same_members B B' (fun t => (hB t).trans (hB' t).symm)
  subst A'
  subst B'
  exact kpair_unique_l M Z.1 pair pair'

private theorem js_local_core_original_archive_selected_entry_l
    {table row key value i p : M.Domain} (single : Rd_fun_d .pair row row row table)
    (pair : KPair_d M row key value) : Rd_entry_d i p table ↔ i = key ∧ p = value := by
  constructor
  · rintro ⟨q, hq, qt⟩
    have eq : q = row := ((single q).mp qt).elim id id
    subst q
    exact kpair_injective_l M hq pair
  · rintro ⟨rfl, rfl⟩
    exact ⟨row, pair, (single row).mpr (Or.inl rfl)⟩

private theorem js_local_core_original_archive_selected_function_l
    {table row key value : M.Domain} (single : Rd_fun_d .pair row row row table)
    (pair : KPair_d M row key value) : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) table := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have eq : p = row := ((single p).mp hp).elim id id
    exact ⟨key, value, eq.symm ▸ pair⟩
  · intro i p q hp hq
    have first := (js_local_core_original_archive_selected_entry_l single pair).mp hp
    have second := (js_local_core_original_archive_selected_entry_l single pair).mp hq
    exact first.2.trans second.2.symm

/-- Construct the selected window row from the original archive stage value.
Both label fibers and the singleton restriction of the lookup graph are
formed on the source and transported by their bounded definitions. -/
theoremₛ js_local_core_window_lookup_from_original_stage_l
    {ω c d X R Y S k base archive archive' cover cover' key key' moveLabel rowLabel
      moves moves' rows rows' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (step : Ja_step_d archive base X)
    (coverEdge : Rd_entry_d cover cover' k) (keyEdge : Rd_entry_d key key' k)
    (moveEdge : Rd_entry_d moveLabel moveLabel k) (rowEdge : Rd_entry_d rowLabel rowLabel k)
    (leftPrefix : Js_local_core_archive_prefix_tags_d archive key cover)
    (rightPrefix : Js_local_core_archive_prefix_tags_d archive' key' cover')
    (leftArchive : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (rightArchive : Js_local_core_tagged_archive_d moves' rows' moveLabel rowLabel archive')
    (distinct : moveLabel ≠ rowLabel) :
    ∃ table table' parameter', Rd_entry_d table table' k ∧
      (∀ parameter, Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows parameter →
        Rd_entry_d key parameter table) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) table' ∧ Rd_entry_d key' parameter' table' ∧
      Js_local_core_archive_window_pair_d cover' moveLabel rowLabel moves' rows' parameter' := by
  have closed := (ja_step_spec_l (ZF.models_kpi_l Z) step).1.1
  obtain_dep ⟨A, A', aEdge, aFiber, aFiber'⟩ :=
    js_local_core_original_archive_rud_image_l Z hω tX tY source target map closed .fiber
      coverEdge moveEdge coverEdge
  obtain_dep ⟨B, B', bEdge, bFiber, bFiber'⟩ :=
    js_local_core_original_archive_rud_image_l Z hω tX tY source target map closed .fiber
      coverEdge rowEdge coverEdge
  obtain_dep ⟨parameter, parameter', parameterEdge, pair, pair'⟩ :=
    js_local_core_original_archive_pair_image_l Z hω tX tY source target map closed aEdge bEdge
  obtain_dep ⟨row, row', selectedEdge, rowCode, rowCode'⟩ :=
    js_local_core_original_archive_pair_image_l Z hω tX tY source target map closed keyEdge parameterEdge
  obtain_dep ⟨table, table', tableEdge, single, single'⟩ :=
    js_local_core_original_archive_rud_image_l Z hω tX tY source target map closed .pair
      selectedEdge selectedEdge selectedEdge
  obtain ⟨moveRead, rowRead⟩ := js_local_core_tagged_archive_read_l leftArchive distinct cover
  obtain ⟨moveRead', rowRead'⟩ := js_local_core_tagged_archive_read_l rightArchive distinct cover'
  have leftWindow : Js_local_core_archive_window_pair_d cover moveLabel rowLabel moves rows parameter :=
    ⟨A, B, pair, js_local_core_window_of_prefix_fiber_l leftPrefix moveRead aFiber,
      js_local_core_window_of_prefix_fiber_l leftPrefix rowRead bFiber⟩
  have rightWindow : Js_local_core_archive_window_pair_d cover' moveLabel rowLabel moves' rows' parameter' :=
    ⟨A', B', pair', js_local_core_window_of_prefix_fiber_l rightPrefix moveRead' aFiber',
      js_local_core_window_of_prefix_fiber_l rightPrefix rowRead' bFiber'⟩
  refine ⟨table, table', parameter', tableEdge, ?_,
    js_local_core_original_archive_selected_function_l (Z := Z) single' rowCode',
    (js_local_core_original_archive_selected_entry_l single' rowCode').mpr ⟨rfl, rfl⟩, rightWindow⟩
  intro value windows
  have same := js_local_core_original_archive_window_unique_l Z windows leftWindow
  exact (js_local_core_original_archive_selected_entry_l single rowCode).mpr ⟨rfl, same⟩

/-- The original initialSegment archive on the comparison supplies the bound,
coverage, stage keys, labels and window lookup. Apply the bounded query
transport to the two original selected applications. -/
theoremₛ js_local_core_original_active_queries_from_stage_archive_l
    {ω c d X R Y S k cut base archive archive' graph graph' limit limit'
      moveLabel rowLabel root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' β γ stage stage' index : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (sourceStep : Ja_step_d archive base X)
    (oldStages : Js_local_core_original_archive_stages_d Z limit archive graph)
    (newStages : Js_local_core_original_archive_stages_d Z limit' archive' graph')
    (oldArchive : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (newArchive : Js_local_core_tagged_archive_d moves' rows' moveLabel rowLabel archive')
    (graphEdge : Rd_entry_d graph graph' k)
    (coverInStages : M.mem γ limit) (boundInCover : M.mem β γ)
    (fixedBelow : ∀ x, M.mem x cut → Rd_entry_d x x k)
    (indexBelow : M.mem index cut)
    (moveBelow : M.mem moveLabel cut) (rowBelow : M.mem rowLabel cut) (distinct : moveLabel ≠ rowLabel)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (keep : ∃ s, M.mem s β ∧ M.SuccessorOf s stage)
    (rightIncreasing : ∀ i j l l', M.mem i j →
      Steel_indexed_application_d ω models' moves' owners' rows' i l →
      Steel_indexed_application_d ω models' moves' owners' rows' j l' → M.mem l l')
    (leftApplication : Steel_indexed_application_d ω models moves owners rows stage index)
    (rightApplication : Steel_indexed_application_d ω models' moves' owners' rows' stage' index) :
    Rd_entry_d stage stage' k ∧ ∀ a B, Rd_entry_d a a k → Rd_entry_d B B k →
      (Js_local_core_indexed_active_query_d rows stage index a B ↔
        Js_local_core_indexed_active_query_d rows' stage' index a B) := by
  have oLimit := oldStages.ordinal
  have oCover := oLimit.mem coverInStages
  obtain_dep ⟨_, bound, bound', _, boundEdge, boundRead, _⟩ :=
    js_local_core_original_archive_stage_image_l Z hω tX tY source target map oldStages newStages
      graphEdge (oLimit.transitive γ coverInStages β boundInCover)
  obtain_dep ⟨γ', cover, cover', keyEdge, coverEdge, coverRead, coverRead'⟩ :=
    js_local_core_original_archive_stage_image_l Z hω tX tY source target map oldStages newStages
      graphEdge coverInStages
  have covering := js_local_core_archive_prefix_tags_mono_l (oCover.transitive β boundInCover)
    boundRead coverRead
  obtain_dep ⟨table, table', parameter', tableEdge, leftSelection, rightFn, rightSelection, rightWindow⟩ :=
    js_local_core_window_lookup_from_original_stage_l Z hω tX tY source target map sourceStep
      coverEdge keyEdge (fixedBelow moveLabel moveBelow) (fixedBelow rowLabel rowBelow)
      coverRead coverRead' oldArchive newArchive distinct
  obtain ⟨sourceMoves, sourceRows⟩ := js_local_core_tagged_archive_read_l oldArchive distinct bound
  obtain ⟨targetMoves, targetRows⟩ := js_local_core_tagged_archive_read_l newArchive distinct bound'
  obtain ⟨coverMoves, coverRows⟩ := js_local_core_tagged_archive_read_l oldArchive distinct cover
  obtain ⟨moveTags, rowTags⟩ := js_local_core_tagged_archive_members_l oldArchive distinct
  exact js_local_core_original_active_queries_from_window_l Z hω tX tY source target map
    sourceStep boundEdge coverEdge covering fixedBelow indexBelow moveBelow rowBelow coverMoves
    coverRows tableEdge keyEdge leftSelection rightFn rightSelection rightWindow leftTree rightTree
    leftIndexed rightIndexed
    (js_local_core_archived_column_of_prefix_l sourceMoves (fun p t code hp => (moveTags p t code).mpr hp) boundRead)
    targetMoves
    (js_local_core_archived_column_of_prefix_l sourceRows (fun p t code hp => (rowTags p t code).mpr hp) boundRead)
    targetRows keep rightIncreasing leftApplication rightApplication

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
