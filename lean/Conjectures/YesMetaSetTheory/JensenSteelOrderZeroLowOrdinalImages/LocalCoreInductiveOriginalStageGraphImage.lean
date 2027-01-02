import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.LocalCoreInductiveWindowsFromOriginalStages
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers


/-! # The original stage archive on a local comparison

A resident tagged window and its registration limit suffice to form every
registered initialSegment inside the source Jensen layer.  The stage graph has a
bounded description on these two parameters.  Its image under the member
comparison agrees with the target's original stage graph.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_local_core_window_retains_d / js_local_core_window_retains_m (β tag) in M :=
  ⟪∃ s ∈ β, ∃ i ∈ s, ∃ a ∈ tag, ∃ p ∈ a, ∃ l ∈ a, ∃ b ∈ p, ∃ x ∈ b,
    kpair0_sat_l(tag, p, l) ∧ kpair0_sat_l(p, i, x) ∧ KP.succ0_sat_l(s, i)⟫

private theorem js_local_core_window_retains_delta_l {n : Nat} (β tag : Term n) :
    (js_local_core_window_retains_m β tag).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))))
  exact .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (KP.succ0_delta_l ..))

private theorem js_local_core_window_retains_read_l {β tag : M.Domain} :
    Js_local_core_window_retains_d β tag ↔
      ∃ s, M.mem s β ∧ ∃ p i x l, KPair_d M tag p l ∧ KPair_d M p i x ∧ M.SuccessorOf s i := by
  constructor
  · rintro ⟨s, hs, i, _, a, _, p, _, l, _, b, _, x, _, outer, inner, succ⟩
    exact ⟨s, hs, p, i, x, l, outer, inner, succ⟩
  · rintro ⟨s, hs, p, i, x, l, outer, inner, succ⟩
    have shape := outer
    obtain_dep ⟨_, a, _, pair, code⟩ := shape
    obtain_dep ⟨b, bp, xb⟩ := (kpair_union_l M inner x).mpr (Or.inr rfl)
    exact ⟨s, hs, i, succ.predecessor_mem, a, (code a).mpr (Or.inr rfl), p,
      (pair p).mpr (Or.inl rfl), l, (pair l).mpr (Or.inr rfl), b, bp, x, xb, outer, inner, succ⟩

private theorem js_local_core_window_retains_mono_l {β δ tag : M.Domain}
    (below : M.MemberSubset β δ) (retained : Js_local_core_window_retains_d β tag) :
    Js_local_core_window_retains_d δ tag := by
  obtain_dep ⟨s, hs, code⟩ := js_local_core_window_retains_read_l.mp retained
  exact js_local_core_window_retains_read_l.mpr ⟨s, below s hs, code⟩

private theorem js_local_core_window_prefix_members_l {window β tags : M.Domain} :
    Js_local_core_archive_prefix_tags_d window β tags ↔
      ∀ t, M.mem t tags ↔ M.mem t window ∧ Js_local_core_window_retains_d β t :=
  forall_congr' fun _ => iff_congr Iff.rfl
    (and_congr Iff.rfl js_local_core_window_retains_read_l.symm)

private set_predicate Js_local_core_window_prefix_check_d / js_local_core_window_prefix_check_m
    (window β tags) in M :=
  ⟪(∀ t ∈ tags, t ∈ window ∧ Js_local_core_window_retains_d(β, t)) ∧
    (∀ t ∈ window, Js_local_core_window_retains_d(β, t) → t ∈ tags)⟫

private theorem js_local_core_window_prefix_check_delta_l {n : Nat} (window β tags : Term n) :
    (js_local_core_window_prefix_check_m window β tags).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (js_local_core_window_retains_delta_l ..)))
    (.forallMem _ (.imp (js_local_core_window_retains_delta_l ..) (.mem ..)))

private theorem js_local_core_window_prefix_check_read_l {window β tags : M.Domain} :
    Js_local_core_window_prefix_check_d window β tags ↔
      ∀ t, M.mem t tags ↔ M.mem t window ∧ Js_local_core_window_retains_d β t :=
  ⟨fun read t => ⟨read.1 t, fun h => read.2 t h.1 h.2⟩,
    fun read => ⟨fun t => (read t).mp, fun t ht keep => (read t).mpr ⟨ht, keep⟩⟩⟩

private theorem js_local_core_window_prefix_original_l {archive limit window β tags : M.Domain}
    (ordinal : M.IsOrdinal limit) (below : M.mem β limit)
    (windowRead : Js_local_core_archive_prefix_tags_d archive limit window) :
    Js_local_core_window_prefix_check_d window β tags ↔
      Js_local_core_archive_prefix_tags_d archive β tags := by
  have read := js_local_core_window_prefix_members_l.mp windowRead
  have same t (retained : Js_local_core_window_retains_d β t) : M.mem t window ↔ M.mem t archive :=
    (read t).trans (and_iff_left (js_local_core_window_retains_mono_l (ordinal.transitive β below) retained))
  refine js_local_core_window_prefix_check_read_l.trans (Iff.trans ?_ js_local_core_window_prefix_members_l.symm)
  exact forall_congr' fun t => iff_congr Iff.rfl (and_congr_left (same t))

private set_predicate Js_local_core_window_incidence_pair_d / js_local_core_window_incidence_pair_m
    (window limit p) in M :=
  ⟪∃ t ∈ window, ∃ β ∈ limit, kpair0_sat_l(p, t, β) ∧ Js_local_core_window_retains_d(β, t)⟫

private theorem js_local_core_window_incidence_pair_delta_l {n : Nat} (window limit p : Term n) :
    (js_local_core_window_incidence_pair_m window limit p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (js_local_core_window_retains_delta_l ..)))

include Z in
private theoremₛ js_local_core_window_incidence_l
    {A a X window limit : M.Domain} (ordinal : M.IsOrdinal a) (level : Ja_value_d A a X)
    (windowX : M.mem window X) (limitX : M.mem limit X) :
    ∃ incidence, M.mem incidence X ∧ ∀ t β, M.mem β limit →
      (Rd_entry_d t β incidence ↔ M.mem t window ∧ Js_local_core_window_retains_d β t) := by
  have closed := (ja_value_closed_l (ZF.models_kpi_l Z) ordinal level).1
  obtain_dep ⟨P, pX, product⟩ := closed.exists_l (ZF.modelsKP Z) .prod windowX limitX windowX
  let ρ : Env M 2 := ⟨Fin.cases limit (fun _ => window), fun _ => window⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ js_local_core_window_incidence_pair_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ js_local_core_window_incidence_pair_delta_l .. }
  have sat p : φ.toUnarySchema.denote ρ p ↔ Js_local_core_window_incidence_pair_d window limit p := by
    simp only [φ, schema_read, js_local_core_window_incidence_pair_sat_l Z.1] <;> rfl
  obtain_dep ⟨F, fX, read⟩ := ja_separation_l Z ordinal level pX φ ρ (Fin.cases limitX (fun _ => windowX))
  refine ⟨F, fX, fun t β hβ => ⟨?_, ?_⟩⟩
  · rintro ⟨p, pair, hp⟩
    obtain_dep ⟨s, hs, γ, _, code, retain⟩ := (sat p).mp ((read p).mp hp).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M code pair
    exact ⟨hs, retain⟩
  · rintro ⟨ht, retain⟩
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total t β
    exact ⟨p, pair, (read p).mpr ⟨(product p).mpr ⟨t, β, ht, hβ, pair⟩,
      (sat p).mpr ⟨t, ht, β, hβ, pair, retain⟩⟩⟩

private set_predicate Js_local_core_window_stage_row_d / js_local_core_window_stage_row_m
    (window β p) in M :=
  ⟪∃ s ∈ p, ∃ tags ∈ s, kpair0_sat_l(p, β, tags) ∧ Js_local_core_window_prefix_check_d(window, β, tags)⟫

private theorem js_local_core_window_stage_row_delta_l {n : Nat} (window β p : Term n) :
    (js_local_core_window_stage_row_m window β p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (js_local_core_window_prefix_check_delta_l ..)))

private theorem js_local_core_window_stage_row_of_pair_l {window β tags p : M.Domain}
    (pair : KPair_d M p β tags) (read : Js_local_core_window_prefix_check_d window β tags) :
    Js_local_core_window_stage_row_d window β p := by
  obtain_dep ⟨s, hs, ht⟩ := (kpair_union_l M pair tags).mpr (Or.inr rfl)
  exact ⟨s, hs, tags, ht, pair, read⟩

private set_predicate Js_local_core_window_stage_graph_d / js_local_core_window_stage_graph_m
    (window limit graph) in M :=
  ⟪(∀ p ∈ graph, ∃ β ∈ limit, Js_local_core_window_stage_row_d(window, β, p)) ∧
    (∀ β ∈ limit, ∃ p ∈ graph, Js_local_core_window_stage_row_d(window, β, p))⟫

private theorem js_local_core_window_stage_graph_delta_l {n : Nat} (window limit graph : Term n) :
    (js_local_core_window_stage_graph_m window limit graph).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (js_local_core_window_stage_row_delta_l ..)))
    (.forallMem _ (.existsMem _ (js_local_core_window_stage_row_delta_l ..)))

include Z in
private theoremₛ js_local_core_window_stage_graph_at_level_l
    {A a X window limit : M.Domain} (ordinal : M.IsOrdinal a) (level : Ja_value_d A a X)
    (windowX : M.mem window X) (limitX : M.mem limit X) :
    ∃ graph, M.mem graph X ∧ Js_local_core_window_stage_graph_d window limit graph := by
  obtain_dep ⟨incidence, incidenceX, entry⟩ :=
    js_local_core_window_incidence_l Z ordinal level windowX limitX
  obtain_dep ⟨graph, graphX, fn, reg⟩ := ja_fiber_graph_l Z ordinal level limitX incidenceX
  have read {β tags : M.Domain} (hβ : M.mem β limit) (fiber : Rd_fiber_d incidence β tags) :
      Js_local_core_window_prefix_check_d window β tags :=
    js_local_core_window_prefix_check_read_l.mpr (fun t => (fiber t).trans (entry t β hβ))
  refine ⟨graph, graphX, ?_, ?_⟩
  · intro p hp
    obtain_dep ⟨β, tags, pair⟩ := (fn0_function_l (ZF.modelsKP Z) fn).1.1 p hp
    obtain ⟨hβ, fiber⟩ := (reg β tags).mp ⟨p, pair, hp⟩
    exact ⟨β, hβ, js_local_core_window_stage_row_of_pair_l pair (read hβ fiber)⟩
  · intro β hβ
    obtain_dep ⟨tags, fiber⟩ := rd_fiber_exists_l (ZF.modelsKP Z) incidence β
    obtain_dep ⟨p, pair, hp⟩ := (reg β tags).mpr ⟨hβ, fiber⟩
    exact ⟨p, hp, js_local_core_window_stage_row_of_pair_l pair (read hβ fiber)⟩

include Z in
private theorem js_local_core_window_stage_graph_original_l
    {archive limit window f graph : M.Domain}
    (windowRead : Js_local_core_archive_prefix_tags_d archive limit window)
    (check : Js_local_core_window_stage_graph_d window limit f)
    (stages : Js_local_core_original_archive_stages_d Z limit archive graph) : f = graph := by
  have relation : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) f := by
    intro p hp
    obtain_dep ⟨β, _, _, _, tags, _, pair, _⟩ := check.1 p hp
    exact ⟨β, tags, pair⟩
  refine relation.eq_of_pairMember_iff Z.1 stages.function.1 (fun β tags => ?_)
  refine Iff.trans ?_ (stages.entry β tags).symm
  constructor
  · rintro ⟨p, pair, hp⟩
    obtain_dep ⟨γ, hγ, _, _, value, _, code, read⟩ := check.1 p hp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M code pair
    exact ⟨hγ, (js_local_core_window_prefix_original_l stages.ordinal hγ windowRead).mp read⟩
  · rintro ⟨hβ, spec⟩
    obtain_dep ⟨p, hp, _, _, value, _, code, read⟩ := check.2 β hβ
    have actual := (js_local_core_window_prefix_original_l stages.ordinal hβ windowRead).mp read
    have same := Z.1.eq_of_same_members value tags (fun t => (actual t).trans (spec t).symm)
    exact ⟨p, same ▸ code, hp⟩

/-- The bounded table of original tagged prefixes is carried by the same
comparison that carries its registration limit and the tagged window at
that limit. The full move and selected-row tables can remain external to
the compared carriers. -/
theoremₛ js_local_core_original_stage_graph_image_of_window_l
    {ω c d X R Y S k base a archive archive' limit limit' window window' graph graph' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (step : Ja_step_d archive base X)
    (ordinal : M.IsOrdinal a) (baseLevel : Ja_value_d archive a base)
    (limitEdge : Rd_entry_d limit limit' k) (windowEdge : Rd_entry_d window window' k)
    (leftWindow : Js_local_core_archive_prefix_tags_d archive limit window)
    (rightWindow : Js_local_core_archive_prefix_tags_d archive' limit' window')
    (leftStages : Js_local_core_original_archive_stages_d Z limit archive graph)
    (rightStages : Js_local_core_original_archive_stages_d Z limit' archive' graph') :
    Rd_entry_d graph graph' k := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨b, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ordinal
  obtain_dep ⟨X₀, level₀⟩ := ja_value_exists_l K archive b
  have same := ja_step_unique_l K (ja_successor_l K ordinal succ baseLevel level₀) step
  have level : Ja_value_d archive b X := same ▸ level₀
  have limitX := map.1.1.input_mem_of_pairMember limitEdge
  have windowX := map.1.1.input_mem_of_pairMember windowEdge
  obtain_dep ⟨f, fX, read⟩ := js_local_core_window_stage_graph_at_level_l Z ob level windowX limitX
  obtain_dep ⟨f', _, edge⟩ := map.1.1.2.2 f fX
  let ρ (W D F : M.Domain) : Env M 3 := ⟨Fin.cases F (Fin.cases D (fun _ => W)), fun _ => W⟩
  let φ : Formula 1 3 := js_local_core_window_stage_graph_m (.bound 2) (.bound 1) .newest
  have decode (W D F : M.Domain) : Formula.satisfies (ρ W D F) φ ↔
      Js_local_core_window_stage_graph_d W D F :=
    js_local_core_window_stage_graph_sat_l Z.1 (ρ W D F) (.bound 2) (.bound 1) .newest
  have transport := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tX tY source target map φ
    (js_local_core_window_stage_graph_m_freeClosed _ _ _ rfl rfl rfl)
    (js_local_core_window_stage_graph_delta_l ..) (ρ window limit f) (ρ window' limit' f')
    (Fin.cases edge (Fin.cases limitEdge (fun _ => windowEdge)))
  have read' := (decode window' limit' f').mp (transport.mp ((decode window limit f).mpr read))
  have left := js_local_core_window_stage_graph_original_l Z leftWindow read leftStages
  have right := js_local_core_window_stage_graph_original_l Z rightWindow read' rightStages
  have entry : Rd_entry_d f f' k := by
    obtain ⟨p, pair, hp⟩ := edge
    exact ⟨p, pair, hp⟩
  simpa only [left, right] using entry

/-- Use the stage graph constructed from the original tagged comparison
window in the original indexed active-query consumer. -/
theoremₛ js_local_core_original_active_queries_from_comparison_window_l
    {ω c d X R Y S k cut base a archive archive' graph graph' limit limit' window window'
      moveLabel rowLabel root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' β γ stage stage' index : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (sourceStep : Ja_step_d archive base X)
    (ordinal : M.IsOrdinal a) (baseLevel : Ja_value_d archive a base)
    (oldStages : Js_local_core_original_archive_stages_d Z limit archive graph)
    (newStages : Js_local_core_original_archive_stages_d Z limit' archive' graph')
    (oldArchive : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (newArchive : Js_local_core_tagged_archive_d moves' rows' moveLabel rowLabel archive')
    (limitEdge : Rd_entry_d limit limit' k) (windowEdge : Rd_entry_d window window' k)
    (leftWindow : Js_local_core_archive_prefix_tags_d archive limit window)
    (rightWindow : Js_local_core_archive_prefix_tags_d archive' limit' window')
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
    Rd_entry_d stage stage' k ∧ ∀ b B, Rd_entry_d b b k → Rd_entry_d B B k →
      (Js_local_core_indexed_active_query_d rows stage index b B ↔
        Js_local_core_indexed_active_query_d rows' stage' index b B) := by
  have edge := js_local_core_original_stage_graph_image_of_window_l Z hω tX tY source target map
    sourceStep ordinal baseLevel limitEdge windowEdge leftWindow rightWindow oldStages newStages
  exact js_local_core_original_active_queries_from_stage_archive_l Z hω tX tY source target map
    sourceStep oldStages newStages oldArchive newArchive edge coverInStages boundInCover fixedBelow
    indexBelow moveBelow rowBelow distinct leftTree rightTree leftIndexed rightIndexed keep rightIncreasing
    leftApplication rightApplication

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
