import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.LocalCoreOriginalArchiveAgreement
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.LocalCoreInductiveOriginalStageGraphImage


/-! # Completed indices and their original local comparison sections

The two original tagged prefixes provide a bounded test for an active operation
at a specified completed index. A selected-row tag gives the index. A move
tag at the same stage has a nonempty payload, so the original tree step and
indexed moves recover the full selected application. Elementarity transports
the existence test in both directions at a fixed index.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The original selected row and its activity lie in the given stage initialSegment. -/
def Js_local_core_archive_retained_application_d
    (ω models moves owners rows β stage index row : M.Domain) : Prop :=
  (∃ s, M.mem s β ∧ M.SuccessorOf s stage) ∧ Rd_entry_d stage row rows ∧
    Steel_indexed_application_d ω models moves owners rows stage index

private set_predicate Js_local_core_archive_active_tag_d / js_local_core_archive_active_tag_m
    (tags label stage) in M :=
  ⟪∃ t ∈ tags, ∃ a ∈ t, ∃ p ∈ a, ∃ b ∈ p, ∃ op ∈ b, ∃ x ∈ op,
    kpair0_sat_l(t, p, label) ∧ kpair0_sat_l(p, stage, op)⟫

private theorem js_local_core_archive_active_tag_delta_l {n : Nat} (tags label stage : Term n) :
    (js_local_core_archive_active_tag_m tags label stage).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ ?_))
  refine .existsMem _ (.existsMem _ (.existsMem _ ?_))
  exact .conj (kpair0_delta_l ..) (kpair0_delta_l ..)

private set_predicate Js_local_core_archive_index_tag_d / js_local_core_archive_index_tag_m
    (tags moveLabel rowLabel index) in M :=
  ⟪∃ t ∈ tags, ∃ a ∈ t, ∃ p ∈ a, ∃ b ∈ p, ∃ stage ∈ b, ∃ c ∈ p,
    ∃ row ∈ c, ∃ d ∈ row, ∃ inner ∈ d,
    kpair0_sat_l(t, p, rowLabel) ∧ kpair0_sat_l(p, stage, row) ∧
      kpair0_sat_l(row, index, inner) ∧ Js_local_core_archive_active_tag_d(tags, moveLabel, stage)⟫

private theorem js_local_core_archive_index_tag_delta_l {n : Nat}
    (tags moveLabel rowLabel index : Term n) :
    (js_local_core_archive_index_tag_m tags moveLabel rowLabel index).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ ?_))
  refine .existsMem _ (.existsMem _ (.existsMem _ ?_))
  refine .existsMem _ (.existsMem _ (.existsMem _ ?_))
  exact .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (js_local_core_archive_active_tag_delta_l ..)))

private theorem js_local_core_original_tag_of_pair_member_l
    {moves rows moveLabel rowLabel archive : M.Domain}
    (original : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive) :
    (∀ p t, KPair_d M t p moveLabel → M.mem p moves → M.mem t archive) ∧
    (∀ p t, KPair_d M t p rowLabel → M.mem p rows → M.mem t archive) := by
  obtain_dep ⟨_, _, _, _, moveSingleton, rowSingleton, moveProduct, rowProduct, join⟩ := original
  exact ⟨fun p t pair hp => (join t).mpr (Or.inl ((moveProduct t).mpr
      ⟨p, moveLabel, hp, (moveSingleton moveLabel).mpr (Or.inl rfl), pair⟩)),
    fun p t pair hp => (join t).mpr (Or.inr ((rowProduct t).mpr
      ⟨p, rowLabel, hp, (rowSingleton rowLabel).mpr (Or.inl rfl), pair⟩))⟩

private theorem js_local_core_original_tag_retained_l
    {archive β tags t p label stage value : M.Domain}
    (prefixRead : Js_local_core_archive_prefix_tags_d archive β tags)
    (ht : M.mem t tags) (outer : KPair_d M t p label) (inner : KPair_d M p stage value) :
    ∃ s, M.mem s β ∧ M.SuccessorOf s stage := by
  obtain_dep ⟨_, s, hs, q, key, _, _, code, entry, succ⟩ := (prefixRead t).mp ht
  have same := (kpair_injective_l M code outer).1
  subst q
  exact ⟨s, hs, (kpair_injective_l M entry inner).1 ▸ succ⟩

private theoremₛ js_local_core_original_archive_index_tag_read_l
    {ω root len order models maps moves owners rows moveLabel rowLabel archive β tags index : M.Domain}
    (tree : It_tree_core_d Z ω root len order models maps moves)
    (indexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (original : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (distinct : moveLabel ≠ rowLabel) (prefixRead : Js_local_core_archive_prefix_tags_d archive β tags) :
    Js_local_core_archive_index_tag_d tags moveLabel rowLabel index ↔
      ∃ stage row, Js_local_core_archive_retained_application_d ω models moves owners rows β stage index row := by
  obtain ⟨readMove, readRow⟩ := js_local_core_tagged_archive_read_l original distinct tags
  constructor
  · rintro ⟨tag, ht, _, _, p, _, _, _, stage, _, _, _, row, _, _, _, inner, _, outer, pair, indexCode, active⟩
    obtain_dep ⟨t, ht', _, _, q, _, _, _, op, _, x, hx, moveTag, movePair⟩ := active
    have selected : Rd_entry_d stage row rows :=
      ⟨p, pair, (readRow p tag outer ht).mp ((prefixRead tag).mp ht).1⟩
    have move : Rd_entry_d stage op moves :=
      ⟨q, movePair, (readMove q t moveTag ht').mp ((prefixRead t).mp ht').1⟩
    obtain_dep ⟨next, hNext, succ⟩ := (tree.move_domain stage).mp ⟨op, move⟩
    obtain_dep ⟨_, _, _, _, _, op', _, _, _, _, _, move', step⟩ := tree.steps stage next hNext succ
    have sameOp := tree.move_function.2 stage op' op move' move
    subst op'
    rcases step with ⟨empty, _⟩ | ⟨κ, L, F, _, _, _, _, payload, _⟩
    · exact (empty x hx).elim
    · obtain_dep ⟨nativeIndex, application⟩ := indexed.total stage op κ L F move payload
      have applicationRead := application
      obtain_dep ⟨_, _, nativeRow, _, _, _, _, _, _, _, nativeSelected,
        _, nativeCode, _⟩ := applicationRead
      have sameRow := indexed.row_function.2 stage nativeRow row nativeSelected selected
      subst nativeRow
      obtain_dep ⟨_, _, nativeIndexCode⟩ := nativeCode
      have sameIndex := (kpair_injective_l M nativeIndexCode indexCode).1
      subst nativeIndex
      exact ⟨stage, row, js_local_core_original_tag_retained_l prefixRead ht outer pair, selected, application⟩
  · rintro ⟨stage, row, ⟨s, hs, succ⟩, selected, application⟩
    obtain_dep ⟨_, _, nativeRow, op, κ, _, _, _, _, _, nativeSelected,
      _, nativeCode, move, payload, _, _⟩ := application
    have sameRow := indexed.row_function.2 stage nativeRow row nativeSelected selected
    subst nativeRow
    obtain_dep ⟨p, pair, hp⟩ := selected
    obtain_dep ⟨q, movePair, hq⟩ := move
    obtain_dep ⟨inner, _, indexCode⟩ := nativeCode
    obtain_dep ⟨_, payloadOuter, _⟩ := payload
    obtain_dep ⟨tag, outer⟩ := (kp_pair_l (ZF.modelsKP Z)).total p rowLabel
    obtain_dep ⟨t, moveTag⟩ := (kp_pair_l (ZF.modelsKP Z)).total q moveLabel
    obtain ⟨tagMove, tagRow⟩ := js_local_core_original_tag_of_pair_member_l original
    have ht := (prefixRead tag).mpr
      ⟨tagRow p tag outer hp, s, hs, p, stage, row, rowLabel, outer, pair, succ⟩
    have ht' := (prefixRead t).mpr
      ⟨tagMove q t moveTag hq, s, hs, q, stage, op, moveLabel, moveTag, movePair, succ⟩
    obtain_dep ⟨a, ha, pa⟩ := (kpair_union_l M outer p).mpr (Or.inl rfl)
    obtain_dep ⟨b, hb, stageB⟩ := (kpair_union_l M pair stage).mpr (Or.inl rfl)
    obtain_dep ⟨c, hc, rowC⟩ := (kpair_union_l M pair row).mpr (Or.inr rfl)
    obtain_dep ⟨d, hd, innerD⟩ := (kpair_union_l M indexCode inner).mpr (Or.inr rfl)
    obtain_dep ⟨e, he, qe⟩ := (kpair_union_l M moveTag q).mpr (Or.inl rfl)
    obtain_dep ⟨f, hf, opF⟩ := (kpair_union_l M movePair op).mpr (Or.inr rfl)
    obtain_dep ⟨x, hx, _⟩ := (kpair_union_l M payloadOuter κ).mpr (Or.inl rfl)
    exact ⟨tag, ht, a, ha, p, pa, b, hb, stage, stageB, c, hc,
      row, rowC, d, hd, inner, innerD, outer, pair, indexCode,
      t, ht', e, he, q, qe, f, hf, op, opF, x, hx, moveTag, movePair⟩

/-- At the same fixed completed index, the original retained prefixes have
actual applications on both sides or on neither side. The bounded test does
not require a preimage for each target stage key. -/
theoremₛ js_local_core_original_retained_indexed_application_from_prefix_image_l
    {ω c d X R Y S k moveLabel rowLabel index archive archive' β β' tags tags'
      root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (tagsEdge : Rd_entry_d tags tags' k)
    (moveLabelEdge : Rd_entry_d moveLabel moveLabel k) (rowLabelEdge : Rd_entry_d rowLabel rowLabel k)
    (indexEdge : Rd_entry_d index index k)
    (leftPrefix : Js_local_core_archive_prefix_tags_d archive β tags)
    (rightPrefix : Js_local_core_archive_prefix_tags_d archive' β' tags')
    (leftArchive : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (rightArchive : Js_local_core_tagged_archive_d moves' rows' moveLabel rowLabel archive')
    (distinct : moveLabel ≠ rowLabel)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows') :
    (∃ stage row, Js_local_core_archive_retained_application_d ω models moves owners rows β stage index row) ↔
      ∃ stage row, Js_local_core_archive_retained_application_d ω models' moves' owners' rows' β' stage index row := by
  let ρ (T : M.Domain) : Env M 4 :=
    ⟨Fin.cases index (Fin.cases rowLabel (Fin.cases moveLabel (fun _ => T))), fun _ => T⟩
  let φ : Formula 1 4 := js_local_core_archive_index_tag_m (.bound 3) (.bound 2) (.bound 1) .newest
  have read (T : M.Domain) : Formula.satisfies (ρ T) φ ↔
      Js_local_core_archive_index_tag_d T moveLabel rowLabel index :=
    js_local_core_archive_index_tag_sat_l Z.1 (ρ T) (.bound 3) (.bound 2) (.bound 1) .newest
  have image := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tX tY source target map φ
    (js_local_core_archive_index_tag_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (js_local_core_archive_index_tag_delta_l ..) (ρ tags) (ρ tags')
    (Fin.cases indexEdge (Fin.cases rowLabelEdge (Fin.cases moveLabelEdge (fun _ => tagsEdge))))
  exact (js_local_core_original_archive_index_tag_read_l Z leftTree leftIndexed leftArchive distinct leftPrefix).symm.trans
    ((read tags).symm.trans (image.trans ((read tags').trans
      (js_local_core_original_archive_index_tag_read_l Z rightTree rightIndexed rightArchive distinct rightPrefix))))

/-- Read the target initialSegment from the image of the original stage graph. The
source stage row, the fixed labels and the fixed index all use the same map. -/
theoremₛ js_local_core_original_retained_indexed_application_from_stage_graph_l
    {ω c d X R Y S k moveLabel rowLabel index archive archive' limit limit' graph graph' β β' tags
      root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (leftStages : Js_local_core_original_archive_stages_d Z limit archive graph)
    (rightStages : Js_local_core_original_archive_stages_d Z limit' archive' graph')
    (graphEdge : Rd_entry_d graph graph' k) (stageEdge : Rd_entry_d β β' k)
    (stageRow : Rd_entry_d β tags graph)
    (moveLabelEdge : Rd_entry_d moveLabel moveLabel k) (rowLabelEdge : Rd_entry_d rowLabel rowLabel k)
    (indexEdge : Rd_entry_d index index k)
    (leftArchive : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (rightArchive : Js_local_core_tagged_archive_d moves' rows' moveLabel rowLabel archive')
    (distinct : moveLabel ≠ rowLabel)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows') :
    (∃ stage row, Js_local_core_archive_retained_application_d ω models moves owners rows β stage index row) ↔
      ∃ stage row, Js_local_core_archive_retained_application_d ω models' moves' owners' rows' β' stage index row := by
  have graphX := map.1.1.input_mem_of_pairMember graphEdge
  have tagsX := (rd_entry_transitive_l tX graphX stageRow).2
  obtain_dep ⟨tags', _, tagsEdge⟩ := map.1.1.2.2 tags tagsX
  have stageRow' := (map.entry_l Z hω tX tY source target stageEdge tagsEdge graphEdge).mp stageRow
  exact js_local_core_original_retained_indexed_application_from_prefix_image_l Z hω tX tY source target map
    tagsEdge moveLabelEdge rowLabelEdge indexEdge ((leftStages.entry β tags).mp stageRow).2
    ((rightStages.entry β' tags').mp stageRow').2 leftArchive rightArchive distinct leftTree rightTree
    leftIndexed rightIndexed

/-- An occupied row has its original selected entry and payload in the
registered initialSegment. For a retained application, the actual owner and the
local sequence read passive sections of the same predicate through `index`. -/
structure Js_local_core_archive_index_section_d
    (ω models moves owners rows A β index : M.Domain) : Prop where
  origin : ∀ r κ H, M.mem r A → Rd_triple_d r index κ H →
    ∃ stage p ν L F, (∃ s, M.mem s β ∧ M.SuccessorOf s stage) ∧
      Rd_entry_d stage r rows ∧ Rd_entry_d stage p moves ∧ It_payload_d p ν L F
  owner_cut : ∀ stage r O,
    Js_local_core_archive_retained_application_d ω models moves owners rows β stage index r →
    Rd_entry_d stage O owners →
    ∃ E height ownerHeight, M.mem index height ∧ Je_seq_passive_cut_d E height A ∧
      Je_seq_passive_cut_d E ownerHeight O

/-- Read occupancy of the fixed original sequence from its native indexed
applications, using the full row in the owner even for a proper restriction
of the applied payload. -/
theoremₛ js_local_core_archive_index_section_iff_l
    {ω models moves owners rows A β index : M.Domain}
    (indexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (sectionRead : Js_local_core_archive_index_section_d ω models moves owners rows A β index) :
    Js_local_core_archive_index_occupied_d A index ↔
      ∃ stage row, Js_local_core_archive_retained_application_d ω models moves owners rows β stage index row := by
  constructor
  · rintro ⟨r, κ, H, hr, tag⟩
    obtain_dep ⟨stage, p, ν, L, F, keep, chosen, move, payload⟩ := sectionRead.origin r κ H hr tag
    obtain_dep ⟨j, application⟩ := indexed.total stage p ν L F move payload
    have applicationRead := application
    obtain_dep ⟨_, _, nativeRow, _, _, _, _, _, _, _, nativeEntry, _, nativeTag, _⟩ := applicationRead
    have sameRow := indexed.row_function.2 stage nativeRow r nativeEntry chosen
    subst nativeRow
    have sameIndex := (nativeTag.unique_l tag).1
    exact ⟨stage, r, keep, chosen, sameIndex ▸ application⟩
  · rintro ⟨stage, r, keep, chosen, application⟩
    have applicationRead := application
    obtain_dep ⟨_, O, nativeRow, _, κ, _, _, H, _, owner, nativeEntry, inOwner, tag, _⟩ := applicationRead
    have sameRow := indexed.row_function.2 stage nativeRow r nativeEntry chosen
    subst nativeRow
    obtain_dep ⟨E, height, _, low, cut, ownerCut⟩ :=
      sectionRead.owner_cut stage r O ⟨keep, chosen, application⟩ owner
    have inE := ((ownerCut r).mp inOwner).1
    exact ⟨r, κ, H, (cut r).mpr ⟨inE, index, low, κ, H, tag⟩, tag⟩

/-- Match the occupied index of the two existing local sequences using the
actual registered stage sections and their native owner readbacks. -/
theoremₛ js_local_core_original_archive_index_match_l
    {ω c d X R Y S k moveLabel rowLabel index archive archive' limit limit' graph graph' β β' tags
      root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' A B : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (leftStages : Js_local_core_original_archive_stages_d Z limit archive graph)
    (rightStages : Js_local_core_original_archive_stages_d Z limit' archive' graph')
    (graphEdge : Rd_entry_d graph graph' k) (stageEdge : Rd_entry_d β β' k)
    (stageRow : Rd_entry_d β tags graph)
    (moveLabelEdge : Rd_entry_d moveLabel moveLabel k) (rowLabelEdge : Rd_entry_d rowLabel rowLabel k)
    (indexEdge : Rd_entry_d index index k)
    (leftArchive : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (rightArchive : Js_local_core_tagged_archive_d moves' rows' moveLabel rowLabel archive')
    (distinct : moveLabel ≠ rowLabel)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (leftSection : Js_local_core_archive_index_section_d ω models moves owners rows A β index)
    (rightSection : Js_local_core_archive_index_section_d ω models' moves' owners' rows' B β' index) :
    Js_local_core_archive_index_occupied_d A index ↔ Js_local_core_archive_index_occupied_d B index := by
  have applications := js_local_core_original_retained_indexed_application_from_stage_graph_l Z hω tX tY
    source target map leftStages rightStages graphEdge stageEdge stageRow moveLabelEdge rowLabelEdge
    indexEdge leftArchive rightArchive distinct leftTree rightTree leftIndexed rightIndexed
  exact (js_local_core_archive_index_section_iff_l Z leftIndexed leftSection).trans
    (applications.trans (js_local_core_archive_index_section_iff_l Z rightIndexed rightSection).symm)

/-- The section inputs are required only at the first missing index, on top
of the actual common lower passive cut. The original registration graph is
computed from the comparison window. After excluding that index, the
original archive agreement supplies both full passive cuts and identifies
every original Jensen layer through the required bound. -/
theoremₛ js_local_core_original_archive_passive_agreement_of_first_sections_l
    {ω c d X R Y S k base a archive archive' limit limit' window window' graph graph'
      moveLabel rowLabel root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' A B bound : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (step : Ja_step_d archive base X) (ordinal : M.IsOrdinal a) (baseLevel : Ja_value_d archive a base)
    (limitEdge : Rd_entry_d limit limit' k) (windowEdge : Rd_entry_d window window' k)
    (leftWindow : Js_local_core_archive_prefix_tags_d archive limit window)
    (rightWindow : Js_local_core_archive_prefix_tags_d archive' limit' window')
    (leftStages : Js_local_core_original_archive_stages_d Z limit archive graph)
    (rightStages : Js_local_core_original_archive_stages_d Z limit' archive' graph')
    (moveLabelEdge : Rd_entry_d moveLabel moveLabel k) (rowLabelEdge : Rd_entry_d rowLabel rowLabel k)
    (fixedBelow : ∀ i, M.mem i bound → Rd_entry_d i i k)
    (leftArchive : Js_local_core_tagged_archive_d moves rows moveLabel rowLabel archive)
    (rightArchive : Js_local_core_tagged_archive_d moves' rows' moveLabel rowLabel archive')
    (distinct : moveLabel ≠ rowLabel)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (oBound : M.IsOrdinal bound)
    (overlap : Js_local_core_original_archive_overlap_d Z ω rows rows' k A B bound)
    (indexedA : Je_seq_indexed_d A) (indexedB : Je_seq_indexed_d B)
    (sections : ∀ i P, M.mem i bound → Js_cover_first_disagreement_d A B i →
      Je_seq_passive_cut_d A i P → Je_seq_passive_cut_d B i P →
      ∃ β β' tags, Rd_entry_d β β' k ∧ Rd_entry_d β tags graph ∧
        Js_local_core_archive_index_section_d ω models moves owners rows A β i ∧
        Js_local_core_archive_index_section_d ω models' moves' owners' rows' B β' i) :
    ∃ P, Je_seq_passive_cut_d A bound P ∧ Je_seq_passive_cut_d B bound P ∧
      (∀ i, M.mem i bound → (Js_local_core_archive_index_occupied_d A i ↔
        Js_local_core_archive_index_occupied_d B i)) ∧
      ∀ j V η, M.IsOrdinal j → Ja_value_d A j V → Ra_height_d η V → M.MemberSubset η bound →
        ∃ D C, Je_seq_passive_cut_d A η D ∧ Je_seq_passive_cut_d B η D ∧
          Ra_cut_d D V C ∧ Ra_cut_d A V C ∧ Ra_cut_d B V C ∧
          Ja_value_d D j V ∧ Ja_value_d B j V := by
  obtain_dep ⟨η, P, stop, occupied, cutA, cutB, _, layerAgreement⟩ :=
    js_local_core_original_archive_common_passive_cut_l Z oBound overlap indexedA indexedB
  rcases stop with same | ⟨low, first, missing⟩
  · subst η
    exact ⟨P, cutA, cutB, occupied, layerAgreement⟩
  · obtain_dep ⟨β, β', tags, stageEdge, stageRow, sectionA, sectionB⟩ :=
      sections η P low first cutA cutB
    have graphEdge := js_local_core_original_stage_graph_image_of_window_l Z hω tX tY
      source target map step ordinal baseLevel limitEdge windowEdge leftWindow rightWindow leftStages rightStages
    have matchIndex := js_local_core_original_archive_index_match_l Z hω tX tY source target map
      leftStages rightStages graphEdge stageEdge stageRow moveLabelEdge rowLabelEdge (fixedBelow η low)
      leftArchive rightArchive distinct leftTree rightTree leftIndexed rightIndexed sectionA sectionB
    exact (missing matchIndex).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
