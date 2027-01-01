import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoverCriticalDownstairsOriginalCopiedGraph
import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosure

/-! # MSS 3.16 的早根活动选行登记

两侧从各自原操作阶段读取完成行。原拥有者腿搬运序列截段，截段的末
Jensen 索引随同一条腿搬运。实际短支撑仍从两侧原活动步骤的档案读取。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在有界载体中截取原序列至指定的 Jensen 索引，含该索引处的完成行。 -/
def Js_cover_mss_index_cut_d (A D l : M.Domain) : Prop :=
  ∀ r k κ H, M.mem r A → Rd_triple_d r k κ H →
    (M.mem r D ↔ k = l ∨ M.mem k l)

private set_predicate Js_mss_row_index_d / js_mss_row_index_m (r k) in M :=
  ⟪∃ t ∈ r, ∃ q ∈ t, kpair0_sat_l(r, k, q) ∧
    ∃ s ∈ q, ∃ κ ∈ s, ∃ u ∈ q, ∃ H ∈ u, kpair0_sat_l(q, κ, H)⟫

private theorem js_mss_row_index_delta_l {n : Nat} (r k : Term n) :
    (js_mss_row_index_m r k).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))))

private theoremₛ js_mss_row_index_iff_l {r k : M.Domain} :
    Js_mss_row_index_d r k ↔ ∃ κ H, Rd_triple_d r k κ H := by
  constructor
  · rintro ⟨_, _, q, _, outer, _, _, κ, _, _, _, H, _, inner⟩
    exact ⟨κ, H, q, inner, outer⟩
  · rintro ⟨κ, H, q, inner, outer⟩
    obtain_dep ⟨t, tr, qt⟩ := (kpair_union_l M outer q).mpr (Or.inr rfl)
    obtain_dep ⟨s, sq, κs⟩ := (kpair_union_l M inner κ).mpr (Or.inl rfl)
    obtain_dep ⟨u, uq, Hu⟩ := (kpair_union_l M inner H).mpr (Or.inr rfl)
    exact ⟨t, tr, q, qt, outer, s, sq, κ, κs, u, uq, H, Hu, inner⟩

private set_predicate Js_mss_cut_top_d / js_mss_cut_top_m (View l) in M using Z.1 :=
  ⟪(∃ r ∈ View, Js_mss_row_index_d(r, l)) ∧
    (∀ r ∈ View, ∀ s ∈ r, ∀ k ∈ s, Js_mss_row_index_d(r, k) →
      Formula.satisfies_extensionalEq_iff_eq(k, l) ∨ k ∈ l)⟫

private theorem js_mss_cut_top_delta_l {n : Nat} (View l : Term n) :
    (js_mss_cut_top_m View l).IsDelta0 :=
  .conj (.existsMem _ (js_mss_row_index_delta_l ..))
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (js_mss_row_index_delta_l ..)
      (.disj (.atom ..) (.mem ..))))))

private theoremₛ js_mss_cut_top_of_index_cut_l {A D View l r κ H : M.Domain}
    (window : Js_cover_mss_index_cut_d A D l) (cut : Ra_cut_d A D View)
    (owned : M.mem r A) (tag : Rd_triple_d r l κ H) :
    M.mem r View ∧ Js_mss_cut_top_d View l := by
  have rView := cut.2 r ((window r l κ H owned tag).mpr (Or.inl rfl)) owned
  refine ⟨rView, ⟨r, rView, js_mss_row_index_iff_l.mpr ⟨κ, H, tag⟩⟩, ?_⟩
  intro q qView s _ k _ row
  obtain_dep ⟨point, G, code⟩ := js_mss_row_index_iff_l.mp row
  have bounded := cut.1 q qView
  exact (window q k point G bounded.2 code).mp bounded.1

include Z in
private theoremₛ js_mss_cut_top_index_eq_l {View l m : M.Domain}
    (ol : M.IsOrdinal l) (left : Js_mss_cut_top_d View l)
    (right : Js_mss_cut_top_d View m) : l = m := by
  have read {k top : M.Domain} (ceiling : Js_mss_cut_top_d View top)
      (present : ∃ r, M.mem r View ∧ Js_mss_row_index_d r k) :
      k = top ∨ M.mem k top := by
    obtain_dep ⟨r, hr, hk⟩ := present
    obtain_dep ⟨_, _, q, inner, outer⟩ := js_mss_row_index_iff_l.mp hk
    obtain_dep ⟨s, sr, ks⟩ := (kpair_union_l M outer k).mpr (Or.inl rfl)
    exact ceiling.2 r hr s sr k ks hk
  rcases read right left.1 with same | less
  · exact same
  · rcases read left right.1 with same | greater
    · exact same.symm
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l (ol.transitive m greater l less)).elim

private theoremₛ js_mss_cut_top_image_l
    {ω b b' N T N' T' σ View View' l l' : M.Domain}
    (hω : M.IsOmega ω) (tr : M.TransitiveSet N) (tr' : M.TransitiveSet N')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (viewImage : Rd_entry_d View View' σ) (indexImage : Rd_entry_d l l' σ)
    (top : Js_mss_cut_top_d View l) : Js_mss_cut_top_d View' l' := by
  let env (V k : M.Domain) : Env M 2 := ⟨Fin.cases k (fun _ => V), fun _ => V⟩
  let φ : Formula 1 2 := js_mss_cut_top_m (.bound 1) .newest
  have read (V k : M.Domain) :
      Formula.satisfies (env V k) φ ↔ Js_mss_cut_top_d V k :=
    js_mss_cut_top_sat_l Z (env V k) (.bound 1) .newest
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tr tr' mn mn' map φ
    (js_mss_cut_top_m_freeClosed _ _ rfl rfl) (js_mss_cut_top_delta_l ..)
    (env View l) (env View' l') (Fin.cases indexImage (fun _ => viewImage))
  exact (read View' l').mp (moved.mp ((read View l).mpr top))

include Z in
private theoremₛ js_mss_first_index_eq_l {A B l m : M.Domain}
    (ol : M.IsOrdinal l) (om : M.IsOrdinal m)
    (left : Js_cover_first_disagreement_d A B l)
    (right : Js_cover_first_disagreement_d A B m) : l = m := by
  have impossible {k j : M.Domain}
      (first : Js_cover_first_disagreement_d A B k)
      (later : Js_cover_first_disagreement_d A B j) (before : M.mem k j) : False := by
    obtain_dep ⟨r, κ, H, code, differs⟩ := first.differs
    have agrees := later.below k r κ H before code
    exact differs.elim (fun h => h.2 (agrees.mp h.1)) (fun h => h.2 (agrees.mpr h.1))
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ol om with same | less | greater
  · exact same
  · exact (impossible left right less).elim
  · exact (impossible right left greater).elim

private theoremₛ js_mss_active_length_in_owner_l
    {ω a height i s b N T KN p κ L F : M.Domain} {v : Fin 11 → M.Domain}
    (tree : Js_cover_tree_row_d Z ω a height v)
    (step : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i s)
    (ownerRow : Rd_entry_d i b (v 2))
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T)
    (move : Rd_entry_d i p (v 4)) (payload : It_payload_d p κ L F) : M.mem L N := by
  obtain_dep ⟨_, b₀, _, _, _, p₀, _, row, _, _, _, moved, kind⟩ := step
  have sameOwner := tree.tree.models.2 i b₀ b row ownerRow
  have sameMove := tree.tree.moves.2 i p₀ p moved move
  subst b₀ p₀
  rcases kind with ⟨empty, _⟩ | active
  · obtain_dep ⟨q, pair, _⟩ := payload
    obtain_dep ⟨t, ht, _⟩ := (kpair_union_l M pair κ).mpr (Or.inl rfl)
    exact (empty t ht).elim
  · have localData := active.local_mem_l Z owner.omega owner.transitive mn payload
    obtain_dep ⟨_, _, hL, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp localData
    exact hL

private theoremₛ js_mss_row_image_l {ω b b' N T N' T' σ r imageRow l l' κ H : M.Domain}
    (hω : M.IsOmega ω) (tr : M.TransitiveSet N) (tr' : M.TransitiveSet N')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (edge : Rd_entry_d r imageRow σ) (index : Rd_entry_d l l' σ)
    (tag : Rd_triple_d r l κ H) :
    ∃ imageCritical imageFull, Rd_triple_d imageRow l' imageCritical imageFull := by
  obtain_dep ⟨q, inner, outer⟩ := tag
  have qN := (outer.mem_l M tr (map.1.1.input_mem_of_pairMember edge)).2
  obtain ⟨pointN, fullN⟩ := inner.mem_l M tr qN
  obtain_dep ⟨q', _, middle⟩ := map.1.1.2.2 q qN
  obtain_dep ⟨κ', _, point⟩ := map.1.1.2.2 κ pointN
  obtain_dep ⟨H', _, graph⟩ := map.1.1.2.2 H fullN
  exact ⟨κ', H', q', (map.kpair_l Z hω tr tr' mn mn' middle point graph).mp inner,
    (map.kpair_l Z hω tr tr' mn mn' edge index middle).mp outer⟩

private theoremₛ js_mss_singleton_length_l {q Cut r L : M.Domain}
    (one : Pair_d M Cut q q) (pair : KPair_d M q r L) :
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Cut ∧ Rd_entry_d r L Cut := by
  have code (x : M.Domain) (hx : M.mem x Cut) : x = q := ((one x).mp hx).elim id id
  refine ⟨⟨?_, ?_⟩, q, pair, (one q).mpr (Or.inl rfl)⟩
  · intro x hx
    exact ⟨r, L, (code x hx).symm ▸ pair⟩
  · intro x y y' xy xy'
    obtain_dep ⟨a, ha, aCut⟩ := xy
    obtain_dep ⟨a', ha', a'Cut⟩ := xy'
    exact (kpair_injective_l M (code a aCut ▸ ha) (code a' a'Cut ▸ ha')).2

private theoremₛ js_mss_length_graphs_l
    {ω b b' N T N' T' KN KN' σ r r' L L' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (row : Rd_entry_d r r' σ) (length : Rd_entry_d L L' σ)
    (hL : M.mem L N) (hL' : M.mem L' N') :
    ∃ Cut Cut', M.mem Cut N ∧ Rd_entry_d Cut Cut' σ ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Cut' ∧
      Rd_entry_d r L Cut ∧ Rd_entry_d r' L' Cut' := by
  have algebra := owner.algebra_l (ZF.modelsKP Z)
  have algebra' := owner'.algebra_l (ZF.modelsKP Z)
  obtain_dep ⟨q, qN, pair⟩ := algebra.kpair_l (map.1.1.input_mem_of_pairMember row) hL
  obtain_dep ⟨q', q'N, pair'⟩ := algebra'.kpair_l (map.1.1.output_mem_of_pairMember row) hL'
  obtain_dep ⟨Cut, cutN, one⟩ := algebra.pair q q qN qN
  obtain_dep ⟨Cut', _, one'⟩ := algebra'.pair q' q' q'N q'N
  obtain_dep ⟨imagePair, _, pairImage⟩ := map.1.1.2.2 q qN
  have code := (map.kpair_l Z owner.omega owner.transitive owner'.transitive mn mn'
    pairImage row length).mp pair
  have pairEdge : Rd_entry_d q q' σ := kpair_unique_l M Z.1 code pair' ▸ pairImage
  obtain_dep ⟨imageCut, _, cutEdge⟩ := map.1.1.2.2 Cut cutN
  let env (a C : M.Domain) : Env M 2 := ⟨Fin.cases C (fun _ => a), fun _ => a⟩
  let φ : Formula 1 2 := rd_graph_m .pair (.bound 1) (.bound 1) (.bound 1) .newest
  have read (a C : M.Domain) : Formula.satisfies (env a C) φ ↔ Pair_d M C a a :=
    pair0_sat_l Z.1 (env a C) .newest (.bound 1) (.bound 1)
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive owner'.transitive mn mn' map φ
    (rd_graph_closed_l .pair _ _ _ _ rfl rfl rfl rfl) (rd_graph_delta_l ..)
    (env q Cut) (env q' imageCut) (Fin.cases cutEdge (fun _ => pairEdge))
  have imageOne := (read q' imageCut).mp (moved.mp ((read q Cut).mpr one))
  have same := Z.1.eq_of_same_members imageCut Cut' (fun x => (imageOne x).trans (one' x).symm)
  obtain ⟨upperFunction, upperRead⟩ := js_mss_singleton_length_l Z one' pair'
  exact ⟨Cut, Cut', cutN, same ▸ cutEdge, upperFunction,
    (js_mss_singleton_length_l Z one pair).2, upperRead⟩

private theoremₛ js_mss_selection_trace_l
    {i E Seq Choice Cut View r p κ L F : M.Domain}
    (choiceFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Choice)
    (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E) (picked : Rd_entry_d i r Choice)
    (moved : Rd_entry_d i p E) (payload : It_payload_d p κ L F)
    (rView : M.mem r View) (length : Rd_entry_d r L Cut) :
    Js_downstairs_indexed_selection_trace_d i E Seq Choice View Cut := by
  constructor
  intro _ r₀ _ p₀ κ₀ L₀ F₀ _ _ selected _ _ move payload₀
  have sameRow := choiceFunction.2 i r₀ r selected picked
  have sameMove := moves.2 i p₀ p move moved
  subst r₀ p₀
  have sameLength := (payload₀.unique_l payload).2.1
  exact ⟨rView, sameLength.symm ▸ length⟩

/-- 从实际拥有者的谓词截取建立两侧登记。各截取的最末索引由各自活动
步指定。最末索引的有界公式通过拥有者腿，给出同一完成索引的对应。
实际短长度通过活动档案读取。 -/
theoremₛ js_cover_downstairs_mss_selection_registration_l
    {ω a a' height height' i s i' s' b b' N T N' T' KN KN' σ ρ
      A A' B Choice Choice' D D' l l' p κ L F p' κ' L' F' : M.Domain}
    {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a height v)
    (upper : Js_cover_tree_row_d Z ω a' height' w)
    (lowerStep : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i s)
    (upperStep : It_step_d Z ω (w 1) (w 2) (w 3) (w 4) i' s')
    (lowerNative : Js_cover_indexed_move_d ω (v 2) (v 4) (v 7) (v 10) Choice i A p κ L l F)
    (upperNative : Js_cover_indexed_move_d ω (w 2) (w 4) (w 7) (w 10) Choice' i' A' p' κ' L' l' F')
    (leftChoices : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Choice) (rightChoices : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Choice')
    (lowerOwner : Rd_entry_d i b (v 2)) (upperOwner : Rd_entry_d i' b' (w 2))
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ) (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N)
    (predicateMap : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A N' A' σ)
    (closed : Ra_closed_d A N) (dN : M.mem D N) (dTail : Rd_entry_d D D' ρ)
    (lengthOnTail : Rd_entry_d L L' ρ)
    (leftCut : Js_cover_mss_index_cut_d A D l) (rightCut : Js_cover_mss_index_cut_d A' D' l')
    (rightSingle : Js_cover_single_index_d A' l')
    (least : Js_cover_first_disagreement_d A B l)
    (ordinalRows : ∀ r k κ H, Rd_triple_d r k κ H →
      (M.mem r A ∨ M.mem r B) → M.IsOrdinal k) :
    ∃ View View' Cut Cut', M.mem View N ∧ M.mem Cut N ∧
      Rd_entry_d View View' ρ ∧ Rd_entry_d Cut Cut' ρ ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Cut' ∧
      Js_downstairs_indexed_selection_trace_d i (v 4) (v 10) Choice View Cut ∧
      Js_downstairs_indexed_selection_trace_d i' (w 4) (w 10) Choice' View' Cut' ∧
      (∀ k k', Js_cover_first_disagreement_d A B k → Rd_entry_d k k' σ →
        Steel_indexed_application_d ω (w 2) (w 4) (w 10) Choice' i' k' ∧
          Js_cover_single_index_d View' k') := by
  have dImage := (restrict.2 D D').mpr ⟨dN, dTail⟩
  obtain_dep ⟨View, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A D
  have viewN := closed.2 D dN View cut
  obtain_dep ⟨View', _, viewImage⟩ := map.1.1.2.2 View viewN
  have cut' : Ra_cut_d A' D' View' := ra_cut_iff_l.mpr
    (spred_trace_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega predicateMap owner'.transitive dImage viewImage (ra_cut_iff_l.mp cut))
  obtain_dep ⟨_, A₀, r, _, point, _, _, H, _, seq, pick, owned, tag, _, _, ol, _⟩ :=
    lowerNative.completed
  obtain_dep ⟨_, A₁, r', _, point', _, _, H', _, seq', pick', owned', tag', _, _, _, _⟩ :=
    upperNative.completed
  have sameA := lower.predicates.2.1.2 i A₀ A seq lowerNative.sequence
  have sameA' := upper.predicates.2.1.2 i' A₁ A' seq' upperNative.sequence
  subst A₀ A₁
  obtain ⟨rView, top⟩ := js_mss_cut_top_of_index_cut_l leftCut cut owned tag
  obtain ⟨rView', top'⟩ := js_mss_cut_top_of_index_cut_l rightCut cut' owned' tag'
  have rN := owner.transitive View viewN r rView
  have lN : M.mem l N := by
    obtain_dep ⟨_, _, pair⟩ := tag
    exact (pair.mem_l M owner.transitive rN).1
  obtain_dep ⟨imageIndex, _, image⟩ := map.1.1.2.2 l lN
  have oImage := map.ordinal_l Z owner.omega owner.transitive owner'.transitive mn mn' image ol
  have topImage := js_mss_cut_top_image_l Z owner.omega owner.transitive owner'.transitive
    mn mn' map viewImage image top
  have indexEq := js_mss_cut_top_index_eq_l Z oImage topImage top'
  have indexImage : Rd_entry_d l l' σ := indexEq ▸ image
  have single : Js_cover_single_index_d View' l' := by
    intro q q' point₀ point₁ G₀ G₁ qView qView' qTag qTag'
    exact rightSingle q q' point₀ point₁ G₀ G₁ (cut'.1 q qView).2 (cut'.1 q' qView').2 qTag qTag'
  obtain_dep ⟨imageRow, _, rowImage⟩ := map.1.1.2.2 r rN
  have imageInView := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega mn mn' rowImage viewImage).mp rView
  obtain_dep ⟨imageCritical, imageFull, imageTag⟩ :=
    js_mss_row_image_l Z owner.omega owner.transitive owner'.transitive mn mn'
      map rowImage indexImage tag
  have rowEq := single imageRow r' imageCritical point' imageFull H' imageInView rView' imageTag tag'
  have rImage : Rd_entry_d r r' σ := rowEq ▸ rowImage
  have hL := js_mss_active_length_in_owner_l Z lower lowerStep lowerOwner owner mn
    lowerNative.operation lowerNative.payload
  have hL' := js_mss_active_length_in_owner_l Z upper upperStep upperOwner owner' mn'
    upperNative.operation upperNative.payload
  have length := (restrict.2 L L').mpr ⟨hL, lengthOnTail⟩
  obtain_dep ⟨Cut, Cut', cutN, cutImage, upperFunction, read, read'⟩ :=
    js_mss_length_graphs_l Z owner owner' mn mn' map rImage length hL hL'
  refine ⟨View, View', Cut, Cut', viewN, cutN, ((restrict.2 View View').mp viewImage).2,
    ((restrict.2 Cut Cut').mp cutImage).2, upperFunction,
    js_mss_selection_trace_l Z (Seq := v 10) leftChoices lower.tree.moves pick lowerNative.operation
      lowerNative.payload rView read,
    js_mss_selection_trace_l Z (Seq := w 10) rightChoices upper.tree.moves pick' upperNative.operation
      upperNative.payload rView' read', ?_⟩
  intro k k' first edge
  have ok : M.IsOrdinal k := by
    obtain_dep ⟨q, point, graph, code, differs⟩ := first.differs
    exact ordinalRows q k point graph code (differs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have same := js_mss_first_index_eq_l Z ok ol first least
  subst k
  have same' := map.1.1.1.2 l k' l' edge indexImage
  subst k'
  exact ⟨upperNative.completed, single⟩

/-- 原尾腿方块给出拥有者限制。由两侧实际活动步和序列截取建立登记，
再把同一所选载荷的测度图送入早根复制。施加腿的代表在原临界点的
有限幂上截取，所用超幂是两边的原超幂。 -/
theoremₛ js_cover_downstairs_mss_native_normal_copy_l
    {ω κ κImage KX KY KN KN' X R Y S N T N' T' c d b b' π σ e e'
      a a' height height' i s i' s' β β' A A' B bound Choice Choice'
      l l' p L F p' upperK L' F' D D'
      C C' U V ρ high high' span Qₗ Gₗ Qᵤ Gᵤ H cutSlot archiveSlot f g : M.Domain}
    {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a height v)
    (upper : Js_cover_tree_row_d Z ω a' height' w)
    (lowerStep : It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i s)
    (upperStep : It_step_d Z ω (w 1) (w 2) (w 3) (w 4) i' s')
    (hs : M.mem s (v 0)) (hs' : M.mem s' (w 0))
    (lowerPred : It_pred_d (v 1) β s) (upperPred : It_pred_d (w 1) β' s')
    (lowerRoot : Rd_entry_d β c (v 2)) (upperRoot : Rd_entry_d β' d (w 2))
    (lowerOwner : Rd_entry_d i b (v 2)) (upperOwner : Rd_entry_d i' b' (w 2))
    (lowerTarget : Rd_entry_d s e (v 2)) (upperTarget : Rd_entry_d s' e' (w 2))
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KX X R) (parent' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κImage)
    (lowerNative : Js_cover_indexed_move_d ω (v 2) (v 4) (v 7) (v 10) Choice i A p κ L l F)
    (upperNative : Js_cover_indexed_move_d ω (w 2) (w 4) (w 7) (w 10) Choice' i' A' p' upperK L' l' F')
    (leftChoices : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Choice) (rightChoices : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Choice')
    (boundOrdinal : M.IsOrdinal bound) (boundedIndex : M.mem l bound)
    (least : Js_cover_first_disagreement_d A B l)
    (ordinalRows : ∀ r k point graph, Rd_triple_d r k point graph →
      (M.mem r A ∨ M.mem r B) → M.IsOrdinal k)
    (copy : Js_cover_copy_rows_d Z ω span Qₗ Gₗ Qᵤ Gᵤ H)
    (cutInSpan : M.mem cutSlot span) (archiveInSpan : M.mem archiveSlot span)
    (ownerCopy : Rd_entry_d cutSlot σ H) (archiveCopy : Rd_entry_d archiveSlot ρ H)
    (leftModelRow : Rd_entry_d cutSlot b Qₗ) (rightModelRow : Rd_entry_d cutSlot b' Qᵤ)
    (leftCut : It_map_d Gₗ cutSlot archiveSlot f)
    (rightCut : It_map_d Gᵤ cutSlot archiveSlot g)
    (upperMaps : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Gᵤ)
    (leftGraph : Fn0_d N U f) (rightGraph : Fn0_d N' V g)
    (leftFixed : ∀ x, M.mem x N → Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x N' → Rd_entry_d x x g)
    (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω C C' U V ρ)
    (archiveCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) U ρ high high') (below : M.mem κ high)
    (predicateMap : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A N' A' σ)
    (closed : Ra_closed_d A N) (dN : M.mem D N) (dTail : Rd_entry_d D D' ρ)
    (lengthOnTail : Rd_entry_d L L' ρ)
    (lowerWindow : Js_cover_mss_index_cut_d A D l) (upperWindow : Js_cover_mss_index_cut_d A' D' l')
    (rightSingle : Js_cover_single_index_d A' l') :
    M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ ρ N ∧
      Rd_entry_d p p' ρ ∧ Rd_entry_d L L' σ ∧ Rd_entry_d F F' σ ∧
      It_payload_d p' κ L' F' ∧
      ∃ j j' h h' H₀ Rel0 H₀' Rel0' k,
        It_map_d (v 3) β s j ∧ It_map_d (w 3) β' s' j' ∧
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) e H₀ Rel0 ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' H₀' Rel0' ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X H₀ j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y H₀' j' ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e e' H₀ H₀' k ∧
        (∀ z z', Rd_entry_d z z' k ↔ M.mem z H₀ ∧
          ∃ support rep, Ep_repr_d h support rep z ∧
            Js_early_root_value_d ω κ L X Y π σ h' support rep z') ∧
        (∀ x x' z z', Rd_entry_d x x' π → Rd_entry_d x z j → Rd_entry_d x' z' j' →
          Rd_entry_d z z' k) ∧ (Wf_rel_d H₀' Rel0' → Wf_rel_d H₀ Rel0) := by
  obtain ⟨map, restrict⟩ := js_cover_downstairs_original_owner_trace_l Z copy
    cutInSpan archiveInSpan ownerCopy archiveCopy leftModelRow rightModelRow mn.1 mn'.1
    leftCut rightCut upperMaps leftGraph rightGraph leftFixed rightFixed tail
  obtain_dep ⟨View, View', Cut, Cut', viewInOwner, cutInOwner, viewOnTail, cutOnTail,
    upperCutFunction, lowerTrace, upperTrace, upperAt⟩ :=
    js_cover_downstairs_mss_selection_registration_l Z lower upper lowerStep upperStep
      lowerNative upperNative leftChoices rightChoices lowerOwner upperOwner owner owner' mn mn'
      map restrict predicateMap closed dN dTail lengthOnTail lowerWindow upperWindow rightSingle
      least ordinalRows
  have copiedGraph := js_cover_downstairs_copied_graph_from_selection_trace_l Z
    (κ := κ) (A := A) (B := B) lower.tree upper.tree lowerStep upperStep lowerOwner upperOwner
    owner owner' mn mn'
    map restrict lower.predicates.2.1 lowerTrace upperTrace viewInOwner cutInOwner viewOnTail cutOnTail
    upperCutFunction upperAt
  have selection : ∀ k, M.mem k bound → Js_cover_first_disagreement_d A B k →
      ∃ q μ J, Js_cover_indexed_move_d ω (v 2) (v 4) (v 7) (v 10) Choice i A q κ μ k J := by
    intro k hk first
    have same := js_mss_first_index_eq_l Z (boundOrdinal.mem boundedIndex) (boundOrdinal.mem hk) least first
    exact ⟨p, L, F, same ▸ lowerNative⟩
  obtain_dep ⟨restricted, _, q, μ, J, q', μ', J', j, j', h, h', H₀, Rel0, H₀', Rel0', k,
      _, lowerMove, upperMove, operationImage, lowerPayload, upperPayload, lengthImage, graphImage,
      lowerMap, upperMap, lowerResult, upperResult, lowerArrow, upperArrow, shift, read, square, wf⟩ :=
    js_cover_downstairs_native_normal_copy_from_extender_row_l Z
      lower.tree upper.tree lowerStep upperStep hs hs' lowerPred upperPred lowerRoot upperRoot
      lowerOwner upperOwner lowerTarget upperTarget parent parent' owner owner' mx my mn mn'
      root critical boundOrdinal ⟨l, boundedIndex, least.differs⟩ selection
      copy cutInSpan archiveInSpan ownerCopy archiveCopy leftModelRow rightModelRow leftCut rightCut
      upperMaps leftGraph rightGraph leftFixed rightFixed tail archiveCritical below copiedGraph
  have lowerOperationEq := lower.tree.moves.2 i q p lowerMove lowerNative.operation
  have upperOperationEq := upper.tree.moves.2 i' q' p' upperMove upperNative.operation
  subst q q'
  obtain ⟨_, lowerLengthEq, lowerGraphEq⟩ := lowerPayload.unique_l lowerNative.payload
  obtain ⟨_, upperLengthEq, upperGraphEq⟩ := upperPayload.unique_l upperNative.payload
  subst μ J μ' J'
  exact ⟨restricted, operationImage, lengthImage, graphImage, upperPayload,
    j, j', h, h', H₀, Rel0, H₀', Rel0', k, lowerMap, upperMap, lowerResult, upperResult,
    lowerArrow, upperArrow, shift, read, square, wf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

