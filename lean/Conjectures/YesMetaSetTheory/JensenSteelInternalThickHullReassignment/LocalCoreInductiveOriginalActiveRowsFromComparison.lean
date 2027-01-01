import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.LocalCoreInductiveActiveCutFromNativeComparison


/-! # Original operation keys at a fixed completed index

The same comparison transports an original move and its selected row. The
target tree's move totality supplies a native indexed application at the
image key. Its selected row identifies the completed index. Strict growth
of the target's completed indices then identifies the original operation key.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Read the coordinate images of either original triple in the comparison.
Both pairs of the tag belong to the source by transitivity. -/
private theoremₛ js_local_core_original_triple_image_l
    {ω c d X R Y S j p p' a b H : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (image : Rd_entry_d p p' j) (tag : Rd_triple_d p a b H) :
    ∃ a' b' H', Rd_triple_d p' a' b' H' ∧ Rd_entry_d a a' j := by
  obtain_dep ⟨q, inner, outer⟩ := tag
  obtain ⟨aX, qX⟩ := outer.mem_l M tX (map.1.1.input_mem_of_pairMember image)
  obtain ⟨bX, hX⟩ := inner.mem_l M tX qX
  obtain_dep ⟨a', _, ha⟩ := map.1.1.2.2 a aX
  obtain_dep ⟨q', _, hq⟩ := map.1.1.2.2 q qX
  obtain_dep ⟨b', _, hb⟩ := map.1.1.2.2 b bX
  obtain_dep ⟨H', _, hH⟩ := map.1.1.2.2 H hX
  have outer' := (map.kpair_l Z hω tX tY source target image ha hq).mp outer
  have inner' := (map.kpair_l Z hω tX tY source target hq hb hH).mp inner
  exact ⟨a', b', H', ⟨q', inner', outer'⟩, ha⟩

/-- The original move graph gives a real target application at the image key.
The original selected-row graph, via row uniqueness, fixes its completed
index below the exchange ordinal, including when the payload is a short cut. -/
theoremₛ js_local_core_original_indexed_operation_image_l
    {ω c d X R Y S j cut root root' len len' order order' models models'
      maps maps' moves moves' owners owners' rows rows' stage index : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (fixedBelow : ∀ x, M.mem x cut → Rd_entry_d x x j)
    (indexBelow : M.mem index cut)
    (moveImage : Rd_entry_d moves moves' j) (tableImage : Rd_entry_d rows rows' j)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (leftApplication : Steel_indexed_application_d ω models moves owners rows stage index) :
    ∃ stageImage, Rd_entry_d stage stageImage j ∧
      Steel_indexed_application_d ω models' moves' owners' rows' stageImage index := by
  obtain_dep ⟨_, _, _, _, _, _, p, κ, L, F, _, row, H,
    _, _, _, _, _, _, _, move, payload, _, _, selected, _, tag, _⟩ :=
    leftApplication.original_step_l Z leftTree
  obtain ⟨stageX, pX⟩ := rd_entry_transitive_l tX (map.1.1.input_mem_of_pairMember moveImage) move
  obtain_dep ⟨stage', _, stageEdge⟩ := map.1.1.2.2 stage stageX
  obtain_dep ⟨p', _, payloadEdge⟩ := map.1.1.2.2 p pX
  have move' := (map.entry_l Z hω tX tY source target stageEdge payloadEdge moveImage).mp move
  have payloadTag : Rd_triple_d p κ L F := by
    obtain_dep ⟨q, outer, inner⟩ := payload
    exact ⟨q, inner, outer⟩
  obtain_dep ⟨κ', L', F', payloadTag', _⟩ :=
    js_local_core_original_triple_image_l Z hω tX tY source target map payloadEdge payloadTag
  have payload' : It_payload_d p' κ' L' F' := by
    obtain_dep ⟨q', inner, outer⟩ := payloadTag'
    exact ⟨q', outer, inner⟩
  obtain_dep ⟨nativeIndex, native⟩ := rightIndexed.total stage' p' κ' L' F' move' payload'
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, r', _,
    _, _, _, _, _, _, _, _, _, _, _, nativeEntry, _, nativeTag, _⟩ :=
    native.original_step_l Z rightTree
  have rowX := (rd_entry_transitive_l tX (map.1.1.input_mem_of_pairMember tableImage) selected).2
  obtain_dep ⟨imageRow, _, rowEdge⟩ := map.1.1.2.2 row rowX
  have imageEntry := (map.entry_l Z hω tX tY source target stageEdge rowEdge tableImage).mp selected
  have rowEq := rightIndexed.row_function.2 stage' imageRow r' imageEntry nativeEntry
  subst imageRow
  obtain_dep ⟨imageIndex, _, _, imageTag, indexEdge⟩ :=
    js_local_core_original_triple_image_l Z hω tX tY source target map rowEdge tag
  have imageFixed := map.1.1.1.2 index imageIndex index indexEdge (fixedBelow index indexBelow)
  have nativeIndexEq : nativeIndex = index := (imageTag.unique_l nativeTag).1.symm.trans imageFixed
  exact ⟨stage', stageEdge, nativeIndexEq ▸ native⟩

/-- The right original tree uses its completed index at a unique operation
key. Read its two real stages as ordinals and apply the strict increase of
completed indices, which is the same hypothesis as in `It_tree_core_d.indexed_cut_l`. -/
private theoremₛ js_local_core_original_indexed_key_unique_l
    {ω root len order models maps moves owners rows stage stage' index : M.Domain}
    (tree : It_tree_core_d Z ω root len order models maps moves)
    (increasing : ∀ i i' l l', M.mem i i' →
      Steel_indexed_application_d ω models moves owners rows i l →
      Steel_indexed_application_d ω models moves owners rows i' l' → M.mem l l')
    (app : Steel_indexed_application_d ω models moves owners rows stage index)
    (app' : Steel_indexed_application_d ω models moves owners rows stage' index) : stage = stage' := by
  obtain_dep ⟨s, _, _, _, _, _, _, _, _, _, _, _, _, hs, succ, _⟩ := app.original_step_l Z tree
  obtain_dep ⟨s', _, _, _, _, _, _, _, _, _, _, _, _, hs', succ', _⟩ := app'.original_step_l Z tree
  have ordinal := tree.diagram.order.ordinal
  have oi := (ordinal.mem hs).mem succ.predecessor_mem
  have oi' := (ordinal.mem hs').mem succ'.predecessor_mem
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oi oi' with same | before | after
  · exact same
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) index (increasing stage stage' index index before app app')).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) index (increasing stage' stage index index after app' app)).elim

/-- The chosen right key at the same completed index is the actual image of
the original left key. Only the two original table parameters have image
edges as inputs. -/
theoremₛ js_local_core_original_indexed_operation_key_image_l
    {ω c d X R Y S j cut root root' len len' order order' models models'
      maps maps' moves moves' owners owners' rows rows' stage stage' index : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (fixedBelow : ∀ x, M.mem x cut → Rd_entry_d x x j)
    (indexBelow : M.mem index cut)
    (moveImage : Rd_entry_d moves moves' j) (tableImage : Rd_entry_d rows rows' j)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (rightIncreasing : ∀ i i' l l', M.mem i i' →
      Steel_indexed_application_d ω models' moves' owners' rows' i l →
      Steel_indexed_application_d ω models' moves' owners' rows' i' l' → M.mem l l')
    (leftApplication : Steel_indexed_application_d ω models moves owners rows stage index)
    (rightApplication : Steel_indexed_application_d ω models' moves' owners' rows' stage' index) :
    Rd_entry_d stage stage' j := by
  obtain_dep ⟨key, edge, native⟩ := js_local_core_original_indexed_operation_image_l Z
    hω tX tY source target map fixedBelow indexBelow moveImage tableImage leftTree rightTree
    rightIndexed leftApplication
  have keyEq := js_local_core_original_indexed_key_unique_l Z rightTree rightIncreasing native rightApplication
  exact keyEq ▸ edge

/-- Use the derived original key image in the active Jensen cut comparison. -/
theoremₛ js_local_core_inductive_active_cut_from_original_operation_key_l
    {n m : Nat} {passive : UnarySchema n} {passive' : UnarySchema m}
    {ρ : Env M n} {σ : Env M m}
    {carrier length left right leftRange rightRange i P Q E F tests A A' : M.Domain}
    {ω c d R S j : M.Domain}
    {c₀ d₀ X R₀ Y S₀ k cut root root' len len' order order' models models'
      maps maps' moves moves' owners owners' rows rows' stage stage' index : M.Domain}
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
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ d₀ X Y k)
    (fixed : ∀ x, M.mem x P → Rd_entry_d x x k)
    (fixedBelow : ∀ x, M.mem x cut → Rd_entry_d x x k)
    (indexBelow : M.mem index cut)
    (moveImage : Rd_entry_d moves moves' k) (tableImage : Rd_entry_d rows rows' k)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (rightIncreasing : ∀ a b l l', M.mem a b →
      Steel_indexed_application_d ω models' moves' owners' rows' a l →
      Steel_indexed_application_d ω models' moves' owners' rows' b l' → M.mem l l')
    (leftApplication : Steel_indexed_application_d ω models moves owners rows stage index)
    (rightApplication : Steel_indexed_application_d ω models' moves' owners' rows' stage' index)
    (testsInside : M.MemberSubset tests P)
    (leftRead : Js_local_core_indexed_successor_predicate_d tests E rows stage index A)
    (rightRead : Js_local_core_indexed_successor_predicate_d tests F rows' stage' index A') :
    ∃ segment E' F', segment = P ∧ segment = Q ∧
      M.TransitiveSet segment ∧ M.MemberSubset segment carrier ∧
      (∀ x, M.mem x E' ↔ M.mem x segment ∧ M.mem x E) ∧
      (∀ x, M.mem x F' ↔ M.mem x segment ∧ M.mem x F) ∧ E' = F' := by
  have stageImage := js_local_core_original_indexed_operation_key_image_l Z comparison.hω tX tY
    source target map fixedBelow indexBelow moveImage tableImage leftTree rightTree rightIndexed
    rightIncreasing leftApplication rightApplication
  have leftOperation : Js_local_core_native_indexed_operation_d Z ω rows stage index :=
    ⟨root, len, order, models, maps, moves, owners, leftTree, leftIndexed, leftApplication⟩
  have rightOperation : Js_local_core_native_indexed_operation_d Z ω rows' stage' index :=
    ⟨root', len', order', models', maps', moves', owners', rightTree, rightIndexed, rightApplication⟩
  exact js_local_core_inductive_active_cut_from_native_comparison_l Z lengthOrdinal leftGraph rightGraph
    stages hi rowP rowQ subP subQ predP predQ comparison tX tY source target map fixed
    tableImage stageImage (Or.inl rfl) leftOperation rightOperation testsInside leftRead rightRead

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
