import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.LocalCoreInductiveOriginalActiveRowsFromComparison
import Conjectures.YesMetaSetTheory.IterationLimitPrefix.Proof


/-! # Original active rows in a local comparison

A Jensen successor contains the trace of its archive predicate on an
internal bound. A comparison in the archive language gives the entire
target trace. The two tag fibers recover the move and selected-row tables
on the corresponding actual tree prefixes.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- On the bounded part of the archive, a tag reads one original graph.
The bound contains the tagged original pair exactly when the successor
of its operation key is in the initialSegment. -/
structure Js_local_core_archived_operation_column_d
    (β bound archive label original : M.Domain) : Prop where
  read : ∀ p tag, KPair_d M tag p label → M.mem tag bound →
    (M.mem tag archive ↔ M.mem p original)
  bounded : ∀ i x p tag, KPair_d M p i x → KPair_d M tag p label → M.mem p original →
    (M.mem tag bound ↔ ∃ s, M.mem s β ∧ M.SuccessorOf s i)

private theoremₛ js_local_core_archived_column_function_l
    {β bound archive label original trace column : M.Domain}
    (originalFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) original)
    (archiveRead : Js_local_core_archived_operation_column_d β bound archive label original)
    (cut : Ra_cut_d archive bound trace)
    (fiber : Rd_fun_d .fiber trace label trace column) :
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) column ∧ ∀ i x, Rd_entry_d i x column ↔
      (∃ s, M.mem s β ∧ M.SuccessorOf s i) ∧ Rd_entry_d i x original := by
  have decode p (hp : M.mem p column) :
      ∃ tag, KPair_d M tag p label ∧ M.mem tag bound ∧ M.mem p original := by
    obtain_dep ⟨tag, code, ht⟩ := (fiber p).mp hp
    have ht' := ((ra_cut_iff_l.mp cut) tag).mp ht
    exact ⟨tag, code, ht'.1, (archiveRead.read p tag code ht'.1).mp ht'.2⟩
  have entry i x : Rd_entry_d i x column ↔
      (∃ s, M.mem s β ∧ M.SuccessorOf s i) ∧ Rd_entry_d i x original := by
    constructor
    · rintro ⟨p, pair, hp⟩
      obtain_dep ⟨tag, code, ht, originalMem⟩ := decode p hp
      exact ⟨(archiveRead.bounded i x p tag pair code originalMem).mp ht, p, pair, originalMem⟩
    · rintro ⟨retained, ⟨p, pair, originalMem⟩⟩
      obtain_dep ⟨tag, code⟩ := (kp_pair_l (ZF.modelsKP Z)).total p label
      have ht := (archiveRead.bounded i x p tag pair code originalMem).mpr retained
      have ha := (archiveRead.read p tag code ht).mpr originalMem
      exact ⟨p, pair, (fiber p).mpr ⟨tag, code, ((ra_cut_iff_l.mp cut) tag).mpr ⟨ht, ha⟩⟩⟩
  refine ⟨⟨?_, ?_⟩, entry⟩
  · intro p hp
    obtain_dep ⟨_, _, _, originalMem⟩ := decode p hp
    exact originalFn.1 p originalMem
  · intro i a b ha hb
    exact originalFn.2 i a b ((entry i a).mp ha).2 ((entry i b).mp hb).2

/-- Construct a source fiber by rudimentary closure and identify its image
as the target fiber by the bounded formula for the same rudimentary operation. -/
private theoremₛ js_local_core_archived_column_image_l
    {ω c d X R Y S k trace trace' label label' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k) (closed : Rd_closed_d X)
    (traceImage : Rd_entry_d trace trace' k) (labelImage : Rd_entry_d label label' k) :
    ∃ column column', Rd_entry_d column column' k ∧
      Rd_fun_d .fiber trace label trace column ∧ Rd_fun_d .fiber trace' label' trace' column' := by
  have hTrace := map.1.1.input_mem_of_pairMember traceImage
  have hLabel := map.1.1.input_mem_of_pairMember labelImage
  obtain_dep ⟨column, hColumn, fiber⟩ := closed.exists_l (ZF.modelsKP Z) .fiber hTrace hLabel hTrace
  obtain_dep ⟨column', _, edge⟩ := map.1.1.2.2 column hColumn
  let ρ (T label G : M.Domain) : Env M 3 :=
    ⟨Fin.cases G (Fin.cases label (fun _ => T)), fun _ => T⟩
  let φ : Formula 1 3 := rd_graph_m .fiber (.bound 2) (.bound 1) (.bound 2) .newest
  have read (T label G : M.Domain) : Formula.satisfies (ρ T label G) φ ↔ Rd_fun_d .fiber T label T G :=
    rd_graph_sat_l (ZF.modelsKP Z) (ρ T label G) .fiber (.bound 2) (.bound 1) (.bound 2) .newest
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tX tY source target map φ
    (rd_graph_closed_l .fiber _ _ _ _ rfl rfl rfl rfl) (rd_graph_delta_l ..)
    (ρ trace label column) (ρ trace' label' column')
    (Fin.cases edge (Fin.cases labelImage (fun _ => traceImage)))
  exact ⟨column, column', edge, fiber, (read trace' label' column').mp
    (transfer.mp ((read trace label column).mpr fiber))⟩

/-- The actual initialSegment retains the original model, owner, selected row and
operation payload. The indexed application reads both the full extender
and its proper restriction. -/
private theoremₛ js_local_core_indexed_prefix_of_columns_l
    {ω root len order models maps moves owners rows β shortMoves shortRows : M.Domain}
    (tree : It_tree_core_d Z ω root len order models maps moves)
    (indexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (hβ : M.mem β len) (nonempty : ∃ s, M.mem s β)
    (moveFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) shortMoves) (rowFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) shortRows)
    (moveRead : ∀ i p, Rd_entry_d i p shortMoves ↔
      (∃ s, M.mem s β ∧ M.SuccessorOf s i) ∧ Rd_entry_d i p moves)
    (rowRead : ∀ i r, Rd_entry_d i r shortRows ↔
      (∃ s, M.mem s β ∧ M.SuccessorOf s i) ∧ Rd_entry_d i r rows) :
    ∃ prefixOrder prefixModels prefixMaps prefixOwners,
      It_tree_core_d Z ω root β prefixOrder prefixModels prefixMaps shortMoves ∧
      Steel_indexed_moves_d Z ω prefixModels shortMoves prefixOwners shortRows ∧
      ∀ i l, Steel_indexed_application_d ω prefixModels shortMoves prefixOwners shortRows i l ↔
        (∃ s, M.mem s β ∧ M.SuccessorOf s i) ∧
          Steel_indexed_application_d ω models moves owners rows i l := by
  obtain_dep ⟨prefixOrder, prefixModels, prefixMaps, canonicalMoves, prefixTree,
    _, modelRead, _, canonicalRead⟩ := tree.prefix_l Z hβ nonempty
  have sameMoves := prefixTree.move_function.1.eq_of_pairMember_iff Z.1 moveFn.1
    (fun i p => (canonicalRead i p).trans (moveRead i p).symm)
  subst canonicalMoves
  have ordinal := tree.diagram.order.ordinal.mem hβ
  obtainₛ D, domain := ⟪i ∈ β | ∃ s ∈ β, KP.succ0_sat_l(s, i)⟫
  have retained i : M.mem i D ↔ ∃ s, M.mem s β ∧ M.SuccessorOf s i :=
    (domain i).trans ⟨And.right, fun ⟨s, hs, successor⟩ =>
      ⟨ordinal.transitive s hs i successor.predecessor_mem, s, hs, successor⟩⟩
  obtainₛ prefixOwners, ownerCut := ⟪owners ↾ D⟫ using (kp_pair_l (ZF.modelsKP Z))
  have ownerRead i A := (ownerCut.2 i A).trans (and_congr (retained i) Iff.rfl)
  have application i l :
      Steel_indexed_application_d ω prefixModels shortMoves prefixOwners shortRows i l ↔
        (∃ s, M.mem s β ∧ M.SuccessorOf s i) ∧
          Steel_indexed_application_d ω models moves owners rows i l := by
    constructor
    · intro row
      obtain_dep ⟨c, A, r, p, κ, L, F, H, model, owner, selected, member, tag, move,
        payload, indexOrdinal, restriction⟩ := row
      obtain_dep ⟨keep, originalMove⟩ := (moveRead i p).mp move
      exact ⟨keep, c, A, r, p, κ, L, F, H, ((modelRead i c).mp model).2,
        ((ownerRead i A).mp owner).2, ((rowRead i r).mp selected).2, member, tag,
        originalMove, payload, indexOrdinal, restriction⟩
    · rintro ⟨keep, row⟩
      obtain_dep ⟨c, A, r, p, κ, L, F, H, model, owner, selected, member, tag, move,
        payload, indexOrdinal, restriction⟩ := row
      obtain_dep ⟨s, hs, succ⟩ := keep
      have hi := ordinal.transitive s hs i succ.predecessor_mem
      exact ⟨c, A, r, p, κ, L, F, H, (modelRead i c).mpr ⟨hi, model⟩,
        (ownerRead i A).mpr ⟨⟨s, hs, succ⟩, owner⟩, (rowRead i r).mpr ⟨⟨s, hs, succ⟩, selected⟩,
        member, tag, (moveRead i p).mpr ⟨⟨s, hs, succ⟩, move⟩, payload, indexOrdinal, restriction⟩
  have prefixIndexed : Steel_indexed_moves_d Z ω prefixModels shortMoves prefixOwners shortRows := by
    refine ⟨rowFn, ?_⟩
    intro i p κ L F hp payload
    obtain_dep ⟨keep, hm⟩ := (moveRead i p).mp hp
    exact (indexed.total i p κ L F hm payload).imp (fun l row => (application i l).mpr ⟨keep, row⟩)
  exact ⟨prefixOrder, prefixModels, prefixMaps, prefixOwners, prefixTree, prefixIndexed, application⟩

private theoremₛ js_local_core_archived_query_iff_l
    {β original column stage index a B : M.Domain}
    (rowRead : ∀ i r, Rd_entry_d i r column ↔
      (∃ s, M.mem s β ∧ M.SuccessorOf s i) ∧ Rd_entry_d i r original)
    (keep : ∃ s, M.mem s β ∧ M.SuccessorOf s stage) :
    Js_local_core_indexed_active_query_d column stage index a B ↔
      Js_local_core_indexed_active_query_d original stage index a B := by
  constructor
  · rintro ⟨r, κ, H, U, entry, tag, component, test⟩
    exact ⟨r, κ, H, U, ((rowRead stage r).mp entry).2, tag, component, test⟩
  · rintro ⟨r, κ, H, U, entry, tag, component, test⟩
    exact ⟨r, κ, H, U, (rowRead stage r).mpr ⟨keep, entry⟩, tag, component, test⟩

/-- Jensen–Steel 6.2. Both transported tables are fibers of the same local
archive trace. The actual prefixes identify the image key at the completed
index and recover the answers on the original selected rows. -/
theoremₛ js_local_core_original_active_queries_from_archive_l
    {ω c d X R Y S k cut base bound bound' archive archive' moveLabel rowLabel
      root root' len len' order order' models models' maps maps' moves moves'
      owners owners' rows rows' β β' stage stage' index : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (archiveMap : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X archive Y archive' k)
    (sourceStep : Ja_step_d archive base X)
    (boundImage : Rd_entry_d bound bound' k)
    (fixedBelow : ∀ x, M.mem x cut → Rd_entry_d x x k)
    (indexBelow : M.mem index cut)
    (moveLabelBelow : M.mem moveLabel cut) (rowLabelBelow : M.mem rowLabel cut)
    (leftTree : It_tree_core_d Z ω root len order models maps moves)
    (rightTree : It_tree_core_d Z ω root' len' order' models' maps' moves')
    (leftIndexed : Steel_indexed_moves_d Z ω models moves owners rows)
    (rightIndexed : Steel_indexed_moves_d Z ω models' moves' owners' rows')
    (leftMoves : Js_local_core_archived_operation_column_d β bound archive moveLabel moves)
    (rightMoves : Js_local_core_archived_operation_column_d β' bound' archive' moveLabel moves')
    (leftRows : Js_local_core_archived_operation_column_d β bound archive rowLabel rows)
    (rightRows : Js_local_core_archived_operation_column_d β' bound' archive' rowLabel rows')
    (hβ : M.mem β len) (hβ' : M.mem β' len')
    (keep : ∃ s, M.mem s β ∧ M.SuccessorOf s stage)
    (keep' : ∃ s, M.mem s β' ∧ M.SuccessorOf s stage')
    (rightIncreasing : ∀ i j l l', M.mem i j →
      Steel_indexed_application_d ω models' moves' owners' rows' i l →
      Steel_indexed_application_d ω models' moves' owners' rows' j l' → M.mem l l')
    (leftApplication : Steel_indexed_application_d ω models moves owners rows stage index)
    (rightApplication : Steel_indexed_application_d ω models' moves' owners' rows' stage' index) :
    Rd_entry_d stage stage' k ∧ ∀ a B, Rd_entry_d a a k → Rd_entry_d B B k →
      (Js_local_core_indexed_active_query_d rows stage index a B ↔
        Js_local_core_indexed_active_query_d rows' stage' index a B) := by
  have closed := (ja_step_spec_l (ZF.models_kpi_l Z) sourceStep).1
  obtain_dep ⟨trace, traceCut⟩ := ra_cut_exists_l (ZF.modelsKP Z) archive bound
  have traceX := closed.2 bound (map.1.1.input_mem_of_pairMember boundImage) trace traceCut
  obtain_dep ⟨trace', _, traceImage⟩ := map.1.1.2.2 trace traceX
  have traceCut' : Ra_cut_d archive' bound' trace' := ra_cut_iff_l.mpr
    (spred_trace_l (kp_pair_l (ZF.modelsKP Z)) Z hω archiveMap tY boundImage traceImage (ra_cut_iff_l.mp traceCut))
  obtain_dep ⟨shortMoves, shortMoves', moveImage, moveFiber, moveFiber'⟩ :=
    js_local_core_archived_column_image_l Z hω tX tY source target map closed.1
      traceImage (fixedBelow moveLabel moveLabelBelow)
  obtain_dep ⟨shortRows, shortRows', tableImage, rowFiber, rowFiber'⟩ :=
    js_local_core_archived_column_image_l Z hω tX tY source target map closed.1
      traceImage (fixedBelow rowLabel rowLabelBelow)
  obtain ⟨moveFn, moveRead⟩ := js_local_core_archived_column_function_l Z leftTree.move_function
    leftMoves traceCut moveFiber
  obtain ⟨moveFn', moveRead'⟩ := js_local_core_archived_column_function_l Z rightTree.move_function
    rightMoves traceCut' moveFiber'
  obtain ⟨rowFn, rowRead⟩ := js_local_core_archived_column_function_l Z leftIndexed.row_function
    leftRows traceCut rowFiber
  obtain ⟨rowFn', rowRead'⟩ := js_local_core_archived_column_function_l Z rightIndexed.row_function
    rightRows traceCut' rowFiber'
  obtain_dep ⟨order₀, models₀, maps₀, owners₀, tree₀, indexed₀, applications₀⟩ :=
    js_local_core_indexed_prefix_of_columns_l Z leftTree leftIndexed hβ
      (keep.imp (fun _ h => h.1)) moveFn rowFn moveRead rowRead
  obtain_dep ⟨order₁, models₁, maps₁, owners₁, tree₁, indexed₁, applications₁⟩ :=
    js_local_core_indexed_prefix_of_columns_l Z rightTree rightIndexed hβ'
      (keep'.imp (fun _ h => h.1)) moveFn' rowFn' moveRead' rowRead'
  have app₀ := (applications₀ stage index).mpr ⟨keep, leftApplication⟩
  have app₁ := (applications₁ stage' index).mpr ⟨keep', rightApplication⟩
  have prefixIncreasing i j l l' (ij : M.mem i j)
      (first : Steel_indexed_application_d ω models₁ shortMoves' owners₁ shortRows' i l)
      (second : Steel_indexed_application_d ω models₁ shortMoves' owners₁ shortRows' j l') :=
    rightIncreasing i j l l' ij ((applications₁ i l).mp first).2 ((applications₁ j l').mp second).2
  have stageImage := js_local_core_original_indexed_operation_key_image_l Z hω tX tY source target
    map fixedBelow indexBelow moveImage tableImage tree₀ tree₁ indexed₁ prefixIncreasing app₀ app₁
  have operation₀ : Js_local_core_native_indexed_operation_d Z ω shortRows stage index :=
    ⟨root, β, order₀, models₀, maps₀, shortMoves, owners₀, tree₀, indexed₀, app₀⟩
  have operation₁ : Js_local_core_native_indexed_operation_d Z ω shortRows' stage' index :=
    ⟨root', β', order₁, models₁, maps₁, shortMoves', owners₁, tree₁, indexed₁, app₁⟩
  obtain ⟨_, agreement⟩ := js_local_core_native_same_index_query_agreement_l Z hω tX tY source target
    map tableImage stageImage (Or.inl rfl) operation₀ operation₁
  refine ⟨stageImage, ?_⟩
  intro a B ha hB
  have leftQuery := js_local_core_archived_query_iff_l (index := index) (a := a) (B := B) rowRead keep
  have rightQuery := js_local_core_archived_query_iff_l (index := index) (a := a) (B := B) rowRead' keep'
  exact leftQuery.symm.trans ((agreement a B ha hB).trans rightQuery)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
