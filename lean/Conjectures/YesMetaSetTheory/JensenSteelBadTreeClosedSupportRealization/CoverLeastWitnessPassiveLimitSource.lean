import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessPassiveActualMerge

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ Js_cover_terminal_branch_record_d.passive_limit_source_drop_readback_l
    {ω a δ F B W Δ : M.Domain} {u U V : Fin 11 → M.Domain} {b : M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (mergeRead : ∀ i j, Rd_entry_d i j (U 1) ↔
      Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameDrops : U 9 = V 9)
    (oldDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9)) :
    ∀ i, M.mem i Δ ↔ M.mem i δ ∧ Rd_entry_d i δ (U 1) ∧ M.mem i (U 9) := by
  have oldTree := (un.certify_l Z (source.family.to_cover_prefix_family_l Z)).tree
  have oldBound {i : M.Domain} (hi : M.mem i b) : M.mem i δ := by
    obtain_dep ⟨r, β, rβ, hiβ⟩ := (readB i).mp hi
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    exact (source.family.row_cut_l Z nr code).row.bounded i
      ((source.record_branch_l Z nr code rβ).1.subset i hiβ)
  have edge {i : M.Domain} (hi : M.mem i b) : Rd_entry_d i δ (U 1) :=
    (mergeRead i δ).mpr (Or.inr ⟨rfl, Or.inr hi⟩)
  intro i
  constructor
  · intro hi
    obtain ⟨hib, hd⟩ := (oldDrop i).mp hi
    exact ⟨oldBound hib, edge hib, sameDrops.symm ▸ hd⟩
  · rintro ⟨hi, e, hd⟩
    have inBranch : M.mem i b := by
      rcases (mergeRead i δ).mp e with old | ⟨_, eq | hib⟩
      · have impossible : M.mem δ δ := un.length ▸ (oldTree.order.bound i δ old).2
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ impossible).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hi)).elim
      · exact hib
    exact (oldDrop i).mpr ⟨inBranch, sameDrops ▸ hd⟩

private theoremₛ js_least_witness_passive_limit_source_from_tail_l
    {ω a δ β d Y S h Δ : M.Domain} {U U' : Fin 11 → M.Domain}
    (ambient : Js_cover_tree_row_d Z ω a β U')
    (lengthEq : U' 0 = β)
    (next : M.SuccessorOf β δ) (haδ : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i δ ∧ Rd_entry_d i δ (U' 1) ∧ M.mem i (U' 9))
    (dropSteps : ∀ i, M.mem i (U' 9) → ∃ j, M.SuccessorOf i j)
    (readQ : ∀ i c, Rd_entry_d i c (U' 2) ↔
      Rd_entry_d i c (U 2) ∨ i = δ ∧ c = d)
    (sources : ∀ i code, Rd_entry_d i code (U 2) → It_source_d Z ω code)
    (hδ : M.mem h δ) (row : Rd_entry_d δ d (U' 2))
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (transY : M.TransitiveSet Y) :
    It_source_d Z ω d := by
  have hδs : M.mem δ (U' 0) := by rw [lengthEq]; exact next.predecessor_mem
  have noDrop : ¬ M.mem δ (U' 9) := by
    intro hd
    obtain_dep ⟨j, last⟩ := dropSteps δ hd
    exact it_successor_not_limit_l Z.1 (limit.1.mem last.predecessor_mem) last limit
  obtain_dep ⟨Tail, _, readTail, _, _, cofinalTail, availableTail⟩ :=
    js_phalanx_limit_tail_l Z ambient.tree ambient.maps hδs haδ limit finite readDrop noDrop
  obtain_dep ⟨i, hiTail, hi⟩ := cofinalTail h hδ
  obtain ⟨hiδ, iEdge, _, _⟩ := (readTail i).mp hiTail
  have hiβ : M.mem i β := (next i).mpr (Or.inl hiδ)
  have hiLength : M.mem i (U' 0) := by rw [lengthEq]; exact hiβ
  obtain_dep ⟨model, rowI⟩ := (ambient.tree.model_domain i).mp hiLength
  have oldRow : Rd_entry_d i model (U 2) := by
    rcases (readQ i model).mp rowI with old | ⟨rfl, rfl⟩
    · exact old
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ hiδ).elim
  obtain_dep ⟨X, R, modelMem, _⟩ := ambient.literal i model rowI
  obtain_dep ⟨incoming, hIncoming⟩ :=
    availableTail i δ hiTail iEdge (ambient.tree.order.refl δ hδs)
  have incomingMap := ambient.maps.typed i δ incoming model X R d Y S
    hIncoming rowI row modelMem.1 target.1
  obtain_dep ⟨L, imageSource⟩ :=
    (sources i model oldRow).image_mem_l Z modelMem.1 target transY incomingMap
  exact it_source_mem_l Z target imageSource

/-- 实际合并行上的 passive limit：新极限源由真实旧尾段入腿运输，
    因而保留原装配的全部表、读回、协议和投影，不另要求顶层源证书。 -/
theoremₛ js_least_witness_passive_limit_actual_merge_agreement_from_real_leg_l
    {ω a δ F B W κ Ebar τ V h cut Δ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (k : M.Domain)
    (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (wellFounded : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B J X p H R q C W,
        (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (U 1) (U 9) i) →
        (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (U 1)) →
        It_system_d B J (U 2) (U 3) X p H R → Di_limit_d X p H R q C W →
        Di_classes_d X H q → Wf_rel_d C W)
    (oldCoherent : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ {n r i j f x y : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r →
        Js_phalanx_limit_index_d a b (U 1) (U 9) i →
        Js_phalanx_limit_index_d a b (U 1) (U 9) j →
        It_map_d (v 3) i j f → Rd_entry_d x y f →
        (Js_cover_stage_mark_d (v 10) i x ↔ Js_cover_stage_mark_d (v 10) j y))
    (oτ : M.IsOrdinal τ) (reflected : Ja_value_d Ebar τ V)
    (anchors : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ x, M.mem x V → ∃ i A, Js_phalanx_limit_index_d a b (U 1) (U 9) i ∧
        M.mem x A ∧ M.TransitiveSet A ∧
        (∀ y, M.mem y A → (Js_cover_stage_mark_d (U 10) i y ↔ M.mem y Ebar)) ∧
        (∀ j f, Js_phalanx_limit_index_d a b (U 1) (U 9) j → It_map_d (U 3) i j f →
          ∀ y, M.mem y A → Rd_entry_d y y f))
    (κLimit : M.IsLimitOrdinal κ) (κW : M.mem κ W) (transW : M.TransitiveSet W)
    (κcut : M.MemberSubset κ cut)
    (cofinal : ∀ ξ, M.mem ξ κ → ∃ n r,
      Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (thresholdOrdinal : ∀ n r, Rd_entry_d n r F → M.IsOrdinal n)
    (dropSteps : ∀ i, M.mem i (U 9) → ∃ j, M.SuccessorOf i j)
    (steps : ∀ i stage, M.mem stage (U 0) → M.mem a stage →
      M.SuccessorOf stage i → It_step_d Z ω (U 1) (U 2) (U 3) (U 4) i stage)
    (limits : ∀ stage, M.mem stage (U 0) → M.mem a stage →
      M.IsLimitOrdinal stage → It_limit_d (U 1) (U 2) (U 3) stage)
    (sources : ∀ i code, Rd_entry_d i code (U 2) → It_source_d Z ω code)
    (first : Js_first_exchange_d (U 1) (U 4) (U 7))
    (exchange : Rd_entry_d h cut (U 7)) (hδ : M.mem h δ) (oCut : M.IsOrdinal cut) :
    ∃ (b β T' Q' G' Degree' F' d Y S A C : M.Domain) (U' : Fin 11 → M.Domain),
      It_branch_d δ (U 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) ∧
      U' = (fun i => [β, T', Q', G', U 4, U 5, Degree', U 7, U 8, U 9, F'].get i) ∧
      M.SuccessorOf β δ ∧
      Js_phalanx_tables_d Z a β T' Q' G' (U 4) (U 5) Degree' (U 7) (U 8) (U 9) ∧
      Js_phalanx_actual_maps_d Z ω a T' Q' G' (U 9) ∧ It_limit_d T' Q' G' δ ∧
      (∀ i j, Rd_entry_d i j T' ↔
        Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b)) ∧
      (∀ r f, Rd_entry_d r f G' → ∃ i j, KPair_d M r i j) ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F' β ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c (U 2) ∨ i = δ ∧ c = d) ∧
      (∀ i B, Rd_entry_d i B F' ↔ Rd_entry_d i B (U 10) ∨ i = δ ∧ B = A) ∧
      (∀ i f x y, M.mem i δ → It_map_d G' i δ f → Rd_entry_d x y f →
        (Js_cover_stage_mark_d (U 10) i x ↔ M.mem y A)) ∧
      Rd_entry_d δ d Q' ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ M.MemberSubset V Y ∧
      Ja_value_d A τ V ∧ Ra_cut_d A V C ∧ Ra_cut_d Ebar V C ∧
      Js_cover_tree_row_d Z ω a β U' ∧
      Js_cover_tree_restriction_d u U' ∧ U' 9 = U 9 ∧
      It_source_d Z ω d ∧
      Js_least_witness_agrees_d W Y κ ∧
        ∃ Qdom r, Fn0_d Qdom Y r ∧ ∀ ξ, M.mem ξ κ → ∃ i model X R incoming,
          Js_least_witness_limit_leg_d Z ω δ (U' 1) (U' 2) (U' 3) d Y S W ξ
            i model X R incoming ∧ It_project_d r i incoming := by
  obtain_dep ⟨b, β, T', Q', G', Degree', F', d, Y, S, A, C, U',
    branch, readB, rowEq, next, newTree, newMaps, cover, readT, keys,
    newPredicates, readQ, readF, stable, rowNew, target, transY, sub, layer,
    cutA, refCut, ambientNew, extension, sameDrops, output⟩ :=
    js_least_witness_passive_limit_actual_merge_agreement_l Z
      (source := source) (un := un) (k := k) (limit := limit) (finite := finite)
      (readDrop := readDrop) (wellFounded := wellFounded) (oldCoherent := oldCoherent)
      (oτ := oτ) (reflected := reflected) (anchors := anchors)
      (κLimit := κLimit) (κW := κW) (transW := transW) (κcut := κcut)
      (cofinal := cofinal) (thresholdOrdinal := thresholdOrdinal)
      (dropSteps := dropSteps) (steps := steps) (limits := limits)
      (sources := sources) (first := first) (exchange := exchange)
      (hδ := hδ) (oCut := oCut)
  have family := source.family.to_cover_prefix_family_l Z
  have haδ : M.mem a δ := by simpa [un.length] using family.root
  have lengthEq : U' 0 = β := by rw [rowEq]; rfl
  have readT' : ∀ i j, Rd_entry_d i j (U' 1) ↔
      Rd_entry_d i j (U 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b) := by
    intro i j
    rw [rowEq]
    exact readT i j
  have readQ' : ∀ i c, Rd_entry_d i c (U' 2) ↔
      Rd_entry_d i c (U 2) ∨ i = δ ∧ c = d := by
    intro i c
    rw [rowEq]
    exact readQ i c
  have rowNew' : Rd_entry_d δ d (U' 2) := by
    rw [rowEq]
    exact rowNew
  have readDropNew : ∀ i, M.mem i Δ ↔ M.mem i δ ∧
      Rd_entry_d i δ (U' 1) ∧ M.mem i (U' 9) :=
    source.passive_limit_source_drop_readback_l Z un readB readT' sameDrops
      (readDrop b branch readB)
  have dropStepsNew : ∀ i, M.mem i (U' 9) → ∃ j, M.SuccessorOf i j := by
    intro i hi
    rw [sameDrops] at hi
    exact dropSteps i hi
  have targetSource : It_source_d Z ω d :=
    js_least_witness_passive_limit_source_from_tail_l Z
      (ambient := ambientNew) (lengthEq := lengthEq) (next := next)
      (haδ := haδ) (limit := limit)
      (finite := finite) (readDrop := readDropNew) (dropSteps := dropStepsNew)
      (readQ := readQ') (sources := sources) (hδ := hδ) (row := rowNew')
      (target := target) (transY := transY)
  obtain_dep ⟨agreement, Qdom, r, value, legs⟩ := output targetSource
  exact ⟨b, β, T', Q', G', Degree', F', d, Y, S, A, C, U',
    branch, readB, rowEq, next, newTree, newMaps, cover, readT, keys,
    newPredicates, readQ, readF, stable, rowNew, target, transY, sub, layer,
    cutA, refCut, ambientNew, extension, sameDrops, targetSource,
    agreement, Qdom, r, value, legs⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
