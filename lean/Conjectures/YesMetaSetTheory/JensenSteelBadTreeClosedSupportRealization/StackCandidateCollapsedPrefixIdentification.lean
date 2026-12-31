import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackCandidateCollapsedLowFormula

/-! # 候选坍塌中的固定低层被动前缀识别

Round 67 的图构造给出了由实际 collapse 图恢复的被动前缀。这里不再把固定前缀
的成员关系作为图标签读回输入，而是从源低层的实际 Jensen 层、序数高度、
Jensen 行索引和原生截取出发，证明该固定前缀本身就是被动截取。随后用同一
原生截取的唯一性，把它与图构造出的前缀相等同。候选层 `Xc` 与源低层 `N`
始终作为不同的层处理。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 固定低层上的原生截取若取自实际 Jensen 序列，则它正是该序列在低层高度
    以下的被动前缀。证明先由 Jensen 层传递性读出行索引，再由真实序数高度把
    索引送入 `η`；实际坍塌图随后构造同一被动前缀，并由原生截取唯一性识别
    二者相等。这里没有输入固定前缀的图标签读回。 -/
theoremₛ js_stack_candidate_low_native_prefix_identification_l
    {N Y S σ Rlow F η P a : M.Domain}
    (graph : Js_stack_candidate_low_graph_d N Y S σ Rlow)
    (level : Ja_value_d F a N) (height : Ra_height_d η N)
    (indexed : Je_seq_indexed_d F)
    (hF : M.mem F N)
    (native : Ra_cut_d F N P) :
    ∃ Q, P = Q ∧ Ra_cut_d F N Q ∧
      Je_seq_passive_cut_d F η Q ∧ Je_seq_passive_cut_d F η P ∧
      M.MemberSubset P N ∧
      (∀ p, M.mem p P ↔
        Js_stack_candidate_low_passive_label_d N Y σ Rlow F η p) ∧
      (∀ p, M.mem p P → ∃ i s q,
        M.mem i N ∧ M.mem s N ∧ M.mem q N ∧
        M.mem i η ∧ M.mem s p ∧ M.mem q s ∧
        KPair_d M p i q ∧ Ri_valid_d q) := by
  have trN : M.TransitiveSet N := ja_value_trans_l (ZF.models_kpi_l Z) level
  have rows : M.MemberSubset F N := fun p hp => trN F hF p hp
  have below (p : M.Domain) (hp : M.mem p F) : Je_seq_index_below_d p η := by
    obtain_dep ⟨i, κ, B, oi, tag⟩ := indexed p hp
    obtain_dep ⟨q, κB, pair⟩ := tag
    have hiN : M.mem i N := (pair.mem_l M trN (rows p hp)).1
    exact ⟨i, (height i).mpr ⟨hiN, oi⟩, κ, B, ⟨q, κB, pair⟩⟩
  have passive : Je_seq_passive_cut_d F η P := by
    intro p
    constructor
    · intro hp
      obtain_dep ⟨_hpN, hpF⟩ := (ra_cut_iff_l.mp native p).mp hp
      exact ⟨hpF, below p hpF⟩
    · rintro ⟨hpF, _below⟩
      exact (ra_cut_iff_l.mp native p).mpr ⟨rows p hpF, hpF⟩
  obtainₛ Q, readQ := ⟪p ∈ F | Js_stack_candidate_low_index_bounds_d(p, η)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have labelsQ (p : M.Domain) :
      M.mem p Q ↔ Js_stack_candidate_low_passive_label_d N Y σ Rlow F η p := by
    constructor
    · intro hp
      have row := (readQ p).mp hp
      exact (js_stack_candidate_low_passive_label_iff_l graph hF (rows p row.1)).mpr row
    · intro label
      exact (readQ p).mpr
        ((js_stack_candidate_low_passive_label_iff_l graph hF label.1).mp label)
  obtain_dep ⟨cutQ, subQ⟩ := js_stack_candidate_low_passive_cut_of_graph_l graph hF rows labelsQ
  have witnessesQ (p : M.Domain) (hp : M.mem p Q) :
      ∃ i s q, M.mem i N ∧ M.mem s N ∧ M.mem q N ∧
        M.mem i η ∧ M.mem s p ∧ M.mem q s ∧
        KPair_d M p i q ∧ Ri_valid_d q := by
    obtain_dep ⟨i, hi, s, hs, q, hq, pair, valid⟩ := ((readQ p).mp hp).2
    have hsN := trN p (subQ p hp) s hs
    exact ⟨i, s, q, ((height i).mp hi).1, hsN, trN s hsN q hq, hi, hs, hq, pair, valid⟩
  have nativeQ : Ra_cut_d F N Q := ra_cut_iff_l.mpr fun p => by
    constructor
    · intro hp
      obtain_dep ⟨hpF, _below⟩ := (cutQ p).mp hp
      exact ⟨rows p hpF, hpF⟩
    · rintro ⟨_hpN, hpF⟩
      exact (cutQ p).mpr ⟨hpF, below p hpF⟩
  have eq : P = Q := ra_cut_unique_l Z.1 native nativeQ
  refine ⟨Q, eq, nativeQ, cutQ, passive, ?_, ?_, ?_⟩
  · intro p hp
    rw [eq] at hp
    exact subQ p hp
  · intro p
    rw [eq]
    exact labelsQ p
  · intro p hp
    rw [eq] at hp
    exact witnessesQ p hp

include Z in
/-- 从实际选中的候选 collapse 构造低层拉回图，并识别由源 Jensen 层原生截取
    给出的固定前缀。`Xc` 是候选层，`N` 是其中固定但不同的源低层；结论同时
    给出固定前缀的被动截取、实际图标签读回和低层见证闭包。 -/
theoremₛ js_stack_candidate_collapsed_prefix_identification_l
    {ω κ K L X R Fsrc J O Usys A p T V q b C W i m a D Xc U Pc idx code
      CC TC g Img S Y h inv σ α heights N F η P sourceIdx : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X Fsrc)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R Fsrc J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (candidateLevel : Ja_value_d Pc idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) code X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
      (σ := σ) (α := α) (F := heights))
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
    (hN : M.mem N Xc) (hfixN : Rd_entry_d N N i)
    (hfix : ∀ x, M.mem x N → Rd_entry_d x x i)
    (sourceLevel : Ja_value_d F sourceIdx N) (height : Ra_height_d η N)
    (indexed : Je_seq_indexed_d F)
    (hF : M.mem F N)
    (native : Ra_cut_d F N P) :
    ∃ Rlow Q, Js_stack_candidate_low_graph_d N Y S σ Rlow ∧
      P = Q ∧ Ra_cut_d F N Q ∧
      Je_seq_passive_cut_d F η Q ∧ Je_seq_passive_cut_d F η P ∧
      M.MemberSubset P N ∧
      (∀ p, M.mem p P ↔
        Js_stack_candidate_low_passive_label_d N Y σ Rlow F η p) ∧
      (∀ p, M.mem p P → ∃ i s q,
        M.mem i N ∧ M.mem s N ∧ M.mem q N ∧
        M.mem i η ∧ M.mem s p ∧ M.mem q s ∧
        KPair_d M p i q ∧ Ri_valid_d q) := by
  obtain_dep ⟨Rlow, graph⟩ :=
    js_stack_candidate_low_graph_l Z source family full limit constants
      oidx candidateLevel sourceCode inside hD witness collapse haJ ha space hN hfixN hfix
  obtain_dep ⟨Q, eq, nativeQ, cutQ, passive, sub, labels, witnesses⟩ :=
    js_stack_candidate_low_native_prefix_identification_l Z graph sourceLevel height indexed
      hF native
  exact ⟨Rlow, Q, graph, eq, nativeQ, cutQ, passive, sub, labels, witnesses⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
