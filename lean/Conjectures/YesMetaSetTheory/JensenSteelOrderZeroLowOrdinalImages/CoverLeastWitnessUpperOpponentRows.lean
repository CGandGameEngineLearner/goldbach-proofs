import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoverLeastWitnessUpperActiveLocality

/-! # Claim 5.4 的原对手列 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ js_cover_opponent_trace_of_common_jensen_l
    {A B τ V θ l : M.Domain}
    (ordinal : M.IsOrdinal τ) (level : Ja_value_d A τ V)
    (height : Ra_height_d θ V) (below : M.MemberSubset θ l)
    (indexedA : Je_seq_indexed_d A) (indexedB : Je_seq_indexed_d B)
    (bounded : M.MemberSubset B V) (first : Js_cover_first_disagreement_d A B l) :
    Ra_cut_d A V B := by
  obtain_dep ⟨_, P, _, _, _, traceA, traceB, _, _⟩ :=
    stacking_shared_passive_prefix_l Z ordinal level height below indexedA indexedB
      (fun i κ H r hi tag => first.below i r κ H hi tag)
  have self : Ra_cut_d B V B := ra_cut_iff_l.mpr fun x =>
    ⟨fun hx => ⟨bounded x hx, hx⟩, And.right⟩
  have same : P = B := ra_cut_unique_l Z.1 traceB self
  exact same ▸ traceA

/-- 在原入腿上传送 Jensen 截段的载体。所属序列的原标记与截段的成员反射
    确定同一对手行的逐点取像。原过渡腿经交换律保持这些标记，极限覆盖把
    末对手的每个成员移到原共尾行上。 -/
theoremₛ js_cover_upper_limit_opponents_of_comparison_cut_rows_l
    {ω a t c₀ s D d X R A B V opponents : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (tree : It_tree_core_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4))
    (hs : M.mem s (v 0)) (limit : M.IsLimitOrdinal s)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (hV : M.mem V X) (terminalCut : Ra_cut_d A V B)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j)
    (legs : ∀ i, M.mem i D → ∃ f, It_map_d (v 3) i s f)
    (rows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) opponents)
    (cuts : ∀ i f, M.mem i D → It_map_d (v 3) i s f → ∃ C B₀ V₀,
      Rd_entry_d i C (v 10) ∧ Rd_entry_d i B₀ opponents ∧
      Rd_entry_d V₀ V f ∧ Ra_cut_d C V₀ B₀)
    (ownerMark : ∀ i f x y, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A)) :
    Js_cover_upper_limit_opponents_d Z s D B opponents v := by
  have stage {i j f : M.Domain} (edge : It_map_d (v 3) i j f) :
      ∃ c Y S, Rd_entry_d i c (v 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S := by
    have hi := (side.tree.order.bound i j (side.tree.map_order i j f edge)).1
    obtain_dep ⟨c, row⟩ := (side.tree.model_domain i).mp hi
    obtain_dep ⟨Y, S, source, _⟩ := side.literal i c row
    exact ⟨c, Y, S, row, source⟩
  have trans {i c Y S : M.Domain} (row : Rd_entry_d i c (v 2))
      (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S) : M.TransitiveSet Y := by
    obtain_dep ⟨_, _, literal, tr⟩ := side.literal i c row
    exact (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) literal.1 model.1).1 ▸ tr
  have rowMark {P i C x : M.Domain} (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P) (row : Rd_entry_d i C P) :
      Js_cover_stage_mark_d P i x ↔ M.mem x C := by
    refine ⟨?_, fun hx => ⟨C, row, hx⟩⟩
    rintro ⟨C', row', hx⟩
    exact fn.2 i C' C row' row ▸ hx
  have incomingMark {i f x y : M.Domain} (hi : M.mem i D)
      (incoming : It_map_d (v 3) i s f) (xy : Rd_entry_d x y f) :
      Js_cover_stage_mark_d opponents i x ↔ M.mem y B := by
    obtain_dep ⟨C, B₀, V₀, ownerRow, opponentRow, image, trace⟩ := cuts i f hi incoming
    obtain_dep ⟨c, Y, S, row, source⟩ := stage incoming
    have leg := tree.diagram.elementary i s f c Y S d X R incoming row top source.1 target.1
    have cutMem := leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z tree.omega source target xy image
    have owner : M.mem x C ↔ M.mem y A := (rowMark (x := x) side.predicates.2.1 ownerRow).symm.trans
      (ownerMark i f x y hi incoming xy)
    exact (rowMark (x := x) rows opponentRow).trans (((ra_cut_iff_l.mp trace) x).trans
      ((and_congr cutMem owner).trans ((ra_cut_iff_l.mp terminalCut) y).symm))
  refine ⟨rows, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain_dep ⟨f, incoming⟩ := legs i hi
    obtain_dep ⟨_, B₀, _, _, opponentRow, _, _⟩ := cuts i f hi incoming
    exact ⟨B₀, opponentRow⟩
  · intro i c Y S B₀ hi row source opponentRow x hx
    obtain_dep ⟨f, incoming⟩ := legs i hi
    obtain_dep ⟨_, B₁, V₀, _, opponentRow', image, trace⟩ := cuts i f hi incoming
    have leg := tree.diagram.elementary i s f c Y S d X R incoming row top source.1 target.1
    have hx' : M.mem x B₁ := rows.2 i B₀ B₁ opponentRow opponentRow' ▸ hx
    exact trans row source V₀ (leg.1.1.input_mem_of_pairMember image) x
      (((ra_cut_iff_l.mp trace) x).mp hx').1
  · intro i j e x y hi hj between xy
    obtain_dep ⟨f, fromI⟩ := legs i hi
    obtain_dep ⟨g, fromJ⟩ := legs j hj
    obtain_dep ⟨c, Y, S, ic, source⟩ := stage fromI
    obtain_dep ⟨b, W, P, jb, next⟩ := stage fromJ
    have middle := tree.diagram.elementary i j e c Y S b W P between ic jb source.1 next.1
    have last := tree.diagram.elementary j s g b W P d X R fromJ jb top next.1 target.1
    obtain_dep ⟨z, _, yz⟩ := last.1.1.2.2 y (middle.1.1.output_mem_of_pairMember xy)
    have xz := tree.diagram.comp i j s e g f between fromJ fromI x y z xy yz
    exact (incomingMark hi fromI xz).trans (incomingMark hj fromJ yz).symm
  · intro y
    refine ⟨?_, fun ⟨i, f, x, hi, incoming, xy, marked⟩ => (incomingMark hi incoming xy).mp marked⟩
    intro hy
    have hyX := trans top target V hV y (((ra_cut_iff_l.mp terminalCut) y).mp hy).1
    obtain_dep ⟨h, hh, hTop, e, fromH, x, xy⟩ := tree.limits s hs limit d X R top target.1.1 y hyX
    obtain_dep ⟨i, hi, _, hiLater⟩ := cofinal h hh
    obtain_dep ⟨f, incoming⟩ := legs i hi
    have hToI : Rd_entry_d h i (v 1) := by
      rcases side.tree.order.chain h i s hTop (side.tree.map_order i s f incoming) with edge | reverse
      · exact edge
      · rcases side.tree.order.forward i h reverse with eq | ih
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h (eq ▸ hiLater)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h ((limit.1.mem hh).transitive i ih h hiLater)).elim
    obtain_dep ⟨g, between⟩ := tree.diagram.map_l Z hToI
    obtain_dep ⟨b, W, P, hb, source⟩ := stage fromH
    obtain_dep ⟨c, Y, S, ic, later⟩ := stage incoming
    have first := tree.diagram.elementary h s e b W P d X R fromH hb top source.1 target.1
    have middle := tree.diagram.elementary h i g b W P c Y S between hb ic source.1 later.1
    have last := tree.diagram.elementary i s f c Y S d X R incoming ic top later.1 target.1
    obtain_dep ⟨z, hz, xz⟩ := middle.1.1.2.2 x (first.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨y', _, zy'⟩ := last.1.1.2.2 z hz
    have eq := first.1.1.1.2 x y' y
      (tree.diagram.comp h i s g f e between incoming fromH x z y' xz zy') xy
    have zy : Rd_entry_d z y f := eq ▸ zy'
    exact ⟨i, f, z, hi, incoming, zy, (incomingMark hi incoming zy).mpr hy⟩

/-- 用原活动操作的索引及两侧首次分歧识别原对手行。共同 Jensen 截段的
    实际像供共尾读回使用。末对手谓词作为共同迹属于末模型，于是原极限
    覆盖把整条对手行送入主动后继所用的原比较档案。 -/
theoremₛ js_cover_upper_comparison_archive_of_original_jensen_rows_l
    {ω a t c₀ s D d X R A B opponents selected τ τ₀ V θ l : M.Domain}
    {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (tree : It_pnice_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 7))
    (hs : M.mem s (v 0)) (limit : M.IsLimitOrdinal s)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j)
    (legs : ∀ i, M.mem i D → ∃ f, It_map_d (v 3) i s f)
    (active : ∀ i, M.mem i D → ∃ μ, Rd_entry_d i μ (v 7))
    (indexed : Steel_indexed_moves_d Z ω (v 2) (v 4) (v 10) selected)
    (ownerBound : ∀ i c C Y S, M.mem i D → Rd_entry_d i c (v 2) →
      Rd_entry_d i C (v 10) → Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S → M.MemberSubset C Y)
    (ownerMark : ∀ i f x y, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A))
    (oldFirst : ∀ i C B₀ m, M.mem i D → Rd_entry_d i C (v 10) → Rd_entry_d i B₀ opponents →
      Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i m →
      Js_cover_first_disagreement_d C B₀ m ∧ Js_cover_single_index_d C m ∧
        Js_cover_single_index_d B₀ m)
    (rows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) opponents)
    (oldJensen : ∀ i f m, M.mem i D → It_map_d (v 3) i s f →
      Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i m → ∃ C B₀ V₀ b θ₀,
        Rd_entry_d i C (v 10) ∧ Rd_entry_d i B₀ opponents ∧ Rd_entry_d V₀ V f ∧
        M.IsOrdinal b ∧ Ja_value_d C b V₀ ∧ Ra_height_d θ₀ V₀ ∧ M.MemberSubset θ₀ m ∧
        Je_seq_indexed_d C ∧ Je_seq_indexed_d B₀ ∧ M.MemberSubset B₀ V₀)
    (ord : M.IsOrdinal τ) (level : Ja_value_d A τ X)
    (earlier : M.mem τ₀ τ) (low : Ja_value_d A τ₀ V)
    (height : Ra_height_d θ V) (below : M.MemberSubset θ l)
    (indexedA : Je_seq_indexed_d A) (indexedB : Je_seq_indexed_d B)
    (bounded : M.MemberSubset B V) (first : Js_cover_first_disagreement_d A B l) :
    Js_cover_upper_limit_opponents_d Z s D B opponents v ∧
      ∃ D', M.MemberSubset D' D ∧ Js_cover_upper_comparison_archive_d Z ω s D' A B opponents selected v := by
  have trace : Ra_cut_d A V B := js_cover_opponent_trace_of_common_jensen_l Z
    (ord.mem earlier) low height below indexedA indexedB bounded first
  have hV := ja_value_mem_l (ZF.models_kpi_l Z) earlier low level
  have hB := (ja_value_closed_l (ZF.models_kpi_l Z) ord level).2 V hV B trace
  have cutRows (i f : M.Domain) (hi : M.mem i D) (incoming : It_map_d (v 3) i s f) :
      ∃ C B₀ V₀, Rd_entry_d i C (v 10) ∧ Rd_entry_d i B₀ opponents ∧
        Rd_entry_d V₀ V f ∧ Ra_cut_d C V₀ B₀ := by
    obtain_dep ⟨μ, length⟩ := active i hi
    obtain_dep ⟨p, κ, F, move, payload⟩ := (tree.levels i μ).mp length
    obtain_dep ⟨m, original⟩ := indexed.total i p κ μ F move payload
    obtain_dep ⟨C, B₀, V₀, b, θ₀, ownerRow, opponentRow, image, ob, stageLevel,
      stageHeight, stageBelow, indexedC, indexedB₀, boundedB₀⟩ := oldJensen i f m hi incoming original
    have stageFirst := (oldFirst i C B₀ m hi ownerRow opponentRow original).1
    have stageTrace := js_cover_opponent_trace_of_common_jensen_l Z ob stageLevel stageHeight
      stageBelow indexedC indexedB₀ boundedB₀ stageFirst
    exact ⟨C, B₀, V₀, ownerRow, opponentRow, image, stageTrace⟩
  have data := js_cover_upper_limit_opponents_of_comparison_cut_rows_l Z side
    tree.tree.toIt_tree_core_d hs limit top target hV trace cofinal legs rows cutRows ownerMark
  exact ⟨data, js_cover_upper_comparison_archive_of_bounded_opponents_l Z side
    tree.tree.toIt_tree_core_d data hs limit top target hB cofinal legs active indexed ownerBound
    ownerMark oldFirst⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
