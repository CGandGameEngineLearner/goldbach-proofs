import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoverLeastWitnessUpperActiveArchive

/-! # Claim 5.4 的有界对手序列及其原入腿 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

section OpponentLimit

variable (Z : M.Models ZF)

/-- 原对手列在每个共尾阶段给出一个谓词截面。各截面的成员在所属载体内。
    过渡腿保持成员标记，末对手谓词按原入腿上的标记读取。 -/
structure Js_cover_upper_limit_opponents_d
    (s D B opponents : M.Domain) (v : Fin 11 → M.Domain) : Prop where
  rows : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) opponents
  total : ∀ i, M.mem i D → ∃ B₀, Rd_entry_d i B₀ opponents
  bound : ∀ i c Y S B₀, M.mem i D → Rd_entry_d i c (v 2) → Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S →
    Rd_entry_d i B₀ opponents → M.MemberSubset B₀ Y
  coherent : ∀ i j f x y, M.mem i D → M.mem j D → It_map_d (v 3) i j f → Rd_entry_d x y f →
    (Js_cover_stage_mark_d opponents i x ↔ Js_cover_stage_mark_d opponents j y)
  limit_read : ∀ y, M.mem y B ↔ ∃ i f x, M.mem i D ∧ It_map_d (v 3) i s f ∧
    Rd_entry_d x y f ∧ Js_cover_stage_mark_d opponents i x

private theoremₛ js_cover_upper_source_of_original_leg_l
    {ω a t i j f d X R : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (top : Rd_entry_d j d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (edge : It_map_d (v 3) i j f) :
    ∃ c Y S, Rd_entry_d i c (v 2) ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S ∧ M.TransitiveSet Y ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d Y X f := by
  have ij := side.tree.map_order i j f edge
  obtain_dep ⟨c, ic⟩ := (side.tree.model_domain i).mp (side.tree.order.bound i j ij).1
  obtain_dep ⟨Y, S, source, ty⟩ := side.literal i c ic
  exact ⟨c, Y, S, ic, source, ty, side.maps.typed i j f c Y S d X R edge ic top source.1 target.1⟩

private theoremₛ js_cover_upper_advance_original_value_l
    {ω a t s i j e f g d X R x y : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (between : It_map_d (v 3) i j e) (fromI : It_map_d (v 3) i s f)
    (fromJ : It_map_d (v 3) j s g) (image : Rd_entry_d x y f) :
    ∃ z, Rd_entry_d x z e ∧ Rd_entry_d z y g := by
  obtain_dep ⟨c, Y, S, ic, source, _, first⟩ :=
    js_cover_upper_source_of_original_leg_l Z side top target fromI
  obtain_dep ⟨b, V, P, jb, stage, _, last⟩ :=
    js_cover_upper_source_of_original_leg_l Z side top target fromJ
  have middle := side.maps.typed i j e c Y S b V P between ic jb source.1 stage.1
  obtain_dep ⟨z, hz, xz⟩ := middle.1.1.2.2 x (first.1.1.input_mem_of_pairMember image)
  obtain_dep ⟨w, _, zw⟩ := last.1.1.2.2 z hz
  have same := first.1.1.1.2 x w y
    (side.maps.commute i j s e g f between fromJ fromI x z w xz zw) image
  exact ⟨z, xz, same ▸ zw⟩

/-- 在原极限枝上比较两个代表阶段，经原过渡腿和入腿的单射性，
    把末对手谓词的成员标记反射回指定阶段。 -/
private theoremₛ js_cover_upper_opponent_mark_l
    {ω a t s D d X R B opponents i f x y : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω (v 0) (v 1) (v 2) (v 3))
    (data : Js_cover_upper_limit_opponents_d Z s D B opponents v)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (iD : M.mem i D) (fromI : It_map_d (v 3) i s f) (xy : Rd_entry_d x y f) :
    Js_cover_stage_mark_d opponents i x ↔ M.mem y B := by
  refine ⟨fun hx => (data.limit_read y).mpr ⟨i, f, x, iD, fromI, xy, hx⟩, ?_⟩
  intro hy
  obtain_dep ⟨j, g, w, jD, fromJ, wy, hw⟩ := (data.limit_read y).mp hy
  have iTop := side.tree.map_order i s f fromI
  have jTop := side.tree.map_order j s g fromJ
  rcases side.tree.order.chain i j s iTop jTop with ij | ji
  · obtain_dep ⟨e, between⟩ := diagram.map_l Z ij
    obtain_dep ⟨z, xz, zy⟩ :=
      js_cover_upper_advance_original_value_l Z side top target between fromI fromJ xy
    obtain_dep ⟨_, _, _, _, _, _, last⟩ :=
      js_cover_upper_source_of_original_leg_l Z side top target fromJ
    have same := last.1.2 w z y wy zy
    exact (data.coherent i j e x z iD jD between xz).mpr (same ▸ hw)
  · obtain_dep ⟨e, between⟩ := diagram.map_l Z ji
    obtain_dep ⟨z, wz, zy⟩ :=
      js_cover_upper_advance_original_value_l Z side top target between fromJ fromI wy
    obtain_dep ⟨_, _, _, _, _, _, last⟩ :=
      js_cover_upper_source_of_original_leg_l Z side top target fromI
    have same := last.1.2 z x y zy xy
    exact same ▸ (data.coherent j i e w z jD iD between wz).mp hw

private theoremₛ js_cover_upper_opponent_row_of_set_preimage_l
    {ω a t s D d X R B opponents i f V : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω (v 0) (v 1) (v 2) (v 3))
    (data : Js_cover_upper_limit_opponents_d Z s D B opponents v)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (iD : M.mem i D) (incoming : It_map_d (v 3) i s f) (VB : Rd_entry_d V B f) :
    Rd_entry_d i V opponents := by
  obtain_dep ⟨c, Y, S, ic, source, ty, leg⟩ :=
    js_cover_upper_source_of_original_leg_l Z side top target incoming
  obtain_dep ⟨B₀, old⟩ := data.total i iD
  have stable {x y : M.Domain} (xy : Rd_entry_d x y f) :=
    js_cover_upper_opponent_mark_l Z side diagram data top target iD incoming xy
  have same : V = B₀ := by
    apply Z.1.eq_of_same_members V B₀
    intro x
    constructor
    · intro hx
      have xY := ty V (leg.1.1.input_mem_of_pairMember VB) x hx
      obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x xY
      have yB := (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z side.maps.omega source target xy VB).mp hx
      obtain_dep ⟨P, ip, xp⟩ := (stable xy).mpr yB
      exact data.rows.2 i P B₀ ip old ▸ xp
    · intro hx
      have xY := data.bound i c Y S B₀ iD ic source old x hx
      obtain_dep ⟨y, _, xy⟩ := leg.1.1.2.2 x xY
      have yB := (stable xy).mp ⟨B₀, old, hx⟩
      exact (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z side.maps.omega source target xy VB).mpr yB
  exact same.symm ▸ old

/-- 末对手截面属于实际极限载体时，极限覆盖给出整个集合的一个代表。
    把该代表沿原过渡腿移至每个更晚的阶段。逐点标记和外延性识别原对手列
    在该阶段记录的截面，并给出同一原入腿下的集合像。 -/
private theoremₛ js_cover_upper_bounded_opponent_tail_l
    {ω a t c₀ s D d X R B opponents : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (tree : It_tree_core_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4))
    (data : Js_cover_upper_limit_opponents_d Z s D B opponents v)
    (hs : M.mem s (v 0)) (limit : M.IsLimitOrdinal s)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R) (hB : M.mem B X) :
    ∃ D', M.MemberSubset D' D ∧
      (∀ i, M.mem i s → ∃ j, M.mem j D' ∧ M.mem j s ∧ M.mem i j) ∧
      ∀ i f, M.mem i D' → It_map_d (v 3) i s f →
        ∃ B₀, Rd_entry_d i B₀ opponents ∧ Rd_entry_d B₀ B f := by
  obtain_dep ⟨h, hh, hTop, g, fromH, V, VB⟩ :=
    tree.limits s hs limit d X R top target.1.1 B hB
  obtainₛ D', late := ⟪j ∈ D | h ∈ j⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨D', fun i hi => ((late i).mp hi).1, ?_, ?_⟩
  · intro i hi
    rcases limit.1.compare_eq_l Z.1 hi hh with same | ih | h_i
    · obtain_dep ⟨j, jD, js, ij⟩ := cofinal i hi
      exact ⟨j, (late j).mpr ⟨jD, same ▸ ij⟩, js, ij⟩
    · obtain_dep ⟨j, jD, js, hj⟩ := cofinal h hh
      exact ⟨j, (late j).mpr ⟨jD, hj⟩, js, (limit.1.mem js).transitive h hj i ih⟩
    · obtain_dep ⟨j, jD, js, ij⟩ := cofinal i hi
      exact ⟨j, (late j).mpr ⟨jD, (limit.1.mem js).transitive i ij h h_i⟩, js, ij⟩
  · intro i f hi incoming
    obtain ⟨iD, h_i⟩ := (late i).mp hi
    have iTop := side.tree.map_order i s f incoming
    have hiTree : Rd_entry_d h i (v 1) := by
      rcases side.tree.order.chain h i s hTop iTop with forward | reverse
      · exact forward
      · rcases side.tree.order.forward i h reverse with same | ih
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h (same ▸ h_i)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h ((limit.1.mem hh).transitive i ih h h_i)).elim
    obtain_dep ⟨e, between⟩ := tree.diagram.map_l Z hiTree
    obtain_dep ⟨B₀, _, image⟩ :=
      js_cover_upper_advance_original_value_l Z side top target between fromH incoming VB
    exact ⟨B₀, js_cover_upper_opponent_row_of_set_preimage_l Z side tree.diagram
      data top target iD incoming image, image⟩

/-- 用更晚的原腿补齐第 124 轮比较档案的对手像字段。旧首次分歧仍从同一个
    原对手表和同一个选行列读取。 -/
theoremₛ js_cover_upper_comparison_archive_of_bounded_opponents_l
    {ω a t c₀ s D d X R A B opponents selected : M.Domain} {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (tree : It_tree_core_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4))
    (data : Js_cover_upper_limit_opponents_d Z s D B opponents v)
    (hs : M.mem s (v 0)) (limit : M.IsLimitOrdinal s)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R) (hB : M.mem B X)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j)
    (legs : ∀ i, M.mem i D → ∃ f, It_map_d (v 3) i s f)
    (active : ∀ i, M.mem i D → ∃ μ, Rd_entry_d i μ (v 7))
    (indexed : Steel_indexed_moves_d Z ω (v 2) (v 4) (v 10) selected)
    (ownerBound : ∀ i c C Y S, M.mem i D → Rd_entry_d i c (v 2) →
      Rd_entry_d i C (v 10) → Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S → M.MemberSubset C Y)
    (mark : ∀ i f x y, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A))
    (oldFirst : ∀ i C B₀ m, M.mem i D → Rd_entry_d i C (v 10) → Rd_entry_d i B₀ opponents →
      Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i m →
      Js_cover_first_disagreement_d C B₀ m ∧ Js_cover_single_index_d C m ∧
        Js_cover_single_index_d B₀ m) :
    ∃ D', M.MemberSubset D' D ∧ Js_cover_upper_comparison_archive_d Z ω s D' A B opponents selected v := by
  obtain_dep ⟨D', sub, later, image⟩ :=
    js_cover_upper_bounded_opponent_tail_l Z side tree data hs limit cofinal top target hB
  exact ⟨D', sub, ⟨later,
    fun i hi => legs i (sub i hi),
    fun i hi => active i (sub i hi),
    indexed,
    fun i c C Y S hi => ownerBound i c C Y S (sub i hi),
    fun i f x y hi => mark i f x y (sub i hi),
    image,
    fun i C B₀ m hi => oldFirst i C B₀ m (sub i hi)⟩⟩

include Z in
/-- 原首次分歧以下的实际 Jensen 低层给出共同谓词迹。
    对手截面被该层界住时，它就是这个迹，因而属于所属末模型。 -/
private theoremₛ js_cover_upper_bounded_opponent_mem_l
    {A B l X V b₀ b₁ θ : M.Domain}
    (ordinal : M.IsOrdinal b₀) (level : Ja_value_d A b₀ X)
    (before : M.mem b₁ b₀) (low : Ja_value_d A b₁ V)
    (height : Ra_height_d θ V) (below : M.MemberSubset θ l)
    (indexedA : Je_seq_indexed_d A) (indexedB : Je_seq_indexed_d B)
    (bounded : M.MemberSubset B V)
    (first : Js_cover_first_disagreement_d A B l) : M.mem B X := by
  obtain_dep ⟨_, T, _, _, _, traceA, traceB, _, _⟩ :=
    stacking_shared_passive_prefix_l Z (ordinal.mem before) low height below indexedA indexedB
      (fun i κ H r hi tag => first.below i r κ H hi tag)
  have self : Ra_cut_d B V B := ra_cut_iff_l.mpr fun x =>
    ⟨fun hx => ⟨bounded x hx, hx⟩, And.right⟩
  have same := ra_cut_unique_l Z.1 traceB self
  have hV := ja_value_mem_l (ZF.models_kpi_l Z) before low level
  exact (ja_value_closed_l (ZF.models_kpi_l Z) ordinal level).2 V hV B (same ▸ traceA)

end OpponentLimit

section Successor

variable (CM : M.Models ZFC)

/-- 被动对手的有界截面从所属末 Jensen 层进入原覆盖。所得原比较档案
    交给主动后继构造，并回读该后继所用入腿上的旧对手条目与集合像。 -/
theoremₛ js_least_witness_active_top_actual_successor_of_bounded_opponents_l
    {ω a t c₀ s D k d c X R Y S K K' family W : M.Domain}
    {A B opponents selected r l κ H ν C η V b₀ b₁ θ : M.Domain} {u U₀ v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d (ZFC.models_zf_l CM) ω a t v)
    (tree : It_pnice_d (ZFC.models_zf_l CM) ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 7))
    (data : Js_cover_upper_limit_opponents_d (ZFC.models_zf_l CM) s D B opponents v)
    (cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j)
    (legs : ∀ i, M.mem i D → ∃ f, It_map_d (v 3) i s f)
    (active : ∀ i, M.mem i D → ∃ μ, Rd_entry_d i μ (v 7))
    (indexed : Steel_indexed_moves_d (ZFC.models_zf_l CM) ω (v 2) (v 4) (v 10) selected)
    (ownerBound : ∀ i c P Y S, M.mem i D → Rd_entry_d i c (v 2) →
      Rd_entry_d i P (v 10) → Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c Y S → M.MemberSubset P Y)
    (mark : ∀ i f x y, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d x y f →
      (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A))
    (oldFirst : ∀ i P B₀ m, M.mem i D → Rd_entry_d i P (v 10) → Rd_entry_d i B₀ opponents →
      Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i m →
      Js_cover_first_disagreement_d P B₀ m ∧ Js_cover_single_index_d P m ∧
        Js_cover_single_index_d B₀ m)
    (cuts : Js_least_witness_cut_family_d (ZFC.models_zf_l CM) ω a s family W u)
    (union : Js_cover_prefix_union_d family s U₀) (oldRestriction : Js_cover_tree_restriction_d U₀ v)
    (succ : M.SuccessorOf (v 0) s) (limit : M.IsLimitOrdinal s)
    (top : Rd_entry_d s d (v 2)) (parentRow : Rd_entry_d k c (v 2))
    (topMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R) (parentMem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c Y S)
    (owner : Ic_model_d (ZFC.models_zf_l CM) ω κ K X R) (parent : Ic_model_d (ZFC.models_zf_l CM) ω κ K' Y S)
    (predicate : Rd_entry_d s A (v 10)) (inside : M.MemberSubset A X)
    (owned : M.mem r A) (tag : Rd_triple_d r l κ H) (ol : M.IsOrdinal l) (strict : M.mem ν l)
    (first : Js_cover_first_disagreement_d A B l)
    (singleA : Js_cover_single_index_d A l) (singleB : Js_cover_single_index_d B l)
    (oLevel : M.IsOrdinal b₀) (level : Ja_value_d A b₀ X)
    (before : M.mem b₁ b₀) (low : Ja_value_d A b₁ V)
    (height : Ra_height_d θ V) (below : M.MemberSubset θ l)
    (indexedA : Je_seq_indexed_d A) (indexedB : Je_seq_indexed_d B)
    (bounded : M.MemberSubset B V)
    (supportUnique : ∀ ξ, Sc_inaccessible_d ω X ξ → M.mem κ ξ →
      (ξ = l ∨ M.mem ξ l) → ξ = ν)
    (hCX : M.mem C X) (commonX : Vr_d X η C)
    (hCY : M.mem C Y) (commonY : Vr_d Y η C)
    (commonLimit : M.IsLimitOrdinal η) (hκC : M.mem κ C) :
    ∃ i f r₀ μ F β U Q' G' E' L' b j p nextSelected,
      M.mem i D ∧ M.mem i s ∧ It_map_d (v 3) i s f ∧
      (∃ B₀, Rd_entry_d i B₀ opponents ∧ Rd_entry_d B₀ B f) ∧
      Rd_entry_d i r₀ selected ∧ Rd_entry_d i μ (v 7) ∧
      Rd_entry_d r₀ r f ∧ Rd_entry_d μ ν f ∧ μ ≠ ν ∧
      (∀ h ρ, Rd_entry_d h ρ (v 7) → M.mem ρ ν) ∧
      (∃ (n code q κ₀ F₀ : M.Domain) (w : Fin 11 → M.Domain),
        Rd_entry_d n code family ∧ Rt_tuple_d w code ∧
        Js_least_witness_cut_d (ZFC.models_zf_l CM) ω a s W n u w ∧
        Rd_entry_d i μ (w 7) ∧ Rd_entry_d i q (w 4) ∧ Rd_entry_d i q (v 4) ∧
        It_payload_d q κ₀ μ F₀) ∧
      M.mem F X ∧ Momega_support_cut_d ω ν H F ∧ It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X R κ ν F ∧
      Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν X F ∧ Sc_inaccessible_d ω X ν ∧
      It_pnice_d (ZFC.models_zf_l CM) ω c₀ β U Q' G' E' L' ∧
      It_extension_d (v 0) s k (v 1) (v 2) (v 3) (v 4) β U Q' G' E' ∧
      It_limit_d U Q' G' s ∧ It_pred_d U k (v 0) ∧
      Rd_entry_d s d Q' ∧ Rd_entry_d k c Q' ∧ Rd_entry_d (v 0) b Q' ∧
      It_map_d G' k (v 0) j ∧ Rd_entry_d s p E' ∧ Rd_entry_d s ν L' ∧
      It_payload_d p κ ν F ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν F c b j ∧
      It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' s (v 0) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) nextSelected ∧ Rd_entry_d s r nextSelected ∧
      Steel_indexed_application_d ω Q' E' (v 10) nextSelected s l := by
  have hB := js_cover_upper_bounded_opponent_mem_l (ZFC.models_zf_l CM) oLevel level before low height below
    indexedA indexedB bounded first
  obtain_dep ⟨D', sub, archive⟩ := js_cover_upper_comparison_archive_of_bounded_opponents_l (ZFC.models_zf_l CM)
    side tree.tree.toIt_tree_core_d data succ.predecessor_mem limit top topMem hB
    cofinal legs active indexed ownerBound mark oldFirst
  obtain_dep ⟨i, f, r₀, μ, F, β, U, Q', G', E', L', b, j, p, nextSelected,
    iD', hi, incoming, picked, oldLength, rowImage, lengthImage, moved, above,
    chosen, ownedF, cut, next, extension, cover, pred, top', parent', model', edge,
    newMove, newLength, payload, ultrapower, step, selector, pick, indexedMove⟩ :=
    js_least_witness_active_top_actual_successor_of_upper_archive_l CM side tree archive
      cuts union oldRestriction succ limit top parentRow topMem parentMem owner parent predicate
      inside owned tag ol strict first singleA singleB supportUnique hCX commonX hCY commonY commonLimit hκC
  obtain_dep ⟨_, F', _, cut', locality, strength, inaccessible⟩ :=
    js_least_witness_native_active_short_of_original_leg_l (ZFC.models_zf_l CM) tree top topMem owner.source
      indexed picked oldLength incoming rowImage lengthImage tag strict
  have same : F' = F := cut'.unique_l (ZFC.models_zf_l CM).1 cut
  subst F'
  exact ⟨i, f, r₀, μ, F, β, U, Q', G', E', L', b, j, p, nextSelected,
    sub i iD', hi, incoming, archive.opponent_image i f iD' incoming, picked, oldLength,
    rowImage, lengthImage, moved, above, chosen, ownedF, cut, locality, strength, inaccessible,
    next, extension, cover, pred, top', parent', model', edge, newMove, newLength, payload,
    ultrapower, step, selector, pick, indexedMove⟩

end Successor

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
