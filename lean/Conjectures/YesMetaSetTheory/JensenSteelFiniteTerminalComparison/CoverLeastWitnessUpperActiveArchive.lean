import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoverLeastWitnessActiveRowCommonOrigin

/-! # Claim 5.4 的上侧原比较与唯一不可达支撑 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

section OriginalComparison

variable (Z : M.Models ZF)

/-- 共尾枝上的原比较记录。对手档案在原入腿下作为集合取像。首次分歧
    按旧所属序列、旧对手序列及原操作的完成索引读取。 -/
structure Js_cover_upper_comparison_archive_d
    (ω s D A B opponents selected : M.Domain) (v : Fin 11 → M.Domain) : Prop where
  cofinal : ∀ i, M.mem i s → ∃ j, M.mem j D ∧ M.mem j s ∧ M.mem i j
  legs : ∀ i, M.mem i D → ∃ f, It_map_d (v 3) i s f
  active : ∀ i, M.mem i D → ∃ μ, Rd_entry_d i μ (v 7)
  indexed : Steel_indexed_moves_d Z ω (v 2) (v 4) (v 10) selected
  owner_bound : ∀ i c C Y R, M.mem i D → Rd_entry_d i c (v 2) →
    Rd_entry_d i C (v 10) → Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y R → M.MemberSubset C Y
  mark : ∀ i f x y, M.mem i D → It_map_d (v 3) i s f → Rd_entry_d x y f →
    (Js_cover_stage_mark_d (v 10) i x ↔ M.mem y A)
  opponent_image : ∀ i f, M.mem i D → It_map_d (v 3) i s f →
    ∃ B₀, Rd_entry_d i B₀ opponents ∧ Rd_entry_d B₀ B f
  first : ∀ i C B₀ m, M.mem i D → Rd_entry_d i C (v 10) → Rd_entry_d i B₀ opponents →
    Steel_indexed_application_d ω (v 2) (v 4) (v 10) selected i m →
    Js_cover_first_disagreement_d C B₀ m ∧ Js_cover_single_index_d C m ∧
      Js_cover_single_index_d B₀ m

private theoremₛ js_cover_upper_completed_row_image_l
    {ω c d Y S X R f r z l κ H : M.Domain}
    (omega : M.IsOmega ω) (ty : M.TransitiveSet Y) (tx : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R)
    (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d Y X f) (image : Rd_entry_d r z f)
    (row : Rd_triple_d r l κ H) :
    ∃ m k G, Rd_triple_d z m k G ∧ Rd_entry_d l m f := by
  obtain_dep ⟨q, inner, outer⟩ := row
  obtain ⟨lY, qY⟩ := outer.mem_l M ty (leg.1.1.input_mem_of_pairMember image)
  obtain ⟨κY, HY⟩ := inner.mem_l M ty qY
  obtain_dep ⟨m, _, lm⟩ := leg.1.1.2.2 l lY
  obtain_dep ⟨q', _, qq⟩ := leg.1.1.2.2 q qY
  obtain_dep ⟨k, _, kk⟩ := leg.1.1.2.2 κ κY
  obtain_dep ⟨G, _, hG⟩ := leg.1.1.2.2 H HY
  exact ⟨m, k, G, ⟨q', (leg.kpair_l Z omega ty tx source target qq kk hG).mp inner,
    (leg.kpair_l Z omega ty tx source target image lm qq).mp outer⟩, lm⟩

/-- 在给定原腿上用两侧的首次分歧识别实际旧选行。旧载荷的支撑取像后
    仍不可达，且落在末临界点与末索引的区间内。 -/
private theoremₛ js_cover_upper_match_of_original_comparison_l
    {ω a t c₀ s D d X R A B opponents selected i f r l κ H ν r₀ l₀ κ₀ H₀ : M.Domain}
    {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (tree : It_pnice_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 7))
    (archive : Js_cover_upper_comparison_archive_d Z ω s D A B opponents selected v)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R) (tx : M.TransitiveSet X)
    (owned : M.mem r A) (tag : Rd_triple_d r l κ H) (ol : M.IsOrdinal l)
    (first : Js_cover_first_disagreement_d A B l)
    (singleA : Js_cover_single_index_d A l) (singleB : Js_cover_single_index_d B l)
    (support_unique : ∀ ξ, Sc_inaccessible_d ω X ξ → M.mem κ ξ →
      (ξ = l ∨ M.mem ξ l) → ξ = ν)
    (iD : M.mem i D) (incoming : It_map_d (v 3) i s f)
    (rowImage : Rd_entry_d r₀ r f) (row₀ : Rd_triple_d r₀ l₀ κ₀ H₀)
    (ll : Rd_entry_d l₀ l f) (kk : Rd_entry_d κ₀ κ f) :
    ∃ μ, Rd_entry_d i r₀ selected ∧ Rd_entry_d i μ (v 7) ∧ Rd_entry_d μ ν f ∧
      M.MemberSubset μ ν := by
  obtain_dep ⟨ρ, support⟩ := archive.active i iD
  obtain_dep ⟨op, k, F₀, move₀, payload₀⟩ := (tree.levels i ρ).mp support
  obtain_dep ⟨m, native⟩ := archive.indexed.total i op k ρ F₀ move₀ payload₀
  have om : M.IsOrdinal m := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ := native
    exact ordinal
  obtain_dep ⟨_, _, c, _, _, _, p, k', μ, F, C, q, G,
    _, _, _, ownerRow, _, _, _, move, payload, active, ownerPred, picked, qC,
    selectedTag, restriction⟩ := native.original_step_l Z tree.tree.toIt_tree_core_d
  obtain_dep ⟨Y, S, source, ty⟩ := side.literal i c ownerRow
  have omega := tree.tree.omega
  have leg := tree.tree.diagram.elementary i s f c Y S d X R incoming ownerRow top source.1 target.1
  obtain_dep ⟨B₀, opponent, opponentsImage⟩ := archive.opponent_image i f iD incoming
  obtain ⟨oldFirst, oldSingle, oldOpponentSingle⟩ := archive.first i C B₀ m iD ownerPred opponent native
  obtain_dep ⟨C₀, pred₀, r₀C₀⟩ := (archive.mark i f r₀ r iD incoming rowImage).mpr owned
  have r₀C : M.mem r₀ C := side.predicates.2.1.2 i C₀ C pred₀ ownerPred ▸ r₀C₀
  have r₀Absent : ¬ M.mem r₀ B₀ := fun h =>
    first.selected_absent_l singleA singleB owned tag
      ((leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target rowImage opponentsImage).mp h)
  have qY := archive.owner_bound i c C Y S iD ownerRow ownerPred source q qC
  obtain_dep ⟨z, _, qz⟩ := leg.1.1.2.2 q qY
  obtain_dep ⟨m', kImage, GImage, imageTag, mm⟩ :=
    js_cover_upper_completed_row_image_l Z omega ty tx source target leg qz selectedTag
  have zA := (archive.mark i f q z iD incoming qz).mp ⟨C, ownerPred, qC⟩
  have sameIndex : m' = l := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (leg.ordinal_l Z omega ty tx source target mm om) ol with
      eq | earlier | later
    · exact eq
    · have zB := (first.below m' z kImage GImage earlier imageTag).mp zA
      exact (oldFirst.selected_absent_l oldSingle oldOpponentSingle qC selectedTag
        ((leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target qz opponentsImage).mpr zB)).elim
    · have earlier := (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target ll mm).mpr later
      exact (r₀Absent ((oldFirst.below l₀ r₀ κ₀ H₀ earlier row₀).mp r₀C)).elim
  have imageRow := singleA z r kImage κ GImage H zA owned (sameIndex ▸ imageTag) tag
  have sameRow := leg.1.2 q r₀ r (imageRow ▸ qz) rowImage
  subst q
  obtain ⟨sameOldIndex, sameCritical, sameGraph⟩ := selectedTag.unique_l row₀
  subst m k' G
  obtain_dep ⟨a₀, Y₀, S₀, owner₀, source₀, _, strength, inaccessible⟩ :=
    tree.exactness i p κ₀ μ F move payload
  have sameOwner := tree.tree.diagram.model_function.2 i a₀ c owner₀ ownerRow
  subst a₀
  obtain ⟨sameCarrier, sameRelation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) source₀.1 source.1
  subst Y₀ S₀
  have locality := active.local_mem_l Z omega ty source payload
  obtain_dep ⟨_, _, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨c, source⟩).mp locality
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff] at pre
  have μY : M.mem μ Y := strength.2.2.1
  have oμ : M.IsOrdinal μ := strength.2.2.2.2.1
  obtain_dep ⟨ν', _, μImage⟩ := leg.1.1.2.2 μ μY
  have hκν' := (leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target kk μImage).mp pre.1.2.2.2.2.1
  have bound : ν' = l ∨ M.mem ν' l := by
    rcases restriction with ⟨eq, _⟩ | ⟨short, _⟩
    · exact Or.inl (leg.1.1.1.2 μ ν' l μImage (eq.symm ▸ ll))
    · exact Or.inr ((leg.member_l (kp_pair_l (ZF.modelsKP Z)) Z omega source target μImage ll).mp short)
  have eq := support_unique ν' (inaccessible.map_l Z omega ty tx source target leg μImage) hκν' bound
  have matched : Rd_entry_d μ ν f := eq ▸ μImage
  exact ⟨μ, picked, (tree.levels i μ).mpr ⟨p, κ₀, F, move, payload⟩, matched,
    leg.ordinal_le_l Z omega ty tx source target matched oμ⟩

/-- 在任意指定的原阶段之后，从真实极限覆盖回读选行。交换到一条更晚
    的原腿后，首次分歧及不可达支撑的唯一性识别同一原操作。 -/
theoremₛ js_cover_upper_active_archive_after_l
    {ω a t c₀ s D d X R A B opponents selected r l κ H ν h : M.Domain}
    {v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (tree : It_pnice_d Z ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 7))
    (archive : Js_cover_upper_comparison_archive_d Z ω s D A B opponents selected v)
    (hs : M.mem s (v 0)) (limit : M.IsLimitOrdinal s) (hh : M.mem h s)
    (top : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X R) (tx : M.TransitiveSet X)
    (inside : M.MemberSubset A X) (owned : M.mem r A) (tag : Rd_triple_d r l κ H)
    (ol : M.IsOrdinal l) (strict : M.mem ν l) (first : Js_cover_first_disagreement_d A B l)
    (singleA : Js_cover_single_index_d A l) (singleB : Js_cover_single_index_d B l)
    (support_unique : ∀ ξ, Sc_inaccessible_d ω X ξ → M.mem κ ξ →
      (ξ = l ∨ M.mem ξ l) → ξ = ν) :
    ∃ i f r₀ μ, M.mem i D ∧ M.mem i s ∧ M.mem h i ∧ It_map_d (v 3) i s f ∧
      Rd_entry_d i r₀ selected ∧ Rd_entry_d i μ (v 7) ∧
      Rd_entry_d r₀ r f ∧ Rd_entry_d μ ν f ∧ M.MemberSubset μ ν := by
  obtainₛ D', late := ⟪j ∈ D | h ∈ j⟫ using (kp_pair_l (ZF.modelsKP Z))
  have later (i : M.Domain) (hi : M.mem i s) :
      ∃ j, M.mem j D' ∧ M.mem j s ∧ M.mem i j := by
    rcases limit.1.compare_eq_l Z.1 hi hh with eq | ih | h_i
    · obtain_dep ⟨j, jD, js, ij⟩ := archive.cofinal i hi
      exact ⟨j, (late j).mpr ⟨jD, eq ▸ ij⟩, js, ij⟩
    · obtain_dep ⟨j, jD, js, hj⟩ := archive.cofinal h hh
      exact ⟨j, (late j).mpr ⟨jD, hj⟩, js, (limit.1.mem js).transitive h hj i ih⟩
    · obtain_dep ⟨j, jD, js, ij⟩ := archive.cofinal i hi
      exact ⟨j, (late j).mpr ⟨jD, (limit.1.mem js).transitive i ij h h_i⟩, js, ij⟩
  have cofinal (i : M.Domain) (hi : M.mem i s) (iTop : Rd_entry_d i s (v 1)) :
      ∃ j, M.mem j D' ∧ M.mem j s ∧ Rd_entry_d i j (v 1) ∧ Rd_entry_d j s (v 1) := by
    obtain_dep ⟨j, jD, js, ij⟩ := later i hi
    obtain_dep ⟨f, hf⟩ := archive.legs j ((late j).mp jD).1
    have jTop := side.tree.map_order j s f hf
    refine ⟨j, jD, js, ?_, jTop⟩
    rcases side.tree.order.chain i j s iTop jTop with forward | backward
    · exact forward
    · rcases side.tree.order.forward j i backward with eq | ji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ ij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem hi).transitive j ji i ij)).elim
  obtain_dep ⟨i, f, r₀, _, l₀, κ₀, H₀, hiD, hi, _, incoming, rowImage, _, row₀, ll, kk, _, _⟩ :=
    js_least_witness_active_row_common_origin_l Z side tree.tree.toIt_tree_core_d hs limit
      cofinal top target tx (inside r owned) tag strict
  obtain ⟨iD, hiLater⟩ := (late i).mp hiD
  obtain_dep ⟨μ, picked, oldSupport, μImage, sub⟩ := js_cover_upper_match_of_original_comparison_l Z
    side tree archive top target tx owned tag ol first singleA singleB support_unique
    iD incoming rowImage row₀ ll kk
  exact ⟨i, f, r₀, μ, iD, hi, hiLater, incoming, picked, oldSupport, rowImage, μImage, sub⟩

/-- 原支撑列在实际并表中给出所选最短前缀，从同一前缀读回原载荷。 -/
private theoremₛ js_cover_upper_support_from_selected_prefix_l
    {ω a t s family W i μ p : M.Domain} {u U v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d Z ω a t v)
    (cuts : Js_least_witness_cut_family_d Z ω a s family W u)
    (union : Js_cover_prefix_union_d family s U) (oldRestriction : Js_cover_tree_restriction_d U v)
    (succ : M.SuccessorOf (v 0) s) (limit : M.IsLimitOrdinal s)
    (support : Rd_entry_d i μ (v 7)) (move : Rd_entry_d i p (v 4)) :
    ∃ n code, ∃ w : Fin 11 → M.Domain,
      Rd_entry_d n code family ∧ Rt_tuple_d w code ∧
      Js_least_witness_cut_d Z ω a s W n u w ∧ Rd_entry_d i μ (w 7) ∧ Rd_entry_d i p (w 4) := by
  obtain_dep ⟨j, hj, step⟩ := (side.tree.nu_domain i).mp ⟨μ, support⟩
  have low : M.mem j s := by
    rcases (succ j).mp hj with earlier | members
    · exact earlier
    · have eq := Z.1.eq_of_same_members j s members
      have atTop : M.SuccessorOf s i := eq ▸ step
      exact (it_successor_not_limit_l Z.1 (limit.1.mem atTop.predecessor_mem) atTop limit).elim
  have before : ∃ j, M.mem j (U 0) ∧ M.SuccessorOf j i :=
    ⟨j, union.length.symm ▸ low, step⟩
  have oldSupport := (oldRestriction.tables.nu i μ).mpr ⟨before, support⟩
  have oldMove := (oldRestriction.tables.move i p).mpr ⟨before, move⟩
  obtain_dep ⟨n, code, w, chosen, coded, short⟩ := (union.entries_l 7).mp oldSupport
  have memberPrefix := union.restriction chosen coded
  have bounded := ((memberPrefix.tables.nu i μ).mp short).1
  exact ⟨n, code, w, chosen, coded, cuts.row_cut_l Z chosen coded, short,
    (memberPrefix.tables.move i p).mpr ⟨bounded, oldMove⟩⟩

end OriginalComparison

section Successor

variable (CM : M.Models ZFC)

/-- 晚到的实际命中支撑严格界住每个旧支撑。用同一旧选行的真实载荷生成
    末序列在给定 Jensen 索引处的正常后继，并保留原入腿和原操作阶段。 -/
theoremₛ js_least_witness_active_top_actual_successor_of_upper_archive_l
    {ω a t c₀ s D k d c X R Y S K K' family W : M.Domain}
    {A B opponents selected r l κ H ν C η : M.Domain} {u U₀ v : Fin 11 → M.Domain}
    (side : Js_cover_tree_row_d (ZFC.models_zf_l CM) ω a t v)
    (tree : It_pnice_d (ZFC.models_zf_l CM) ω c₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 7))
    (archive : Js_cover_upper_comparison_archive_d (ZFC.models_zf_l CM) ω s D A B opponents selected v)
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
    (support_unique : ∀ ξ, Sc_inaccessible_d ω X ξ → M.mem κ ξ →
      (ξ = l ∨ M.mem ξ l) → ξ = ν)
    (hCX : M.mem C X) (commonX : Vr_d X η C)
    (hCY : M.mem C Y) (commonY : Vr_d Y η C)
    (commonLimit : M.IsLimitOrdinal η) (hκC : M.mem κ C) :
    ∃ i f r₀ μ F β U Q' G' E' L' b j p nextSelected,
      M.mem i D ∧ M.mem i s ∧ It_map_d (v 3) i s f ∧
      Rd_entry_d i r₀ selected ∧ Rd_entry_d i μ (v 7) ∧
      Rd_entry_d r₀ r f ∧ Rd_entry_d μ ν f ∧ μ ≠ ν ∧
      (∀ h ρ, Rd_entry_d h ρ (v 7) → M.mem ρ ν) ∧
      (∃ (n code q κ₀ F₀ : M.Domain) (w : Fin 11 → M.Domain),
        Rd_entry_d n code family ∧ Rt_tuple_d w code ∧
        Js_least_witness_cut_d (ZFC.models_zf_l CM) ω a s W n u w ∧
        Rd_entry_d i μ (w 7) ∧ Rd_entry_d i q (w 4) ∧ Rd_entry_d i q (v 4) ∧
        It_payload_d q κ₀ μ F₀) ∧
      M.mem F X ∧ Momega_support_cut_d ω ν H F ∧
      It_pnice_d (ZFC.models_zf_l CM) ω c₀ β U Q' G' E' L' ∧
      It_extension_d (v 0) s k (v 1) (v 2) (v 3) (v 4) β U Q' G' E' ∧
      It_limit_d U Q' G' s ∧ It_pred_d U k (v 0) ∧
      Rd_entry_d s d Q' ∧ Rd_entry_d k c Q' ∧ Rd_entry_d (v 0) b Q' ∧
      It_map_d G' k (v 0) j ∧ Rd_entry_d s p E' ∧ Rd_entry_d s ν L' ∧
      It_payload_d p κ ν F ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ ν F c b j ∧
      It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' s (v 0) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) nextSelected ∧ Rd_entry_d s r nextSelected ∧
      Steel_indexed_application_d ω Q' E' (v 10) nextSelected s l := by
  have after {h : M.Domain} (hh : M.mem h s) :=
    js_cover_upper_active_archive_after_l (ZFC.models_zf_l CM) side tree archive succ.predecessor_mem limit hh
      top topMem owner.source.transitive inside owned tag ol strict first singleA singleB support_unique
  have above (h ρ : M.Domain) (old : Rd_entry_d h ρ (v 7)) : M.mem ρ ν := by
    obtain_dep ⟨p, _, _, move, _⟩ := (tree.levels h ρ).mp old
    obtain_dep ⟨h', hh', tick⟩ := (tree.tree.move_domain h).mp ⟨p, move⟩
    have hs : M.mem h s := by
      rcases (succ h').mp hh' with before | same
      · exact limit.1.transitive h' before h tick.predecessor_mem
      · exact ((ZFC.models_zf_l CM).1.eq_of_same_members h' s same) ▸ tick.predecessor_mem
    obtain_dep ⟨i, _, _, μ, _, _, hi, _, _, current, _, _, sub⟩ := after hs
    exact sub ρ (tree.increasing h i ρ μ old current hi)
  obtain_dep ⟨h, hh⟩ := limit.2.1
  obtain_dep ⟨i, f, r₀, μ, iD, hi, _, incoming, picked, support, rowImage, μImage, _⟩ := after hh
  have moved : μ ≠ ν := fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) ν (eq ▸ above i μ support)
  obtain_dep ⟨q, κ₀, F₀, originalMove, originalPayload⟩ := (tree.levels i μ).mp support
  obtain_dep ⟨n, code, w, chosen, coded, shortest, short, prefixMove⟩ :=
    js_cover_upper_support_from_selected_prefix_l (ZFC.models_zf_l CM) side cuts union oldRestriction succ limit support originalMove
  obtain_dep ⟨F, β, U, Q', G', E', L', b, j, p, nextSelected, ownedF, cut, next, extension,
    coverage, pred, newTop, newParent, nextModel, edge, nextMove, nextLength,
    nextPayload, ultrapower, step, selector, pick, indexed⟩ :=
    js_least_witness_active_top_actual_successor_of_original_leg_l CM tree succ limit top parentRow
      topMem parentMem owner parent predicate owned tag strict archive.indexed picked support
      incoming rowImage μImage hCX commonX hCY commonY commonLimit hκC above
  exact ⟨i, f, r₀, μ, F, β, U, Q', G', E', L', b, j, p, nextSelected,
    iD, hi, incoming, picked, support, rowImage, μImage, moved, above,
    ⟨n, code, q, κ₀, F₀, w, chosen, coded, shortest, short, prefixMove, originalMove, originalPayload⟩,
    ownedF, cut, next, extension,
    coverage, pred, newTop, newParent, nextModel, edge, nextMove, nextLength, nextPayload,
    ultrapower, step, selector, pick, indexed⟩

end Successor

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
