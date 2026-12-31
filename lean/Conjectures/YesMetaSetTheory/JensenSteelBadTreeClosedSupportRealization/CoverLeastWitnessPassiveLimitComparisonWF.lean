import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessPassiveLimitSource
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitFactor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.SystemSyntax
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CofinalQuotient

/-! # Claim 5.4：passive limit 的共同商与良基性

terminal 记录给出并树上的实际共尾枝，并保留每条成员的原记录见证。若策略枝经过
每个原前缀的实际末顶，则两条枝沿同一个末顶比较：链条件与 `order.forward` 排除
反向严格边，向下闭包随后给出双向包含。因此策略枝就是记录并枝。

若策略在这张并树上给出一个实际共同锥，就从同一原树、同一模型行和同一入腿
构造规范商，再把该商初等映入共同目标。目标的实际隶属模型由背景正则性良基，
因此良基性沿真实比较图拉回。最后把所得良基性送入原有的 actual-merge
passive-limit 消费者。

这里不假定极限商良基，也不另取一条独立分支：共同锥证书保留策略枝经过相同实际
末顶的具体输入，再由此识别为 terminal 记录的并枝。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/- 实际末顶属于任何带有原记录读回的枝。证明仿照
   `PassiveTerminalEdges` 的 `tip_in_union_l`，但不依赖该私有声明。 -/
theoremₛ Js_cover_terminal_branch_record_d.tip_mem_of_readback_l
    {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a s F B W u)
    {b : M.Domain}
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    {n r i : M.Domain} {v : Fin 11 → M.Domain}
    (nr : Rd_entry_d n r F) (code : Rt_tuple_d v r)
    (last : M.SuccessorOf (v 0) i) : M.mem i b := by
  obtain_dep ⟨β, rβ⟩ := source.total n r nr
  obtain_dep ⟨j, lastJ, spec⟩ := source.terminal nr code rβ
  have cut := source.family.row_cut_l Z nr code
  have same := Structure.SuccessorOf.predecessor_eq Z.1
    (cut.row.tree.order.ordinal.mem last.predecessor_mem) last lastJ
  subst j
  have refl := cut.row.tree.order.refl i last.predecessor_mem
  have oldEdge := ((cut.restriction.tables.order i i).mp refl).1
  exact (readB i).mpr ⟨r, β, rβ, (spec i).mpr
    ⟨cut.row.bounded i last.predecessor_mem, oldEdge⟩⟩

/- 经过相同实际末顶的策略枝等于记录并枝。两个方向分别使用策略枝与记录枝的
   链条件，再用 `order.forward` 排除经过同一末顶的反向严格边。 -/
theoremₛ Js_cover_terminal_branch_record_d.branch_eq_union_of_tips_l
    {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a s F B W u)
    {U : Fin 11 → M.Domain} (un : Js_cover_prefix_union_d F s U)
    {b c : M.Domain}
    (branch : It_branch_d s (U 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (hc : It_branch_d s (U 1) c)
    (tips : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i c) :
    c = b := by
  have tree := (un.certify_l Z (source.family.to_cover_prefix_family_l Z)).tree
  rw [un.length] at tree
  have edge_to_tip {d x i : M.Domain} (hd : It_branch_d s (U 1) d)
      (hx : M.mem x d) (hi : M.mem i d) {v : Fin 11 → M.Domain}
      (hxv : M.mem x (v 0)) (top : Js_cover_terminal_top_d v i) :
      Rd_entry_d x i (U 1) := by
    rcases hd.chain x i hx hi with xi | ix
    · exact xi
    · rcases tree.order.forward i x ix with eq | hix
      · subst i
        exact tree.order.refl x (hd.subset x hx)
      · rcases top.2 x hxv with eq | hxi
        · subst i
          exact (KP.mem_irrefl_d (ZF.modelsKP Z) x hix).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) x
            ((tree.order.ordinal.mem (hd.subset x hx)).transitive i hix x hxi)).elim
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro hx
    have hxs := hc.subset x hx
    obtain_dep ⟨n, r, v, nr, code, hxv⟩ := source.family.covers x hxs
    obtain_dep ⟨β, rβ⟩ := source.total n r nr
    obtain_dep ⟨i, last, _⟩ := source.terminal nr code rβ
    have top := js_cover_terminal_top_of_last_l Z.1 last
    have hiB := source.tip_mem_of_readback_l Z readB nr code last
    have hiC := tips nr code last
    exact branch.down x i (edge_to_tip hc hx hiC hxv top) hiB
  · intro hx
    have hxs := branch.subset x hx
    obtain_dep ⟨n, r, v, nr, code, hxv⟩ := source.family.covers x hxs
    obtain_dep ⟨β, rβ⟩ := source.total n r nr
    obtain_dep ⟨i, last, _⟩ := source.terminal nr code rβ
    have top := js_cover_terminal_top_of_last_l Z.1 last
    have hiB := source.tip_mem_of_readback_l Z readB nr code last
    have hiC := tips nr code last
    exact hc.down x i (edge_to_tip branch hx hiB hxv top) hiC

/-- 同一清洁枝上的实际共同锥给出该枝任意规范极限的比较良基性。 -/
theoremₛ js_phalanx_limit_comparison_wf_of_cone_l
    {ω a s T Q G E Applied Degree N L D b Δ B J d Y S P : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (readB : ∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i)
    (readJ : ∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P)
    {A p H R q C V : M.Domain}
    (system : It_system_d B J Q G A p H R)
    (quotient : Di_limit_d A p H R q C V) : Wf_rel_d C V := by
  obtain_dep ⟨B₀, J₀, readB₀, order, readJ₀, cofinal, available⟩ :=
    js_phalanx_clean_branch_l Z tree maps limit branch finite readDrop
  have sameB : B₀ = B := Z.1.eq_of_same_members B₀ B fun i =>
    (readB₀ i).trans (readB i).symm
  subst B₀
  have sameEdges i j : Rd_entry_d i j J ↔ Rd_entry_d i j J₀ :=
    (readJ i j).trans (readJ₀ i j).symm
  have orderJ : Di_order_d B J :=
    ⟨fun i hi => (sameEdges i i).mpr (order.refl i hi),
      fun i j k ij jk => (sameEdges i k).mpr
        (order.trans i j k ((sameEdges i j).mp ij) ((sameEdges j k).mp jk)),
      fun i j ij => order.bound i j ((sameEdges i j).mp ij),
      fun i j hi hj => by
        obtain_dep ⟨k, hk, ik, jk⟩ := order.directed i j hi hj
        exact ⟨k, hk, (sameEdges i k).mpr ik, (sameEdges j k).mpr jk⟩⟩
  obtain_dep ⟨A₀, p₀, H₀, R₀, canonical, elementary⟩ :=
    js_phalanx_clean_labelled_system_l Z tree maps literal orderJ readJ
      (fun i j ij => available i j ((sameEdges i j).mp ij))
  have inside i (hi : M.mem i B) : M.mem i s :=
    branch.subset i ((readB i).mp hi).1
  have rows i (hi : M.mem i B) : ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (inside i hi)
    obtain_dep ⟨X, R, model, _⟩ := literal i c ic
    exact ⟨c, X, R, ic, model.1⟩
  obtain_dep ⟨i, hi, _⟩ := cofinal a tree.last_root
  obtain_dep ⟨c₀, ic₀⟩ := (tree.model_domain i).mp (inside i hi)
  obtain_dep ⟨X₀, S₀, model₀, _⟩ := literal i c₀ ic₀
  obtain_dep ⟨x₀, hx₀⟩ := model₀.1.2.1
  obtain_dep ⟨u₀, pair₀⟩ := (kp_pair_l (ZF.modelsKP Z)).total i x₀
  have hu₀ := (canonical.tags.nodes u₀).mpr
    ⟨i, x₀, hi, pair₀, c₀, X₀, S₀, ic₀, model₀.1.1, hx₀⟩
  obtain_dep ⟨code₀, q₀, C₀, V₀, quotient₀, quotientModel⟩ :=
    di_model_exists_l Z canonical.system ⟨u₀, hu₀⟩
  obtain_dep ⟨modelRange, family⟩ := it_model_family_l (ZF.modelsKP Z) tree.models tree.model_domain
  obtain_dep ⟨e, mapE, _⟩ := js_cover_labelled_factor_l Z maps.omega family rows
    canonical elementary quotient₀ quotientModel cone.toIt_embedding_d
  have targetWF := (it_wf_mem_l (ZF.modelsKP Z) target).read_l (kp_pair_l (ZF.modelsKP Z)) target.1
  have canonicalWF : Wf_rel_d C₀ V₀ :=
    wf_of_map_l Z targetWF (fn0_of_function_l (ZF.modelsKP Z) mapE.1.1)
      (fun _ _ _ _ rel uu vv =>
        (mapE.relation_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega quotientModel target.1 uu vv).mp rel)
  obtain_dep ⟨sameA, sameP, sameH, sameR⟩ := system.same_l (ZF.modelsKP Z) canonical
  subst A
  subst p
  have sameEq x y : Di_eq_d H x y ↔ Di_eq_d H₀ x y :=
    exists_congr fun z => and_congr (sameH x z) (sameH y z)
  have sameRel x y : Di_rel_d p₀ H R x y ↔ Di_rel_d p₀ H₀ R₀ x y := by
    constructor
    · rintro ⟨i, u, v, ui, vi, xu, yv, uv⟩
      exact ⟨i, u, v, ui, vi, (sameH x u).mp xu, (sameH y v).mp yv, (sameR u v).mp uv⟩
    · rintro ⟨i, u, v, ui, vi, xu, yv, uv⟩
      exact ⟨i, u, v, ui, vi, (sameH x u).mpr xu, (sameH y v).mpr yv, (sameR u v).mpr uv⟩
  have quotient₀' : Di_limit_d A₀ p₀ H R q₀ C₀ V₀ := by
    refine ⟨quotient₀.projection, quotient₀.range, ?_, ?_, quotient₀.bounded, quotient₀.graph⟩
    · intro x y B D hx hy
      exact (quotient₀.kernel x y B D hx hy).trans (sameEq x y).symm
    · intro x y B D hx hy
      exact (quotient₀.relation x y B D hx hy).trans (sameRel x y).symm
  obtain_dep ⟨graph, bijective, _, atom, _⟩ := di_compare_limits_l Z quotient quotient₀'
  exact wf_of_map_l Z canonicalWF (fn0_of_function_l (ZF.modelsKP Z) bijective.1.1)
    (fun _ _ _ _ rel uu vv => (atom _ _ _ _ uu vv).mp rel)

/-- 从策略在 terminal 并枝上给出的实际共同锥，导出 actual-merge 消费者所需的
    逐图良基性。共同锥的分支由共享的实际末顶识别为记录并枝。 -/
theoremₛ js_least_witness_passive_limit_comparison_wf_l
    {ω a δ F B W Δ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (common : ∃ b₀ B₀ d Y S P,
      It_branch_d δ (U 1) b₀ ∧
      (∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b₀) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b₀ (U 1) (U 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (U 2) (U 3) d Y S P) :
    ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ B J X p H R q C W,
        (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (U 1) (U 9) i) →
        (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (U 1)) →
        It_system_d B J (U 2) (U 3) X p H R → Di_limit_d X p H R q C W →
        Di_classes_d X H q → Wf_rel_d C W := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := certified.tree
  have maps := certified.maps
  have literal := certified.literal
  rw [un.length] at tree
  intro b' branch' readB' B J X p H R q C W readIndex readJ system quotient classes
  have tips' : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b' := by
    intro n r i v nr code last
    exact source.tip_mem_of_readback_l Z readB' nr code last
  have sameBranch : b' = b :=
    source.branch_eq_union_of_tips_l Z un branch readB branch' tips'
  subst b'
  obtain_dep ⟨b₀, B₀, d, Y, S, P, branch₀, tips₀, readIndex₀, target, cone⟩ := common
  have sameBranch₀ : b₀ = b :=
    source.branch_eq_union_of_tips_l Z un branch readB branch₀ tips₀
  subst b₀
  have sameB₀ : B₀ = B := Z.1.eq_of_same_members B₀ B fun i =>
    (readIndex₀ i).trans (readIndex i).symm
  subst B₀
  exact js_phalanx_limit_comparison_wf_of_cone_l Z tree maps limit branch finite
    (readDrop b branch readB) literal readIndex readJ target cone
    system quotient

/-- 实际共同锥填充 passive-limit 良基前提后的完整 actual-merge 消费者。
    输出保持原 `from_real_leg_l` 的全部实际行、入腿与协议。 -/
theoremₛ js_least_witness_passive_limit_actual_merge_agreement_from_real_leg_and_common_l
    {ω a δ F B W κ Ebar τ V h cut Δ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (k : M.Domain)
    (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (common : ∃ b₀ B₀ d Y S P,
      It_branch_d δ (U 1) b₀ ∧
      (∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b₀) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b₀ (U 1) (U 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (U 2) (U 3) d Y S P)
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
  exact js_least_witness_passive_limit_actual_merge_agreement_from_real_leg_l Z
    (source := source) (un := un) (k := k) (limit := limit) (finite := finite)
    (readDrop := readDrop)
    (wellFounded := js_least_witness_passive_limit_comparison_wf_l Z
      (source := source) (un := un) (limit := limit) (finite := finite)
      (readDrop := readDrop) (common := common))
    (oldCoherent := oldCoherent) (oτ := oτ) (reflected := reflected) (anchors := anchors)
    (κLimit := κLimit) (κW := κW) (transW := transW) (κcut := κcut)
    (cofinal := cofinal) (thresholdOrdinal := thresholdOrdinal)
    (dropSteps := dropSteps) (steps := steps) (limits := limits)
    (sources := sources) (first := first) (exchange := exchange)
    (hδ := hδ) (oCut := oCut)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
