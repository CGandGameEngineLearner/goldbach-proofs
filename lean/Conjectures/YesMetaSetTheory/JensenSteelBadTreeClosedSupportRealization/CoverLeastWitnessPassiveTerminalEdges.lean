import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoverLeastWitnessPassiveLimitLayer
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessTerminalBranches

/-! # Claim 5.4：terminal 记录到 passive limit 的真实树边

并树的长度是 `δ`，因此 `δ` 本身不是并树的阶段。这里先从实际 terminal
记录读回认证并枝，证明每个旧截点的末节点在枝上，再用加顶树的读回取得新增节点
`δ`。`terminalEdge` 与 `readDrop` 都来自这张加顶树，而不来自序数大小。
最后将所得输入直接送入 Round 62 的 passive-limit 消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对原记录关系分离出的并枝，保留每个成员的实际记录见证。 -/
private theoremₛ Js_cover_branch_source_d.union_readback_l
    {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_branch_source_d Z ω a s F B W u)
    {U : Fin 11 → M.Domain} (un : Js_cover_prefix_union_d F s U) :
    ∃ b, It_branch_d s (U 1) b ∧
      ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β := by
  obtainₛ b, hb := ⟪x ∈ s | ∃ r β, rd_entry0_sat_l(r, β, B) ∧ x ∈ β⟫ using (kp_pair_l (ZF.modelsKP Z))
  have bounded_of {r β : M.Domain} (rβ : Rd_entry_d r β B) {x : M.Domain}
      (hx : M.mem x β) : M.mem x s := by
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    have row := source.family.row_cut_l Z nr code
    exact row.row.bounded x ((source.branch nr code rβ).subset x hx)
  have mem_of {r β : M.Domain} (rβ : Rd_entry_d r β B) {x : M.Domain}
      (hx : M.mem x β) : M.mem x b :=
    (hb x).mpr ⟨bounded_of rβ hx, r, β, rβ, hx⟩
  refine ⟨b, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact ((hb x).mp hx).1
  · intro i j hi hj
    obtain_dep ⟨r, β, rβ, hiβ⟩ := ((hb i).mp hi).2
    obtain_dep ⟨t, γ, tγ, hjγ⟩ := ((hb j).mp hj).2
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    obtain_dep ⟨m, w, mt, cw⟩ := source.records t γ tγ
    have bw := source.branch mt cw tγ
    have cutw := un.restriction mt cw
    have ov := (source.family.row_cut_l Z nr code).row.tree.order.ordinal
    have ow := (source.family.row_cut_l Z mt cw).row.tree.order.ordinal
    have comparable : M.MemberSubset (v 0) (w 0) ∨ M.MemberSubset (w 0) (v 0) := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ov ow with eq | lt | gt
      · exact Or.inl (fun x hx => eq ▸ hx)
      · exact Or.inl (ow.transitive (v 0) lt)
      · exact Or.inr (ov.transitive (w 0) gt)
    rcases comparable with vw | wv
    · have hiγ := source.coherent nr mt code cw rβ tγ vw i hiβ
      rcases bw.chain i j hiγ hjγ with ij | ji
      · exact Or.inl ((cutw.tables.order i j).mp ij).1
      · exact Or.inr ((cutw.tables.order j i).mp ji).1
    · have bv := source.branch nr code rβ
      have hjβ := source.coherent mt nr cw code tγ rβ wv j hjγ
      have cutv := un.restriction nr code
      rcases bv.chain i j hiβ hjβ with ij | ji
      · exact Or.inl ((cutv.tables.order i j).mp ij).1
      · exact Or.inr ((cutv.tables.order j i).mp ji).1
  · intro i j ij hj
    obtain_dep ⟨r, β, rβ, hjβ⟩ := ((hb j).mp hj).2
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    have branch := source.branch nr code rβ
    have cut := un.restriction nr code
    have ijOld := (cut.tables.order i j).mpr ⟨ij, branch.subset j hjβ⟩
    exact mem_of rβ (branch.down i j ijOld hjβ)
  · intro ξ hξ
    obtain_dep ⟨n, r, v, nr, code, ξv⟩ := source.family.covers ξ hξ
    obtain_dep ⟨β, rβ⟩ := source.total n r nr
    obtain_dep ⟨j, hjβ, ξj⟩ := (source.branch nr code rβ).cofinal ξ ξv
    exact ⟨j, mem_of rβ hjβ, ξj⟩
  · intro x
    exact (hb x).trans ⟨And.right, fun ⟨r, β, rβ, hx⟩ => ⟨bounded_of rβ hx, r, β, rβ, hx⟩⟩

/-- 末节点在它自己的分支记录中。该记录由同一截点上的反身树边读回。 -/
private theoremₛ Js_cover_terminal_branch_record_d.tip_in_union_l
    {ω a δ F B W b n r i : M.Domain} {u v : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (readB : ∀ x, M.mem x b ↔ ∃ t β, Rd_entry_d t β B ∧ M.mem x β)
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

/-- 在认证的原并表中构造带成员回读的共尾枝。 -/
theoremₛ Js_cover_terminal_branch_record_d.union_readback_l
    {ω a δ F B W : M.Domain} {u V : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V) :
    ∃ b, It_branch_d δ (V 1) b ∧
      ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β := by
  exact (source.to_branch_source_l Z).union_readback_l Z un

/-- 加顶表的树序读回给出旧截点末节点的入树边，并准确识别旧枝上的下降集。 -/
private theoremₛ Js_cover_terminal_branch_record_d.passive_limit_terminal_inputs_l
    {ω a δ F B W Δ : M.Domain} {u U V : Fin 11 → M.Domain} {b : M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (mergeRead : ∀ i j, Rd_entry_d i j (U 1) ↔
      Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameDrops : U 9 = V 9)
    (oldDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9)) :
    (∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i →
      Rd_entry_d i δ (U 1)) ∧
    (∀ i, M.mem i Δ ↔ M.mem i δ ∧ Rd_entry_d i δ (U 1) ∧ M.mem i (U 9)) := by
  have oldTree := (un.certify_l Z (source.family.to_cover_prefix_family_l Z)).tree
  have oldBound {i : M.Domain} (hi : M.mem i b) : M.mem i δ := by
    obtain_dep ⟨r, β, rβ, hiβ⟩ := (readB i).mp hi
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    exact (source.family.row_cut_l Z nr code).row.bounded i
      ((source.record_branch_l Z nr code rβ).1.subset i hiβ)
  have edge {i : M.Domain} (hi : M.mem i b) : Rd_entry_d i δ (U 1) :=
    (mergeRead i δ).mpr (Or.inr ⟨rfl, Or.inr hi⟩)
  refine ⟨fun nr code last => edge (source.tip_in_union_l Z readB nr code last), ?_⟩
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

/-- 将 terminal 记录、加顶树回读和旧下降集接到 Round 62 的实际
    passive-limit 消费者。交换界、字面模型和规范商条件保持原样。 -/
theoremₛ js_least_witness_passive_limit_terminal_agreement_l
    {ω a δ s F B W κ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (ambient : Js_cover_tree_row_d Z ω a s U)
    (extension : Js_cover_tree_restriction_d u U)
    {V : Fin 11 → M.Domain} {b : M.Domain}
    (un : Js_cover_prefix_union_d F δ V)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (mergeRead : ∀ i j, Rd_entry_d i j (U 1) ↔
      Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameDrops : U 9 = V 9)
    {d Y S h cut Δ : M.Domain}
    (oldDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (hδs : M.mem δ (U 0)) (haδ : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (κLimit : M.IsLimitOrdinal κ) (κW : M.mem κ W) (transW : M.TransitiveSet W)
    (κcut : M.MemberSubset κ cut)
    (cofinal : ∀ ξ, M.mem ξ κ → ∃ n r,
      Rd_entry_d n r F ∧ M.MemberSubset ξ n)
    (thresholdOrdinal : ∀ n r, Rd_entry_d n r F → M.IsOrdinal n)
    (dropSteps : ∀ i, M.mem i (U 9) → ∃ j, M.SuccessorOf i j)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (steps : ∀ i stage, M.mem stage (U 0) → M.mem a stage →
      M.SuccessorOf stage i → It_step_d Z ω (U 1) (U 2) (U 3) (U 4) i stage)
    (limits : ∀ stage, M.mem stage (U 0) → M.mem a stage →
      M.IsLimitOrdinal stage → It_limit_d (U 1) (U 2) (U 3) stage)
    (sources : ∀ i code, Rd_entry_d i code (U 2) → It_source_d Z ω code)
    (first : Js_first_exchange_d (U 1) (U 4) (U 7))
    (exchange : Rd_entry_d h cut (U 7)) (hδ : M.mem h δ) (oCut : M.IsOrdinal cut)
    (row : Rd_entry_d δ d (U 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (transY : M.TransitiveSet Y) :
    Js_least_witness_agrees_d W Y κ ∧
      ∃ Qdom r, Fn0_d Qdom Y r ∧ ∀ ξ, M.mem ξ κ → ∃ i model X R incoming,
        Js_least_witness_limit_leg_d Z ω δ (U 1) (U 2) (U 3) d Y S W ξ
          i model X R incoming ∧ It_project_d r i incoming := by
  obtain_dep ⟨terminalEdge, readDrop⟩ :=
    source.passive_limit_terminal_inputs_l Z un readB mergeRead sameDrops oldDrop
  exact js_least_witness_passive_limit_agreement_l Z source.family ambient extension
    hδs haδ limit κLimit κW transW κcut cofinal thresholdOrdinal terminalEdge
    dropSteps finite readDrop steps limits sources first exchange hδ oCut row target transY

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
