import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveStrategyLegProduction
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveActualMerge
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveLimitComparisonWF

/-! The passive-limit core receives the true top column of the merged
strategy row. Every terminal tip enters that column through the recorded
branch, and the full core initialSegment restriction supplies the original map. -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u

/-- 从实际策略前缀与核心前缀生产被动极限的共同锥。

    `compat` 是策略行在 `γ = δ + 1` 处对核心行的逐列限制。它的 `order`
    与 `model` 字段分别消除第 106 轮的 `readTopOrder`、`readModels` 输入；
    本定理内部的策略边生产同时消除 `strategyEdges` 输入。结论与第 105 轮
    消费者一致，但极限锥和全部入腿都由真实核心的极限前缀定理构造。 -/
theoremₛ js_least_witness_passive_limit_common_cone_of_prefix_readback_l
    {M : Structure.{u}} (zmodel : M.Models ZF)
    {ω c₀ a δ F B W β γ T Q G E A K N L D : M.Domain}
    {u V U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d zmodel ω a δ F B W u)
    (union : Js_cover_prefix_union_d F δ V)
    (strategy : Js_cover_tree_row_d zmodel ω a (U 0) U)
    (extension : Js_cover_tree_restriction_d u U)
    (core : It_tree_core_d zmodel ω c₀ β T Q G E)
    (heightMem : M.mem δ β)
    (nextHeight : M.SuccessorOf γ δ)
    (limit : M.IsLimitOrdinal δ)
    {branch : M.Domain}
    (readBranch : ∀ i, M.mem i branch ↔ ∃ r b, Rd_entry_d r b B ∧ M.mem i b)
    (readMerge : ∀ i j, Rd_entry_d i j (U 1) ↔
      Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i branch))
    (compat : Js_phalanx_restriction_d γ T Q G E A K N L D
      (U 1) (U 2) (U 3) (U 4) (U 5) (U 6) (U 7) (U 8) (U 9)) :
    ∃ U₀ Q₀ G₀ E₀ B c X R P,
      It_tree_core_d zmodel ω c₀ δ U₀ Q₀ G₀ E₀ ∧
      It_branch_d δ U₀ B ∧
      It_cone_d (kp_pair_l (ZF.modelsKP zmodel)) ω B Q₀ G₀ c X R P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G i δ f) ∧
      (Wf_rel_d X R →
        It_wf_branch_d zmodel ω δ U₀ Q₀ G₀ B) ∧
      ∀ {n r : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r →
        ∃ i d Y S,
          M.SuccessorOf (v 0) i ∧ Rd_entry_d i d (v 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP zmodel)) d Y S ∧
          M.mem i B ∧ ∃ p, Rd_entry_d i p P ∧
            Smap_d (kp_pair_l (ZF.modelsKP zmodel)) ω d c Y X p := by
  have family := source.family.to_cover_prefix_family_l zmodel
  have oldRestrict {n r : M.Domain} {v : Fin 11 → M.Domain}
      (nr : Rd_entry_d n r F) (code : Rt_tuple_d v r) :
      Js_cover_tree_restriction_d v u :=
    (source.family.row_cut_l zmodel nr code).restriction
  obtain_dep ⟨_, sameAmbient⟩ :=
    family.actual_union_ambient_l zmodel union source.family.ambient oldRestrict
  have ambientHeight : u 0 = δ := by
    rw [← sameAmbient]
    exact union.length
  have heightOrdinal : M.IsOrdinal γ :=
    KP.successor_isOrdinal (ZF.modelsKP zmodel) limit.1 nextHeight
  have insideNext (i : M.Domain) (hi : M.mem i δ) : M.mem i γ := by
    exact heightOrdinal.transitive δ nextHeight.predecessor_mem i hi
  have readModels (i c : M.Domain) (hi : M.mem i δ) :
      Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2) := by
    have hiu : M.mem i (u 0) := by
      rw [ambientHeight]
      exact hi
    have hiγ := insideNext i hi
    have throughStrategy : Rd_entry_d i c (u 2) ↔ Rd_entry_d i c (U 2) :=
      (extension.tables.model i c).trans (and_iff_right hiu)
    have throughCore : Rd_entry_d i c (u 2) ↔ Rd_entry_d i c Q :=
      throughStrategy.trans ((compat.model i c).trans (and_iff_right hiγ))
    rw [sameAmbient]
    exact throughCore.symm
  have readTopOrder (i : M.Domain) (hi : Rd_entry_d i δ (U 1)) :
      Rd_entry_d i δ T :=
    ((compat.order i δ).mp hi).1
  have prefixStrategyLegs : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r →
      M.SuccessorOf (v 0) i → ∃ f, It_map_d G i δ f := by
    intro n r v i nr code last
    have hit := source.tip_mem_of_readback_l zmodel readBranch nr code last
    have edge : Rd_entry_d i δ (U 1) := (readMerge i δ).mpr (Or.inr ⟨rfl, Or.inr hit⟩)
    exact core.diagram.map_l zmodel (readTopOrder i edge)
  exact js_least_witness_passive_limit_common_cone_of_actual_prefix_legs_l
    zmodel source union core heightMem limit readModels prefixStrategyLegs

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
