import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessPassiveLimitComparisonWF
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimit

/-! # Claim 5.4：passive limit 的策略枝共同锥

从旧 terminal 记录构造并枝，将整张原并树上已认证的复制行和交换方阵
限制到该枝。上方实际锥覆盖原枝的清洁指标时，沿实际复制腿生成原枝的良基商、
传递坍塌与全部入腿。并枝的记录读回和实际末顶成员性都来自旧记录。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从原并树的全复制表构造记录并枝上的实际共同锥。
    上方锥只须覆盖记录并枝的清洁指标。 -/
theoremₛ js_least_witness_passive_limit_common_of_copy_l
    {ω a δ F B W Δ : M.Domain} {u U : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    {B' Q' G' Fcopy d' Y' S' P' : M.Domain}
    (copy : Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy)
    (live : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, Js_phalanx_limit_index_d a b (U 1) (U 9) i → M.mem i B')
    (upperRows : ∀ i, M.mem i B' → ∃ c X R,
      Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (upper : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d' Y' S' P') :
    ∃ b₀ B₀ d Y S P,
      It_branch_d δ (U 1) b₀ ∧
      (∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b₀) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b₀ (U 1) (U 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (U 2) (U 3) d Y S P := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have branchCopy : Js_cover_copy_rows_d Z ω b (U 2) (U 3) Q' G' Fcopy :=
    ⟨copy.function, fun i hi => copy.total i (branch.subset i hi), copy.typed,
      fun i j f hi hj edge => copy.square i j f (branch.subset i hi)
        (branch.subset j hj) edge⟩
  have tips : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b := by
    intro n r i v nr code last
    exact source.tip_mem_of_readback_l Z readB nr code last
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := certified.tree
  rw [un.length] at tree
  obtain_dep ⟨B₀, J, A, p, H, R, q, C, V, d, Y, S, e, r, P, j,
      readIndex, readJ, system, quotient, classes, wf, collapse, bijective,
      target₀, transY, limit₀, cone, readR, readP, targetMap, commute⟩ :=
    js_cover_special_copy_limit_l Z
      (tree := tree) (maps := certified.maps) (limit := limit) (branch := branch)
      (finite := finite) (readDrop := readDrop b branch readB)
      (literal := certified.literal) (copy := branchCopy) (live := live b branch readB)
      (upperRows := upperRows) (target := target) (upper := upper)
  exact ⟨b, B₀, d, Y, S, P, branch, tips, readIndex, target₀, cone⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
