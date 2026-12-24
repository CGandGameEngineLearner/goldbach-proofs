import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullDef
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 同一栈的厚壳交的传递坍塌

在原图中读出其隶属语言选择子图。交集对原图封闭，因而子图的每一个
存在见证仍落在交中。从实际诱导子结构得到传递坍塌与原逆图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 4.30 在一个固定栈上的坍塌。原图包含隶属语言 Skolem 选择的实际行，
    所以不需要另外假设厚壳交具有初等性或其坍塌已经存在。 -/
theoremₛ js_thick_def_collapse_l
    {ω X U T D K c R p C S T₀ D₀ K₀ : M.Domain}
    (hω : M.IsOmega ω) (trans : M.TransitiveSet X) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K) :
    ∃ Q B F j e R', (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U x) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B Q ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e c B X j ∧
      ∀ B' F', M.TransitiveSet B' → Mc_iso_d Q B' F' → (B = B' ∧ F = F') := by
  obtain_dep ⟨Q, definition, closed⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) (T := T) (U := U) graph
  have sub : M.MemberSubset Q X := fun x hx => ((definition x).mp hx).1
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T₀ K₀ Q := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact closed x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨d, V, hull, elementary⟩ := selem_of_skolem_l (kp_pair_l (ZF.modelsKP Z)) Z hω source.1 skolem.codes sub
    (skolem.point_mem_l (kp_pair_l (ZF.modelsKP Z)) Z hω source.1 reduct) (skolem.closed_l (kp_pair_l (ZF.modelsKP Z)) sub reduct)
  obtain_dep ⟨B, F, j, e, R', transB, collapse, inv, entries, target, map⟩ :=
    selem_collapse_l Z hω trans source hull elementary
  exact ⟨Q, B, F, j, e, R', definition, transB, collapse, inv, entries, target, map,
    fun _ _ tr' other => mc_map_unique_l (ZF.models_kpi_l Z) collapse.toMc_map_d other.toMc_map_d transB tr'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
