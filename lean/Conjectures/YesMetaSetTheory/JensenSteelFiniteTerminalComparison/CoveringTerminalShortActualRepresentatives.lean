import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortBoundedRepresentative
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply

/-! # 原短超幂中同一子集的有界代表

使用原坍塌的满射和原常值箭头，把覆盖段中的实际子集保留为一个有界值域代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (AM : M.Models ZFC)

/-- 同一短超幂的每个覆盖段子集都有以原根相对幂集为值域的实际代表。 -/
theoremₛ js_cover_short_actual_bounded_repr_l
    {ω ν K X R B G J O V₀ A p t V q P Q c d N S e i j μ ν' T U : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R)
    (family : Em_source_d ω ν B X G) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X G)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R G J O V₀ A p t V)
    (limit : Di_limit_d A p t V q P Q)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c P Q) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω c d P N e) (trans : M.TransitiveSet N)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) e P N)
    (constants : Ep_constants_d X q i) (comp : It_comp_d i e j)
    (image : Rd_entry_d ν ν' j) (bound : M.MemberSubset μ ν')
    (hT : M.mem T X) (power : Source_d X ν T)
    (hU : M.mem U N) (sub : M.MemberSubset U μ) :
    ∃ n a D g, M.mem n ω ∧ M.mem a J ∧ Fn0_d n B a ∧ Ep_space_d ν n D ∧
      M.mem g X ∧ Fn0_d D T g ∧ Ep_value_d q e a g U := by
  obtain_dep ⟨E, hE, hEU⟩ := bij.2 U hU
  obtain_dep ⟨n, a, D, f, hn, haJ, ha, space, _, _, repr⟩ :=
    ep_repr_surjective_l (ZFC.models_zf_l AM) family system limit hE
  have value : Ep_value_d q e a f U := ⟨E, repr, hEU⟩
  obtain_dep ⟨k, _, kFn, constant, kValue⟩ :=
    ep_value_constant_l (ZFC.models_zf_l AM) root family system limit constants comp hn haJ ha space root.cardinal_mem image
  obtain_dep ⟨g, y, hg, gFn, gValue, clipped⟩ :=
    js_cover_short_clip_value_l AM root family coherent system limit model target collapse trans
      hT power hn ha space value kValue constant kFn
  have same : y = U := (ZFC.models_zf_l AM).1.eq_of_same_members y U fun x =>
    (clipped x).trans ⟨And.right, fun hx => ⟨bound x (sub x hx), hx⟩⟩
  exact ⟨n, a, D, g, hn, haJ, ha, space, hg, gFn, same ▸ gValue⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
