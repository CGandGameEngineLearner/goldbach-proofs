import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxMeasureUltrapowerCover

/-! # 原内部 κ⁺ 所决定的回返测度覆盖

《Measures in Mice》2.10 的覆盖前件。采用 4.8 原返还测度所在模型的
实际内部基数后继。原短源、原测度、商投影和坍塌图沿用同一组对象。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用原内部基数后继供应遗传小集覆盖所需的每一个源内编号。覆盖后的
    `κ` 子集仍由原短超幂的投影及坍塌逐项表示。 -/
theoremₛ js_phalanx_returned_measure_successor_cover_l
    {ω κ ν A α β K N R J X S L Y T H U c G p C Q F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X S)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L Y T)
    (oα : M.IsOrdinal α) (full : Ja_value_d A α N) (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (hβ : M.mem β α) (short : Ja_value_d A β X) (height : Ra_height_d ν X)
    (next : Js_internal_cardinal_successor_d Z N κ ν) (lim : M.IsLimitOrdinal κ)
    (νN : M.mem ν N) (HN : M.mem H N)
    (hereditary : let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, owner.cardinal_mem⟩⟩
      H_d (rt_pair_l owner.transitive ne Z.1 (owner.algebra_l (ZF.modelsKP Z)).pair) ⟨ν, νN⟩ ⟨H, HN⟩)
    (measure : Js_phalanx_normal_measure_d N κ U)
    (raw : Dj_raw_d κ X U S c G p C Q) (collapse : Wc_iso_d C Q Y F) :
    M.MemberSubset H Y ∧ ∀ B, M.mem B N → M.MemberSubset B κ →
      ∃ f q, M.mem f X ∧ Fn0_d κ X f ∧ Rd_entry_d f q p ∧ Rd_entry_d q B F := by
  obtain_dep ⟨oν, κν, _, cardinal, numbering⟩ := js_phalanx_internal_successor_numbering_l Z owner next
  exact js_phalanx_returned_measure_hereditary_l Z owner source target oα full acc
    hβ short height oν κν νN lim cardinal numbering HN hereditary measure raw collapse

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
