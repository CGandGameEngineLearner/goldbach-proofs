import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoveringTerminalComparisonLayer
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFirstCommonLayer

/-! # 从原比较低行排除第一约化的末端集合预鼠 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用反射图的实际共尾截点、原序列的低行，以及首个保留索引的基数界，
    构造第一约化末端对角论证所需的输入。H 的被动谓词作为原终点层内的
    实际截取读出。未发生移动时，大小界直接来自 W。 -/
theoremₛ js_cover_terminal_first_from_comparison_l
    {ω κ K W R S H Y P d j E F G μ ν η lam cut N V U D π ran image lamBar
      A' C c A₀ d₀ B₀ ρ p p' seedSet γ O : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (limκ : M.IsLimitOrdinal κ)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V) (reflect : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N U V D π)
    (atLam : Rd_entry_d lamBar lam π) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran π)
    (cofinal : ∀ x, M.mem x lam → ∃ y, M.mem y ran ∧ M.mem y lam ∧ M.mem x y)
    (imageRows : ∀ y, M.mem y image ↔ ∃ x, M.mem x lamBar ∧ Rd_entry_d x y π)
    (union : M.IsUnionOf cut image)
    (oμ : M.IsOrdinal μ) (levelW : Ja_value_d E μ W) (accW : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (oν : M.IsOrdinal ν) (levelS : Ja_value_d F ν S)
    (oη : M.IsOrdinal η) (levelY : Ja_value_d G η Y) (accY : Ra_acceptable_d (ZF.modelsKP Z) G η)
    (ordS : M.MemberSubset cut S) (ordY : M.MemberSubset cut Y)
    (rowsW : Je_seq_indexed_d E) (rowsS : Je_seq_indexed_d F) (rowsY : Je_seq_indexed_d G)
    (lowS : ∀ i x y q, M.mem i cut → Rd_triple_d q i x y → (M.mem q E ↔ M.mem q F))
    (lowY : ∀ i x y q, M.mem i cut → Rd_triple_d q i x y → (M.mem q E ↔ M.mem q G))
    (first : Y = W ∨ ∃ ell, M.IsLimitOrdinal ell ∧ M.MemberSubset ell W ∧ M.mem ell Y ∧
      (cut = ell ∨ M.mem cut ell) ∧
      (∀ i x y q, M.mem i ell → Rd_triple_d q i x y → (M.mem q E ↔ M.mem q G)) ∧
      ∀ a f, M.mem a ell → M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ell a)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P)
    (hHY : M.mem H Y) (targetTrace : Ra_cut_d G H C) (sourceTrace : Ra_cut_d F S A')
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S A' A₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ H C B₀)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c A₀ d₀ B₀ j sx.1 sy.1)
    (th : M.TransitiveSet H) (cl : Rd_closed_d H)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (std : Ra_p1_d (ZF.modelsKP Z) ω c S ρ p)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d F γ S O)
    (seed : ∀ y, M.mem y seedSet ↔ M.mem y ρ ∨ y = p)
    (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω F S O seedSet S) (low : M.MemberSubset ρ κ)
    (parameter : Rd_entry_d p p' j) : False := by
  have hw := root.omega
  obtain_dep ⟨oLam, κLam, lamW, cardW, _⟩ := js_phalanx_internal_successor_numbering_l Z root next
  have eq := js_cover_terminal_reflection_cut_l Z hw tn tv reflect oLam atLam range cofinal imageRows union
  subst cut
  have limLam : M.IsLimitOrdinal lam := ⟨oLam, ⟨κ, κLam⟩, fun x hx => by
    obtain ⟨y, _, hy, xy⟩ := cofinal x hx
    exact ⟨y, hy, xy⟩⟩
  obtain_dep ⟨τ, B, _, τW, τS, τY, sharedW, sharedS, sharedY, height, _, _, _⟩ :=
    js_cover_terminal_layer_from_rows_l Z root next limLam oμ levelW oν levelS oη levelY
      ordS ordY rowsW rowsS rowsY lowS lowY
  have targetLarge (_ : M.mem τ η) : ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f lam κ := by
    rcases first with same | ⟨ell, limEll, ellW, ellY, order, lowEll, cardEll⟩
    · exact fun f hf => js_phalanx_no_small_injection_l Z root oLam lamW cardW κ κLam f (same ▸ hf)
    · exact js_cover_terminal_no_shrink_at_index_l Z root next limLam oμ levelW oη levelY accY
        limEll ellW ellY order rowsW rowsY lowEll cardEll
  have hCY := (ja_value_closed_l (ZF.models_kpi_l Z) oη levelY).2 H hHY C targetTrace
  have same x (hx : M.mem x S) : M.mem x F ↔ M.mem x A' :=
    ⟨fun h => sourceTrace.2 x hx h, fun h => (sourceTrace.1 x h).2⟩
  exact js_cover_terminal_first_common_layer_l Z root limκ next tn tv reflect atLam range cofinal
    imageRows union oμ levelW accW oν levelS oη levelY accY τW τS τY sharedW sharedS sharedY
    height targetLarge owner theory hHY hCY sx sy map th cl fixed same std og ord seed hull low parameter

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
