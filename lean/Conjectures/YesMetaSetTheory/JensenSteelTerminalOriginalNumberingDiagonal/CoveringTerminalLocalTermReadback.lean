import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.CoveringTerminalNumberingFromBoundedSoundWitness
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormula
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaSigma


/-! # 用同一末端编号完成对角论证 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)

/-- 原比较的末端对角反证读取同一个最小编号。
    传入的四个自由参数均为源的元素，规范有序层与截迹由程序证书给出。 -/
theoremₛ js_cover_terminal_finite_of_local_term_l
    {ω κ K W RW S H B C c d V R j h E Y z P T q D α γ L U v p : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W RW)
    (oa : M.IsOrdinal α) (level : Ja_value_d D α S) (th : M.TransitiveSet H)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (same : ∀ a, M.mem a S → (M.mem a D ↔ M.mem a B))
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (og : M.IsOrdinal γ) (termOrder : Ra_order_value_d D γ S L) (pair : Ra_pairing_d (ZF.modelsKP Z) κ U v)
    (κS : M.mem κ S) (pS : M.mem p S) (uS : M.mem U S) (vS : M.mem v S) (eS : M.mem E S)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) h S κ)
    (least : ∀ a x, Rd_entry_d x a h ↔ M.mem x S ∧
      Rw_fiber_min_d (Ra_term_d (ZF.modelsKP Z) κ D L p U v S) κ E a x)
    (tY : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P)
    (κY : M.mem κ Y) (hHY : M.mem H Y) (cY : M.mem C Y)
    (qW : M.mem q W) (qY : M.mem q Y) (square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ)
    (pairNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ)
    (cover : ∀ A, M.mem A Y → M.MemberSubset A κ → M.mem A W) :
    ∃ A f, M.mem A W ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) A h ∧ M.mem S W ∧ M.mem f W ∧
      (∀ a x, Rd_entry_d a x f ↔ Rd_entry_d x a h) ∧
      ∃ D₀, M.mem D₀ W ∧ M.MemberSubset D₀ κ ∧ ¬ M.mem D₀ S := by
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1) 4 :=
    ⟨Fin.cases ⟨κ,κS⟩ (Fin.cases ⟨p,pS⟩ (Fin.cases ⟨U,uS⟩ (fun _ => ⟨v,vS⟩))),
      fun _ => ⟨κ,κS⟩⟩
  exact js_cover_terminal_finite_of_original_term_witness_l Z root
    (ja_value_trans_l (ZF.models_kpi_l Z) level) th sx sy map fixed og termOrder pair eS number least
    pr_terminal_local_term_m pr_terminal_local_term_closed_l pr_terminal_local_term_sigma_l ρ
    (fun a x ha => pr_terminal_local_term_read_l Z oa level og termOrder sx same ((ρ.push a).push x) ha)
    tY owner theory κY hHY cY qW qY square pairNumber cover

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
