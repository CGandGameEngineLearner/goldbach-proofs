import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_FineStructure_PredicateCoreHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreSoundness

/-! # 实数谓词层的第一度健全性

若逆坍塌逐点固定原谓词的标记，坍塌谓词就是原谓词在核载体上的真实截口。
高度回读因而识别两个结构。由标准参数最小性把核原像固定，再由 Skolem
壳闭性证明逆图处处为恒等。实数谓词的标记全在第一投影下，自动满足条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ same_structure_p1_fixed_l (Z : M.Models ZF)
    {ω A α c C R ρ p H j b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H C A j b) : Rd_entry_d p p j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨fin, ord, W, no, _, a, n, F, r, i, iw, e, ew, he, ha, spec⟩ := hp.2.1
  obtain_dep ⟨u, d, S, hS, up, fu, ou, le, read⟩ := h.parameter_preimage_l Z hw oa hC hs hp.1 fin ord
  rcases le with rfl | lt
  · exact up
  obtain ⟨dc, sr⟩ := spred_unique_l I Z.1 hS hs
  subst d
  subst S
  have emp := Structure.IsSequenceOfLength.empty I he
  have fn : M.IsSetFunctionFromTo I e e ρ := ⟨emp.2.1, emp.2.2, fun x hx => (he x hx).elim⟩
  have q : Ra_p1_candidate_d k ω c C ρ u :=
    ⟨fu, ou, W, no, h.range.1.1.input_mem_of_pairMember up, a, n, F, r, i, iw, e, ew, he, ha,
      fun x => (spec x).trans (and_congr_right fun xr => (read xr ha iw ew fn).symm)⟩
  rcases hp.2.2 u q with eq | gt
  · exact eq.symm ▸ up
  · exact (lt.asymm_l k ord gt).elim

/-- 核的逆坍塌固定每个谓词标记时，原层的第一标准参数和整个 Skolem 壳都被固定。 -/
theoremₛ Ra_c1_d.sound_of_fixed_mark_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (marks : ∀ x, M.mem x A → Rd_entry_d x x j) :
    b = α ∧ B = C ∧ D = A ∧ Rd_entry_d p p j ∧ H = C ∧
      (∀ x, M.mem x C → Rd_entry_d x x j) := by
  have de : D = A := by
    obtain_dep ⟨F, _, inv, pred⟩ := h.collapse
    refine Z.1.eq_of_same_members D A fun y => (pred y).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx, xy⟩
      have e := h.range.1.2 y x x ((inv x y).mpr xy) (marks x hx)
      exact e.symm ▸ hx
    · intro hy
      exact ⟨y, hy, (inv y y).mp (marks y hy)⟩
  have trace : Ra_cut_d A B D := ra_cut_iff_l.mpr fun x => ⟨fun dx => by
    have ax : M.mem x A := de ▸ dx
    exact ⟨h.range.1.1.input_mem_of_pairMember (marks x ax), ax⟩,
    fun ⟨_, ax⟩ => de.symm ▸ ax⟩
  obtain ⟨be, bc⟩ := h.height_of_trace_l Z hw oa hC hs hp trace
  subst B
  subst D
  have pp := same_structure_p1_fixed_l Z hw oa hC hs hp h
  exact ⟨be, rfl, rfl, pp, h.self_sound_l Z hw oa hC hs hp.1 pp⟩

/-- 对实数标记的非空谓词 Jensen 层构造实际第一核，并取得恒等逆坍塌。 -/
theoremₛ ja_real_predicate_sound_l (Z : M.Models ZF) {ω A α c C R}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (mark : M.MemberSubset A ω) :
    ∃ ρ p j, Ra_p1_d (ZF.modelsKP Z) ω c C ρ p ∧
      Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p C C A j α ∧ Rd_entry_d p p j ∧
      (∀ x, M.mem x C → Rd_entry_d x x j) := by
  obtain_dep ⟨ρ, p, hp, sub⟩ := ja_p1_exists_l Z hw oa hC hs (fun _ _ => Iff.rfl)
  obtain_dep ⟨H, B, D, j, b, h⟩ := hp.core_l Z hw oa hC hs sub
  have fixed x (hx : M.mem x A) := h.fixed x (ja_pr1_omega_l Z hw oa hC hp.1 x (mark x hx))
  obtain ⟨rfl, rfl, rfl, pp, rfl, fix⟩ := h.sound_of_fixed_mark_l Z hw oa hC hs hp fixed
  exact ⟨ρ, p, j, hp, h, pp, fix⟩

end YesMetaZFC.SetTheory.InnerModel
