import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLiminf

/-! # 认证构造的原稳定阶段列

Stacking 2.12 在短超幂的高度下选取共尾的原初段，并为每行记录它在原构造
中稳定出现的阶段。第二行的初段在第一行对应阶段缺席。由这些原表条目直接
排除 liminf 严格延伸短载体，连同其真实扩张子谓词识别极限。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_cofinal_archive_row_l
    {G η θ x : M.Domain} (h : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G η θ) (hx : M.mem x θ) :
    ∃ i y, M.mem i η ∧ M.mem y θ ∧ Rd_entry_d i y G ∧ M.mem x y := by
  obtain_dep ⟨D, values, union⟩ := h.isLimit.2.2
  obtain_dep ⟨y, yD, xy⟩ := (union x).mp hx
  obtain_dep ⟨i, iy⟩ := (values y).mp yD
  have iη := (h.isIncreasing.1.1.2.2 i).mpr ⟨y, iy⟩
  exact ⟨i, y, iη, h.value_mem iη iy, iy, xy⟩

private theoremₛ stacking_successor_in_schedule_l
    (Z : M.Models ZF) {η i : M.Domain} (lim : M.IsLimitOrdinal η) (iη : M.mem i η) :
    ∃ j, M.mem j η ∧ M.SuccessorOf j i := by
  have oi := lim.1.mem iη
  obtain_dep ⟨j, oj, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oi
  obtain_dep ⟨k, kη, ik⟩ := lim.2.2 i iη
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj (lim.1.mem kη) with eq | lt | gt
  · exact ⟨j, eq.symm ▸ kη, next⟩
  · exact ⟨j, lim.1.transitive k kη j lt, next⟩
  · rcases (next k).mp gt with ki | same
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (oi.transitive k ki i ik)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members k i same ▸ ik)).elim

/-- 给定原初段的共尾高度图和与之对应的原稳定阶段图。后一初段在当前所选
    阶段不出现。即使当前原阶段的载体有足够的高度，这项缺席仍可由其不同的
    原谓词或不相容的初段码见证。实际 liminf 恰好是短目标及其原谓词的迹。 -/
theoremₛ stacking_certified_limit_from_schedule_l
    {ξ F θ N E η heights stages : M.Domain}
    (funF : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (target : Ja_value_d E θ N)
    (heightSequence : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) heights η θ)
    (stageSequence : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) stages η ξ)
    (retained : ∀ i b k X A, Rd_entry_d i b heights → Rd_entry_d i k stages →
      Ja_value_d E b X → Ra_cut_d E X A →
      ∀ j, M.mem j ξ → (k = j ∨ M.mem k j) → Ra_archive_prefix_d F j b X A)
    (nextAbsent : ∀ i i' b k X A, M.mem i' η → M.SuccessorOf i' i →
      Rd_entry_d i' b heights → Rd_entry_d i k stages →
      Ja_value_d E b X → Ra_cut_d E X A → ¬ Ra_archive_prefix_d F k b X A) :
    ∃ P, Ra_cut_d E N P ∧ Ra_liminf_d ξ F θ N P := by
  let L := ZF.models_kpi_l Z
  let limθ := heightSequence.isLimitOrdinal
  let limξ := stageSequence.isLimitOrdinal
  obtain_dep ⟨δ, W, P, limit⟩ := ra_liminf_exists_l Z limξ.1 funF
  have lower {β X A} (βθ : M.mem β θ) (hX : Ja_value_d E β X) (cut : Ra_cut_d E X A) :
      M.mem β δ ∧ Ja_value_d P β X ∧ Ra_cut_d P X A := by
    obtain_dep ⟨i, γ, iη, γθ, iγ, βγ⟩ := stacking_cofinal_archive_row_l Z heightSequence βθ
    obtain_dep ⟨k, ik⟩ := (stageSequence.isIncreasing.1.1.2.2 i).mp iη
    obtain_dep ⟨U, hU⟩ := ja_value_exists_l L E γ
    obtain_dep ⟨B, trace⟩ := ra_cut_exists_l (ZF.modelsKP Z) E U
    have compare := ja_value_mono_l L ((limθ.1.mem γθ).transitive β βγ) hX hU
    apply (limit.2.2.1 β X A).mp
    refine ⟨k, stageSequence.value_mem iη ik, fun j jξ kj => ?_⟩
    obtain_dep ⟨p, v, row, tag, ord, below, stage, _, cutU⟩ :=
      retained i γ k U B iγ ik hU trace j jξ kj
    have agree x (xX : M.mem x X) : M.mem x E ↔ M.mem x (v 2) :=
      (((ra_cut_iff_l.mp trace) x).trans (and_iff_right (compare x xX))).symm.trans
        (((ra_cut_iff_l.mp cutU) x).trans (and_iff_right (compare x xX)))
    exact ⟨p, v, row, tag, ord, ord.transitive γ below β βγ, stage,
      ja_value_congr_l L (limθ.1.mem βθ) hX agree,
      ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp cut) x).trans (and_congr_right (agree x))⟩
  have agree x (xN : M.mem x N) : M.mem x E ↔ M.mem x P := by
    obtain_dep ⟨β, βθ, X, hX, xX⟩ := (ja_limit_l L limθ target x).mp xN
    obtain_dep ⟨A, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) E X
    have old := ((ra_cut_iff_l.mp cut) x).trans (and_iff_right xX)
    have current := ((ra_cut_iff_l.mp (lower βθ hX cut).2.2) x).trans (and_iff_right xX)
    exact old.symm.trans current
  have targetP := ja_value_congr_l L limθ.1 target agree
  have heightEq : δ = θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) limit.1 limθ.1 with eq | smaller | larger
    · exact eq
    · obtain_dep ⟨X, hX⟩ := ja_value_exists_l L E δ
      obtain_dep ⟨A, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) E X
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (lower smaller hX cut).1).elim
    · obtain_dep ⟨C, cutC⟩ := ra_cut_exists_l (ZF.modelsKP Z) P N
      obtain_dep ⟨t, tξ, tail⟩ := (limit.2.2.1 θ N C).mpr ⟨larger, targetP, cutC⟩
      obtain_dep ⟨i, k, iη, kξ, ik, tk⟩ := stacking_cofinal_archive_row_l Z stageSequence tξ
      obtain_dep ⟨i', i'η, next⟩ := stacking_successor_in_schedule_l Z
        (stageSequence.length_isLimitOrdinal Z) iη
      obtain_dep ⟨b, i'b⟩ := (heightSequence.isIncreasing.1.1.2.2 i').mp i'η
      have bθ := heightSequence.value_mem i'η i'b
      obtain_dep ⟨X, hX⟩ := ja_value_exists_l L E b
      obtain_dep ⟨A, cutA⟩ := ra_cut_exists_l (ZF.modelsKP Z) E X
      obtain_dep ⟨p, v, row, tag, ord, θv, stage, _, cutStage⟩ := tail k kξ (.inr tk)
      have compare := ja_value_mono_l L (limθ.1.transitive b bθ) hX target
      have marks x (xX : M.mem x X) : M.mem x E ↔ M.mem x (v 2) := by
        have xN := compare x xX
        have move := (((ra_cut_iff_l.mp cutC) x).trans (and_iff_right xN)).symm.trans
          (((ra_cut_iff_l.mp cutStage) x).trans (and_iff_right xN))
        exact (agree x xN).trans move
      apply False.elim
      exact nextAbsent i i' b k X A i'η next i'b ik hX cutA
        ⟨p, v, row, tag, ord, ord.transitive θ θv b bθ, stage,
          ja_value_congr_l L (limθ.1.mem bθ) hX marks,
          ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp cutA) x).trans (and_congr_right (marks x))⟩
  subst δ
  have same := ja_value_unique_l L limit.2.1 targetP
  subst W
  have predicateInside : M.MemberSubset P N := by
    intro x xP
    obtain_dep ⟨β, X, A, stable, xA⟩ := (limit.2.2.2 x).mp xP
    obtain_dep ⟨βθ, hX, cut⟩ := (limit.2.2.1 β X A).mp stable
    exact ja_value_mono_l L (limθ.1.transitive β βθ) hX targetP x (cut.1 x xA).1
  exact ⟨P, ra_cut_iff_l.mpr fun x => ⟨fun xP => ⟨predicateInside x xP,
    (agree x (predicateInside x xP)).mpr xP⟩, fun ⟨xN, xE⟩ => (agree x xN).mp xE⟩, limit⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
