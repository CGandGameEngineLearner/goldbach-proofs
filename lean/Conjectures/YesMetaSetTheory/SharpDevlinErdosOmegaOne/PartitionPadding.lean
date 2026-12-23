import YesMetaZFC.Model.SetTheory.EM.InitialSegment
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! # 递增元组的初段选取与补长

把齐性集截到指定初始序数长度。补长时保留原函数图的初段，并沿同一
递增枚举读取后续坐标，故也适用于非标准的内部有限长度。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 等势的序数子集有指定初始序数长度的实际递增初段。 -/
theoremₛ mc_partition_trim_l {κ μ H : M.Domain} (oκ : M.IsOrdinal κ)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) (below : M.MemberSubset H κ) (size : M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) μ H) :
    ∃ U E, M.MemberSubset U H ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E μ U ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E μ := by
  obtain_dep ⟨τ, R, rank⟩ := or_subset_rank_l (kp_pair_l (ZF.modelsKP Z)) Z oκ below
  have enough : M.MemberSubset μ τ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) card.1 rank.1 with eq | earlier | later
    · subst τ
      exact fun _ h => h
    · exact rank.1.transitive μ earlier
    · have eq := size.trans Z (kp_pair_l (ZF.modelsKP Z)) (show M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) H τ from ⟨R, rank.2.1⟩)
      exact (card.2 τ later (eq.symm Z (kp_pair_l (ZF.modelsKP Z)))).elim
  obtainₛ F, inverse, rows := ⟪invₛ(R)⟫ via rank.2.1
  have fn := inverse.1.1
  have inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) F τ := by
    refine ⟨⟨⟨rank.1, fn.1, fn.2.1⟩, ?_⟩, ?_⟩
    · intro i _ x ix
      exact oκ.mem (below x (fn.output_mem_of_pairMember ix))
    · intro i _ j _ ij x y ix jy
      obtain_dep ⟨v, _, vy, vi⟩ := (rank.2.2 y j ((rows j y).mp jy) i).mp ij
      exact (rank.2.1.1.2 v x i vi ((rows i x).mp ix)) ▸ vy
  obtain_dep ⟨U, E, _, sub, _, bij, grows⟩ := bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z card.1 enough fn inc
  exact ⟨U, E, sub, bij, grows⟩

/-- 取枚举中高于原有限元组的一个位置。 -/
private theoremₛ mc_partition_tail_index_l {ω μ H e n s : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal μ) (hn : M.mem n ω)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e μ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e μ)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n H) (grows : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n) :
    ∃ β, M.mem β μ ∧ ∀ i x, Rd_entry_d i x s →
      ∃ a, M.mem a β ∧ Rd_entry_d a x e := by
  by_cases existsIndex : ∃ i, M.mem i n
  · obtain_dep ⟨k, _, pred⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hn existsIndex
    obtain_dep ⟨y, hy, ky⟩ := fn.2.2 k pred.predecessor_mem
    obtain_dep ⟨b, bμ, by'⟩ := en.2 y hy
    obtain_dep ⟨β, βμ, bβ⟩ := limit.2.2 b bμ
    refine ⟨β, βμ, ?_⟩
    intro i x ix
    have in' := fn.input_mem_of_pairMember ix
    have xy : x = y ∨ M.mem x y := by
      rcases (pred i).mp in' with ik | same
      · exact Or.inr (grows.2 i in' k pred.predecessor_mem ik x y ix ky)
      · have eq := Z.1.eq_of_same_members i k same
        exact Or.inl (fn.1.2 k x y (eq ▸ ix) ky)
    obtain_dep ⟨a, aμ, ax⟩ := en.2 x (fn.output_mem_of_pairMember ix)
    refine ⟨a, ?_, ax⟩
    rcases limit.1.compare_eq_l Z.1 aμ bμ with eq | before | after
    · exact eq.symm ▸ bβ
    · exact (limit.1.mem βμ).transitive b bβ a before
    · have yx := inc.2 b bμ a aμ after y x by' ax
      exact (xy.elim (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) y (eq ▸ yx))
        (fun lt => KP.mem_irrefl_d (ZF.modelsKP Z) x
          ((grows.1.2 i in' x ix).transitive y yx x lt))).elim
  · obtain ⟨β, βμ⟩ := limit.2.1
    exact ⟨β, βμ, fun i _ ix => (existsIndex ⟨i, fn.input_mem_of_pairMember ix⟩).elim⟩

/-- 每个内部 n 元组扩为指定的内部 m 元组，原图是新图的 n 初段。 -/
theoremₛ mc_partition_pad_l {ω μ H e n m s : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal μ) (hn : M.mem n ω) (hm : M.mem m ω)
    (nm : M.MemberSubset n m) (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e μ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e μ) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n H)
    (grows : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n) :
    ∃ t, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t m H ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t m ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s t n := by
  obtain_dep ⟨β, βμ, above⟩ := mc_partition_tail_index_l Z hw limit hn en inc fn grows
  have om := hw.members_areOrdinals (ZF.modelsKP Z) m hm
  have oβ := limit.1.mem βμ
  have iw (i : M.Domain) (hi : M.mem i m) : M.mem i ω := (hw.isOrdinal (ZF.modelsKP Z)).transitive m hm i hi
  have bound (i a : M.Domain) (hi : M.mem i m) (ha : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) a β i) : M.mem a μ :=
    ZF.oa_finite_bound_l Z (kp_pair_l (ZF.modelsKP Z)) hw limit βμ (iw i hi) ha
  let I₀ := (kp_pair_l (ZF.modelsKP Z))
  obtainₛ t, tf, read := ⟪i ∈ m ↦ x ∈ H |
    rd_entry0_sat_l(i, x, s) ∨ (i ∉ n ∧ ∃ a,
      Formula.satisfies_isOrdinalAddition_iff(a, β, i) ∧ rd_entry0_sat_l(a, x, e))⟫ using I₀
  case total =>
    intro i hi
    by_cases hin : M.mem i n
    · obtain_dep ⟨x, _, row⟩ := fn.2.2 i hin
      exact ⟨x, Or.inl row⟩
    · obtain_dep ⟨a, plus, _⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) β (om.mem hi)
      obtain_dep ⟨x, _, row⟩ := en.1.1.2.2 a (bound i a hi plus)
      exact ⟨x, Or.inr ⟨hin, a, plus, row⟩⟩
  case unique =>
    intro i hi x y hx hy
    rcases hx with ix | ⟨ni, a, ai, ax⟩ <;> rcases hy with iy | ⟨nj, b, bi, by'⟩
    · exact fn.1.2 i x y ix iy
    · exact (nj (fn.input_mem_of_pairMember ix)).elim
    · exact (ni (fn.input_mem_of_pairMember iy)).elim
    · obtain_dep ⟨_, _, same⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) β (om.mem hi)
      have eq := (same a ai).trans (same b bi).symm
      exact en.1.1.1.2 a x y ax (eq.symm ▸ by')
  case bound =>
    intro i x _ hx
    exact hx.elim fn.output_mem_of_pairMember (fun ⟨_, _, _, ax⟩ => en.1.1.output_mem_of_pairMember ax)
  refine ⟨t, tf, ⟨⟨⟨om, tf.1, tf.2.1⟩, ?_⟩, ?_⟩, fn.1.1, ?_⟩
  · intro i _ x ix
    rcases ((read i x).mp ix).2 with old | ⟨_, a, _, ax⟩
    · exact grows.1.2 i (fn.input_mem_of_pairMember old) x old
    · exact inc.1.2 a (en.1.1.input_mem_of_pairMember ax) x ax
  · intro i hi j hj ij x y ix jy
    rcases ((read i x).mp ix).2 with ix' | ⟨ni, a, ai, ax⟩ <;>
      rcases ((read j y).mp jy).2 with jy' | ⟨_, b, bj, by'⟩
    · exact grows.2 i (fn.input_mem_of_pairMember ix') j (fn.input_mem_of_pairMember jy') ij x y ix' jy'
    · obtain_dep ⟨a, aβ, ax⟩ := above i x ix'
      have bμ := bound j b hj bj
      have ab : M.mem a b := (ZF.ordinalAddition_left_eq_or_mem Z (kp_pair_l (ZF.modelsKP Z)) (om.mem hj) bj).elim
        (fun eq => eq ▸ aβ) (fun βb => (limit.1.mem bμ).transitive β βb a aβ)
      exact inc.2 a (en.1.1.input_mem_of_pairMember ax) b bμ ab x y ax by'
    · have jn := fn.input_mem_of_pairMember jy'
      exact (ni ((hw.members_areOrdinals (ZF.modelsKP Z) n hn).transitive j jn i ij)).elim
    · have ab := (ZF.ordinalAddition_values_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) oβ (om.mem hi) (om.mem hj) ai bj).mpr ij
      exact inc.2 a (bound i a hi ai) b (bound j b hj bj) ab x y ax by'
  · intro i x
    constructor
    · intro row
      have hin := fn.input_mem_of_pairMember row
      exact ⟨hin, (read i x).mpr ⟨nm i hin, Or.inl row⟩⟩
    · rintro ⟨hin, row⟩
      exact ((read i x).mp row).2.elim id (fun h => (h.1 hin).elim)

end YesMetaZFC.SetTheory.Internal
