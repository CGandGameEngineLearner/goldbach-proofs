import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowFormula
import YesMetaZFC.Model.SetTheory.EM.InitialSegment

/-! # 两个真实参数词的内部共同赋值 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ bl_support_index_l {d α h a b i j : M.Domain}
    (ord : M.IsOrdinal α) (chart : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h d α)
    (increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) h d)
    (ia : Rd_entry_d i a h) (jb : Rd_entry_d j b h) (ab : M.mem a b) : M.mem i j := by
  have hi := chart.input_mem_of_pairMember ia
  have hj := chart.input_mem_of_pairMember jb
  rcases increasing.1.1.1.wellOrder.linear.compare i hi j hj with eq | lt | gt
  · have ij := Z.1.eq_of_same_members i j eq
    have same := chart.1.2 i a b ia (ij.symm ▸ jb)
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) b (same ▸ ab)).elim
  · exact lt
  · have ba := increasing.2 j hj i hi gt b a jb ia
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) a ((ord.mem (chart.output_mem_of_pairMember ia)).transitive b ba a ab)).elim

/-- 值域恰是两个参数词使用的序数名字。以其递增编号的逆图复合原
    枚举的同长初段，从同一个内部函数图读取两个词。 -/
theoremₛ bl_finite_common_assignment_l {ω θ α B B₀ A o p H E w v : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ord : M.IsOrdinal α)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (left : ∃ m, M.mem m ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (right : ∃ m, M.mem m ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m A) :
    ∃ f, Bl_place_d Z H f ∧ Bl_covers_d p w f ∧ Bl_covers_d p v f := by
  obtain_dep ⟨d, h, hd, support⟩ := bl_query_support_exists_l Z hw standard ord abc base left right
  have chart := fn0_function_l (ZF.modelsKP Z) support.1
  have increasing := support.2.1
  have dθ : M.MemberSubset d θ := fun i hi => cover i (hw.transitive (ZF.modelsKP Z) d hd i hi)
  obtain_dep ⟨L, s, _, inside, _, sb, si⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.members_areOrdinals (ZF.modelsKP Z) d hd) dθ en inc
  obtainₛ Q, range := ⟪ranₛ(h)⟫ via chart
  have exactChart : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h d Q :=
    ⟨chart.1, chart.2.1, fun i hi => (chart.2.2 i hi).imp fun a ha =>
      ⟨(range a).mpr ⟨i, ha.2⟩, ha.2⟩⟩
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) h d Q := ⟨⟨exactChart, by
    intro i j a ia ja
    have hi := chart.input_mem_of_pairMember ia
    have hj := chart.input_mem_of_pairMember ja
    rcases increasing.1.1.1.wellOrder.linear.compare i hi j hj with eq | lt | gt
    · exact Z.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (increasing.2 i hi j hj lt a a ia ja)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (increasing.2 j hj i hi gt a a ja ia)).elim⟩,
    fun a ha => ((range a).mp ha).imp fun i ia => ⟨chart.input_mem_of_pairMember ia, ia⟩⟩
  obtainₛ g, gb, inverse := ⟪invₛ(h)⟫ via bij
  have sf := sb.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) inside
  obtainₛ f, ff, comp := ⟪s ∘ g⟫ via gb.1.1, sf
  have fills (a : M.Domain) (used : Bl_uses_d p w a ∨ Bl_uses_d p v a) :
      ∃ x, Rd_entry_d a x f := by
    obtain_dep ⟨i, ia⟩ := (support.2.2 a).mpr used
    have ha := (range a).mpr ⟨i, ia⟩
    exact (ff.2.2 a ha).imp fun _ ax => ax.2
  refine ⟨f, ⟨⟨Q, ff⟩, ?_⟩,
    fun a ha => fills a (Or.inl ha), fun a ha => fills a (Or.inr ha)⟩
  intro a b x y ab ax by₀
  obtain_dep ⟨_, i, ai, ix⟩ := (comp a x).mp ax
  obtain_dep ⟨_, j, bj, jy⟩ := (comp b y).mp by₀
  have ij := bl_support_index_l Z ord chart increasing ((inverse a i).mp ai) ((inverse b j).mp bj) ab
  exact si.2 i (sf.input_mem_of_pairMember ix) j (sf.input_mem_of_pairMember jy) ij x y ix jy

end YesMetaZFC.SetTheory.Internal
