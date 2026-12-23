import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace

/-! # 原鼠族逐行识别折叠栈的扩张子谓词

原壳中的鼠行和折叠后的行共享同一个逆坍塌。由每行实际的谓词查询恢复整个
折叠栈的截迹。初段的宏层身份同时给出位于栈内并覆盖任意指定元素的像界。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 3.4 的原鼠行覆盖目标栈。每行的序列查询沿同一张原图回读，
    源行由 Lemma 1.4 的实际初段身份得到该查询的解释。 -/
theoremₛ stacking_regular_stack_trace_from_rows_l
    {ω P T k p t R S A B E E' E₀ b η sourceRows rows : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trT : M.TransitiveSet T)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p t P T k)
    (stackEdge : Rd_entry_d A B k) (eEdge : Rd_entry_d E E' k)
    (targetTrace : Ra_cut_d E₀ B E') (levB : Ja_value_d E₀ b B)
    (family : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) rows η) (familyEdge : Rd_entry_d sourceRows rows k)
    (fixed : ∀ i, M.mem i η → Rd_entry_d i i k)
    (proper : ∀ i W, Rd_entry_d i W rows → ∃ l, M.mem l b ∧ Ja_value_d E₀ l W)
    (cover : ∀ y, M.mem y B → ∃ i W, Rd_entry_d i W rows ∧ M.mem y W)
    (rowTrace : ∀ i U W, Rd_entry_d i U sourceRows → Rd_entry_d i W rows → Rd_entry_d U W k →
      ∃ L L', Rd_entry_d L L' k ∧ Ra_cut_d E₀ U L ∧ Ra_cut_d E₀ W L') :
    Ra_cut_d E₀ A E ∧ (∀ y, M.mem y B →
      ∃ U W, M.mem U A ∧ M.mem W B ∧ Rd_entry_d U W k ∧ M.mem y W) := by
  have pick (y : M.Domain) (yB : M.mem y B) :
      ∃ i U W, Rd_entry_d i U sourceRows ∧ Rd_entry_d i W rows ∧ Rd_entry_d U W k ∧
        M.mem W B ∧ M.mem y W := by
    obtain_dep ⟨i, W, iW, yW⟩ := cover y yB
    obtain_dep ⟨l, lb, levW⟩ := proper i W iW
    have iη := (family.2.2 i).mpr ⟨W, iW⟩
    obtain_dep ⟨U, iU, uw⟩ := map.value_preimage_l Z hw trP trT src dst (fixed i iη) familyEdge family.2.1 iW
    exact ⟨i, U, W, iU, iW, uw, ja_value_mem_l (ZF.models_kpi_l Z) lb levW levB, yW⟩
  have eSub : M.MemberSubset E' B := fun x hx => (targetTrace.1 x hx).1
  have sourceSub := (map.subset_l Z hw trP trT src dst eEdge stackEdge).mpr eSub
  have agree (x : M.Domain) (xA : M.mem x A) : M.mem x E ↔ M.mem x E₀ := by
    have xP := trP A (map.1.1.input_mem_of_pairMember stackEdge) x xA
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x xP
    have yB := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy stackEdge).mp xA
    obtain_dep ⟨i, U, W, iU, iW, uw, _, yW⟩ := pick y yB
    obtain_dep ⟨L, L', ll, sourceTrace, imageTrace⟩ := rowTrace i U W iU iW uw
    have xU := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy uw).mpr yW
    calc
      M.mem x E ↔ M.mem y E' := map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy eEdge
      _ ↔ M.mem y E₀ := ((ra_cut_iff_l.mp targetTrace) y).trans (and_iff_right yB)
      _ ↔ M.mem y L' := (((ra_cut_iff_l.mp imageTrace) y).trans (and_iff_right yW)).symm
      _ ↔ M.mem x L := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy ll).symm
      _ ↔ M.mem x E₀ := ((ra_cut_iff_l.mp sourceTrace) x).trans (and_iff_right xU)
  refine ⟨ra_cut_iff_l.mpr fun x => ⟨fun hx => ⟨sourceSub x hx, (agree x (sourceSub x hx)).mp hx⟩,
    fun hx => (agree x hx.1).mpr hx.2⟩, ?_⟩
  intro y yB
  obtain_dep ⟨_, U, W, _, _, uw, wB, yW⟩ := pick y yB
  exact ⟨U, W, (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst uw stackEdge).mpr wB, wB, uw, yW⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
