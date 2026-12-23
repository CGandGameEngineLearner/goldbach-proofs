import Conjectures.YesMetaSetTheory.PredicateFirstCoreSharedSecondReduct.PredicatePackedSigmaQuery
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.MasterCodeProperAmenability
import Conjectures.YesMetaSetTheory.PredicateFirstCoreProjectum.PredicateCoreReduct

/-! # 第二投影、第二主码与第一核

直接在第一约化的带码结构上取得最早遗漏的序数子集。以该见证的单一
集合参数生成第二张主码。若码已在第一约化中，取一个实际纤维即可恢复
遗漏子集，得到矛盾。第一核在共同的第一约化上产生相同的第二约化。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 在第一张主码的实际谓词结构上取最小遗漏点与对应的第二主码。
    低层仍由原 Jensen 谓词产生，第二主码解释第一约化中的 Σ₁ 真值。 -/
theoremₛ Ra_r1_d.second_reduct_of_amenable_l (Z : M.Models ZF)
    {ω A α c C ρ p β B Q d R : M.Domain}
    (hw : M.IsOmega ω) (first : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (amen : Ra_closed_d Q B) :
    let k := ZF.modelsKP Z
    ∃ σ u γ V P e S W, Ra_pr1_d k ω d B σ ∧ M.MemberSubset σ ρ ∧
      Ra_r1_d k ω A β d B σ u γ V P e S ∧ ¬ M.mem P B ∧
      Ra_s1_p_subset_d k ω d B σ u W ∧ ¬ M.mem W B := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) first.level
  obtain_dep ⟨σ, projectum, low⟩ := ra_pr1_exists_l Z hw first.model tr
  have bound : M.MemberSubset σ ρ := fun x hx => (first.height x).mpr ⟨low x hx, projectum.1.mem hx⟩
  obtain_dep ⟨W, absent, omitted⟩ := projectum.2.1
  obtain_dep ⟨u, packed⟩ := omitted.pack_parameter_l Z hw first.index.1 first.level first.model amen low
  obtain_dep ⟨P, code⟩ := ra_mc_exists_l Z (c := d) (C := B) (ρ := σ) (p := u) hw
  have absentCode : ¬ M.mem P B := by
    intro pB
    obtain_dep ⟨uB, a, n, F, r, i, iw, t, tw, zero, ha, read⟩ := packed
    have empty := Structure.IsSequenceOfLength.empty I zero
    have fn : M.IsSetFunctionFromTo I t t σ := ⟨empty.2.1, empty.2.2, fun x hx => (zero x hx).elim⟩
    exact absent (Ra_mc_d.subset_mem_l Z hw first.index.1 first.level uB low code pB tw fn iw ha read)
  obtain_dep ⟨γ, V, e, S, second⟩ := ra_r1_exists_l Z hw first.index.1 first.level low projectum code
  exact ⟨σ, u, γ, V, P, e, S, W, projectum, bound, second, absentCode, packed, absent⟩

/-- 真投影下，原谓词层和第一核共享最早的第二遗漏点、两张主码及实际的第二约化。
    第一核的逆坍塌也逐点固定第二约化载体。 -/
theoremₛ Ra_c1_d.shared_second_reduct_l (Z : M.Models ZF)
    {ω A α c C R ρ p H C₀ D j b β B Q d S : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α) (ρC : M.mem ρ C)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H C₀ D j b)
    (first : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S) :
    let k := ZF.modelsKP Z
    ∃ v c₀ R₀ σ u γ V P e T W,
      Spred_d (kp_pair_l k) c₀ C₀ D R₀ ∧ Rd_entry_d v p j ∧
      Ra_r1_d k ω D b c₀ C₀ ρ v β B Q d S ∧
      Ra_pr1_d k ω d B σ ∧ M.MemberSubset σ ρ ∧
      Ra_r1_d k ω A β d B σ u γ V P e T ∧ Ra_r1_d k ω D β d B σ u γ V P e T ∧
      ¬ M.mem P B ∧ Ra_s1_p_subset_d k ω d B σ u W ∧ ¬ M.mem W B ∧
      (∀ x, M.mem x V → Rd_entry_d x x j) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have pC : M.mem p C := hp.2.1.2.2.elim (fun _ w => w.2.1)
  have amen := first.master_amenable_of_proper_l Z hw oa lev hs hp.1 acc pC ρC
  obtain_dep ⟨v, c₀, R₀, coreModel, vp, coreFirst, fixed, Bcut, cutA, cutD⟩ :=
    core.shared_first_reduct_l Z hw oa lev hs hp first
  obtain_dep ⟨σ, u, γ, V, P, e, T, W, projectum, bound, second, absentCode, packed, absent⟩ :=
    first.second_reduct_of_amenable_l Z hw amen
  have same x (xV : M.mem x V) : M.mem x A ↔ M.mem x D :=
    ((ra_cut_iff_l.mp cutA x).trans (and_iff_right (second.initial x xV))).symm.trans
      ((ra_cut_iff_l.mp cutD x).trans (and_iff_right (second.initial x xV)))
  have coreLevel := ja_value_congr_l K second.index.1 second.level same
  have coreSecond : Ra_r1_d k ω D β d B σ u γ V P e T :=
    ⟨second.index, second.initial, coreLevel, second.height, second.code, second.model⟩
  exact ⟨v, c₀, R₀, σ, u, γ, V, P, e, T, W, coreModel, vp, coreFirst, projectum, bound,
    second, coreSecond, absentCode, packed, absent, fun x xV => fixed x (second.initial x xV)⟩

end YesMetaZFC.SetTheory.InnerModel
