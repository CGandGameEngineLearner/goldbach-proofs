import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationRestrictedUltrapowerCandidate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 实际候选商到原比较极限的成员保持图

限制商已经给出到原极限的单射代表图。这里在真实候选 Jensen 层中分离
两个函数代表的关系测试集，证明候选测度与原测度对它给出一致判定，从而
把原图升级为保持结构码隶属的映射。末模型版本直接消费真实比较、候选行和
已有末模型对齐定理；不假设候选属于 S(R)、初段结果或栈相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 候选规范商到真实原极限的成员保持单射图证书。 -/
def Js_stack_candidate_membership_graph_d
    {q b C W a D Xc U R : M.Domain} : Prop :=
  ∃ V Gc cC pC CC TC g,
    Sf_ultra_d Xc D V ∧
    (∀ A, M.mem A Xc → M.MemberSubset A D → (M.mem A V ↔ M.mem A U)) ∧
    (∀ f, M.mem f Gc ↔ M.mem f Xc ∧ Fn0_d D Xc f) ∧
    Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D Xc V R cC Gc pC CC TC ∧
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g CC C ∧
    (∀ B E, Rd_entry_d B E g ↔ M.mem B CC ∧
      ∃ f, M.mem f Gc ∧ M.mem f B ∧ Ep_repr_d q a f E) ∧
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W ∧
    (∀ B B' E H, Rd_entry_d B E g → Rd_entry_d B' H g →
      (Rd_entry_d B B' TC ↔ Rd_entry_d E H W))

include Z in
/-- 同一关系测试集在候选测度与原测度中给出相同的几乎处处关系判定。 -/
theoremₛ js_stack_candidate_relation_agreement_l
    {α P D Xc X U Vm R c f g : M.Domain}
    (oα : M.IsOrdinal α) (level : Ja_value_d P α Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (inside : M.MemberSubset Xc X)
    (hU : Sf_ultra_d X D U) (hV : Sf_ultra_d Xc D Vm)
    (agree : ∀ A, M.mem A Xc → M.MemberSubset A D →
      (M.mem A Vm ↔ M.mem A U))
    (hD : M.mem D Xc)
    (hfX : M.mem f Xc) (hgX : M.mem g Xc)
    (hf : Fn0_d D Xc f) (hg : Fn0_d D Xc g) :
    Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Xc Vm R f g ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g := by
  have closed : Rd_closed_d Xc := (ja_value_closed_l (ZF.models_kpi_l Z) oα level).1
  obtain_dep ⟨B, hB⟩ := rd_fun_exists_l (ZF.modelsKP Z) .range f f f
  have hBX : M.mem B Xc := closed .range f f f hfX hfX hfX B hB
  obtain_dep ⟨C, hC⟩ := rd_fun_exists_l (ZF.modelsKP Z) .range g g g
  have hCX : M.mem C Xc := closed .range g g g hgX hgX hgX C hC
  have b_mem (t : M.Domain) : M.mem t B ↔ ∃ i, Rd_entry_d i t f := hB t
  have c_mem (t : M.Domain) : M.mem t C ↔ ∃ i, Rd_entry_d i t g := hC t
  let env : Env M 4 := ⟨Fin.cases f (Fin.cases g (Fin.cases B (fun _ => C))), fun _ => D⟩
  let psi : Delta0UnarySchema 4 := {
    code := closedₛ
      Formula.existsMem (.bound 3) (Formula.existsMem (.bound 5)
        (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 3))
          (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
            (.mem (.bound 1) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  have read (s : M.Domain) : psi.toUnarySchema.denote env s ↔
      ∃ x, M.mem x B ∧ ∃ y, M.mem y C ∧
        Rd_entry_d s x f ∧ Rd_entry_d s y g ∧ M.mem x y := by
    simp only [schema_eval, psi, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1] <;> rfl
  obtain_dep ⟨A, hAX, hA⟩ :=
    ja_separation_l Z oα level hD psi env
      (Fin.cases hfX (Fin.cases hgX (Fin.cases hBX (fun _ => hCX))))
  have spec (s : M.Domain) : M.mem s A ↔ M.mem s D ∧
      ∃ x, M.mem x B ∧ ∃ y, M.mem y C ∧
        Rd_entry_d s x f ∧ Rd_entry_d s y g ∧ M.mem x y :=
    (hA s).trans (and_congr_right fun _ => read s)
  have hAD : M.MemberSubset A D := fun s hs => ((spec s).mp hs).1
  have test {Q T : M.Domain} (ultra : Sf_ultra_d Q D T)
      (fQ : Fn0_d D Q f) (gQ : Fn0_d D Q g) (hAQ : M.mem A Q) :
      M.mem A T ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Q T R f g := by
    constructor
    · intro hAT
      refine ⟨A, hAT, ?_⟩
      intro i hi
      obtain_dep ⟨_hiD, x, _hxB, y, _hyC, ixf, iyg, ixyR⟩ := (spec i).mp hi
      have hxX := inside x (hf.bound_l ixf).2
      have hyX := inside y (hg.bound_l iyg).2
      exact ⟨x, (fQ.bound_l ixf).2, y, (gQ.bound_l iyg).2, ixf, iyg,
        (sourceCode.2 x y).mpr ⟨hxX, hyX, ixyR⟩⟩
    · rintro ⟨T₀, hT₀, hT₀rel⟩
      apply ultra.upward T₀ A hT₀ hAQ hAD
      intro i hi
      have hiD : M.mem i D := ultra.base.bounds T₀ hT₀ i hi
      obtain_dep ⟨x, _hxQ, y, _hyQ, ixf, iyg, ixyR⟩ := hT₀rel i hi
      exact (spec i).mpr ⟨hiD, x, (b_mem x).mpr ⟨i, ixf⟩,
        y, (c_mem y).mpr ⟨i, iyg⟩, ixf, iyg, ((sourceCode.2 x y).mp ixyR).2.2⟩
  have candidate := test hV hf hg hAX
  have original := test hU (hf.mono_target_l inside) (hg.mono_target_l inside) (inside A hAX)
  exact candidate.symm.trans ((agree A hAX hAD).trans original)

private theoremₛ js_stack_candidate_membership_of_graph_l
    {ω Ω L X R F J O Usys A p T V q b C W a D Xc U P α c : M.Domain}
    (family : Em_source_d ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (row : Rd_entry_d a U F) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W)
    (oα : M.IsOrdinal α) (level : Ja_value_d P α Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (hU : Sf_ultra_d X D U)
    (graph : Js_stack_candidate_quotient_graph_d Z (q := q) (C := C) (a := a)
      (D := D) (Xc := Xc) (U := U) (R := R)) :
    Js_stack_candidate_membership_graph_d Z (q := q) (b := b) (C := C) (W := W)
      (a := a) (D := D) (Xc := Xc) (U := U) (R := R) := by
  obtain_dep ⟨V, Gc, cC, pC, CC, TC, g, hV, agree, hGc, rpModel,
    inj, read, _, _⟩ := graph
  refine ⟨V, Gc, cC, pC, CC, TC, g, hV, agree, hGc, rpModel, inj, read, model, ?_⟩
  intro B B' E H hBE hDH
  obtain_dep ⟨hB, f, hfG, hfB, hfE⟩ := (read B E).mp hBE
  obtain_dep ⟨hDmem, k, hkG, hkB, hkH⟩ := (read B' H).mp hDH
  have hfX := ((hGc f).mp hfG).1
  have hkX := ((hGc k).mp hkG).1
  have hf := ((hGc f).mp hfG).2
  have hk := ((hGc k).mp hkG).2
  have hfp := rpModel.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hB hfB
  have hkp := rpModel.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hDmem hkB
  have relationAgree := js_stack_candidate_relation_agreement_l Z oα level sourceCode inside
    hU hV agree hD hfX hkX hf hk
  have candidateRel := rpModel.relation f k B B' hfp hkp
  have targetRel := (ep_repr_atoms_l Z family full limit row hfE hkH).2
  exact candidateRel.trans (relationAgree.trans targetRel.symm)

include Z in
/-- 从给定候选测度构造实际候选商到原极限的成员保持单射图。 -/
theoremₛ js_stack_candidate_membership_graph_of_measure_l
    {ω Ω L X R F J O Usys A p T V q b C W m a D Xc U Vm P α c : M.Domain}
    (family : Em_source_d ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W)
    (haJ : M.mem a J) (ha : Fn0_d m L a)
    (space : Ep_space_d Ω m D) (row : Rd_entry_d a U F)
    (oα : M.IsOrdinal α) (level : Ja_value_d P α Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (hU : Sf_ultra_d X D U) (hV : Sf_ultra_d Xc D Vm)
    (agree : ∀ A, M.mem A Xc → M.MemberSubset A D →
      (M.mem A Vm ↔ M.mem A U)) :
    Js_stack_candidate_membership_graph_d Z (q := q) (b := b) (C := C) (W := W)
      (a := a) (D := D) (Xc := Xc) (U := U) (R := R) := by
  have closed : Rd_closed_d Xc := (ja_value_closed_l (ZF.models_kpi_l Z) oα level).1
  have graph := js_stack_candidate_quotient_graph_of_measure_l Z family full limit
    haJ ha space row closed inside hD hU hV agree
  exact js_stack_candidate_membership_of_graph_l Z family full limit row model
    oα level sourceCode inside hD hU graph

include Z in
/-- 真实比较末模型上的候选商图，并保留同层或严格初段的 Jensen 读法。 -/
theoremₛ js_stack_last_candidate_membership_graph_l
    {ω Ω len Tdiag Qdiag Jdiag lastCode lastRel N lastIndex θ G Btop
     L R F J O Usys A p T V q b C W Xc η P Astack m a D U c : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len Tdiag Qdiag Jdiag)
    (lastRow : Rd_entry_d Ω lastCode Qdiag)
    (lastTag : KPair_d M lastCode N lastRel)
    (lastLevel : Ja_value_d G lastIndex N)
    (level : Ra_level_d P Xc)
    (reflected : Js_stack_candidate_reflection_d Z ω Ω Qdiag θ G Btop Xc η P Astack)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R)
    (family : Em_source_d ω Ω L N F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L N R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W)
    (haJ : M.mem a J) (hm : M.mem m ω) (ha : Fn0_d m L a)
    (space : Ep_space_d Ω m D) (row : Rd_entry_d a U F) (hD : M.mem D Xc) :
    Js_stack_candidate_membership_graph_d Z (q := q) (b := b) (C := C) (W := W)
      (a := a) (D := D) (Xc := Xc) (U := U) (R := R) ∧
      ((Xc = N ∧ η = θ ∧ P = G ∧ Astack = Btop) ∨
        (M.mem Xc N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧
          Js_stack_top_rows_d G η Astack)) := by
  have graphAndAligned := js_stack_last_candidate_quotient_graph_l Z hw diagram lastRow
    lastTag lastLevel level reflected family full limit haJ hm ha space row hD
  obtain_dep ⟨α, oα, lev⟩ := level
  have trN : M.TransitiveSet N := ja_value_trans_l (ZF.models_kpi_l Z) lastLevel
  have inside : M.MemberSubset Xc N := by
    rcases graphAndAligned.2 with same | proper
    · exact fun x hx => same.1 ▸ hx
    · exact trN Xc proper.1
  have hU : Sf_ultra_d N D U := family.at_l Z.1 row ha space
  exact ⟨js_stack_candidate_membership_of_graph_l Z family full limit row model
    oα lev sourceCode inside hD hU graphAndAligned.1, graphAndAligned.2⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
