import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationCandidateTransport
import YesMetaZFC.SetTheory.FinitaryHullSyntax

/-! # 候选限制超幂因子的有界 Skolem 行闭包

候选中的每个对象都有实际常值代表。若真实有界 Skolem 运算图属于候选，则
任一 `Fc_value_d` 行的输入码与输出都留在候选中，因而也有常值代表。把该
代表送入已有商投影，即得到原比较极限成员保持图中的实际像。末模型版本
直接消费真实比较给出的同层或严格初段分支。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 候选限制超幂的实际像：由候选内函数在原无限支撑空间上的代表给出。 -/
def Js_stack_candidate_factor_image_d
    {q a D Xc C E : M.Domain} : Prop :=
  ∃ f, M.mem f Xc ∧ Fn0_d D Xc f ∧ M.mem E C ∧ Ep_repr_d q a f E

/-- 原成员保持图加上一条指定的实际像边；其余图字段逐项保持原样。 -/
def Js_stack_candidate_membership_graph_at_d
    {q b C W a D Xc U R B E : M.Domain} : Prop :=
  ∃ V Gc cC pC CC TC g,
    Sf_ultra_d Xc D V ∧
    (∀ A, M.mem A Xc → M.MemberSubset A D → (M.mem A V ↔ M.mem A U)) ∧
    (∀ f, M.mem f Gc ↔ M.mem f Xc ∧ Fn0_d D Xc f) ∧
    Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D Xc V R cC Gc pC CC TC ∧
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g CC C ∧
    (∀ B' E', Rd_entry_d B' E' g ↔ M.mem B' CC ∧
      ∃ f, M.mem f Gc ∧ M.mem f B' ∧ Ep_repr_d q a f E') ∧
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) b C W ∧
    (∀ B' B'' E' H, Rd_entry_d B' E' g → Rd_entry_d B'' H g →
      (Rd_entry_d B' B'' TC ↔ Rd_entry_d E' H W)) ∧
    M.mem B CC ∧ Rd_entry_d B E g

include Z in
/-- 候选的 rudimentary 闭包内构造精确常值函数，而不调用源的满性或初段性。 -/
theoremₛ js_stack_candidate_constant_function_l
    {D Xc x : M.Domain}
    (closed : Rd_closed_d Xc) (hD : M.mem D Xc) (hx : M.mem x Xc) :
    ∃ f, M.mem f Xc ∧ Fn0_d D Xc f ∧ Rs_const_d D x f := by
  obtain_dep ⟨S, hS⟩ := rd_fun_exists_l (ZF.modelsKP Z) .pair x x x
  have hSX : M.mem S Xc := closed .pair x x x hx hx hx S hS
  obtain_dep ⟨f, hf⟩ := rd_fun_exists_l (ZF.modelsKP Z) .prod D S D
  have hfX : M.mem f Xc := closed .prod D S D hD hSX hD f hf
  have s_mem (t : M.Domain) : M.mem t S ↔ t = x := by
    constructor
    · intro ht
      rcases (hS t).mp ht with same | other
      · exact same
      · exact other
    · intro eq
      subst t
      exact (hS x).mpr (Or.inl rfl)
  have f_mem (t : M.Domain) : M.mem t f ↔
      ∃ a b, M.mem a D ∧ M.mem b S ∧ KPair_d M t a b := hf t
  have fn : Fn0_d D Xc f := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain_dep ⟨a, b, ha, hb, hab⟩ := (f_mem p).mp hp
      have hbx : b = x := (s_mem b).mp hb
      subst b
      exact ⟨a, ha, x, hx, hab⟩
    · intro a ha
      obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total a x
      exact ⟨x, hx, ⟨p, hp, (f_mem p).mpr
        ⟨a, x, ha, (s_mem x).mpr rfl, hp⟩⟩⟩
    · intro a _ha b _hb c _hc hab hac
      obtain_dep ⟨p, hp, hpf⟩ := hab
      obtain_dep ⟨q, hq, hqf⟩ := hac
      obtain_dep ⟨_a₁, b₁, _ha₁, hb₁, hp₁⟩ := (f_mem p).mp hpf
      obtain_dep ⟨_a₂, b₂, _ha₂, hb₂, hq₂⟩ := (f_mem q).mp hqf
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hp₁
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hq₂
      exact ((s_mem b).mp hb₁).trans ((s_mem c).mp hb₂).symm
  refine ⟨f, hfX, fn, ?_⟩
  intro a ha
  obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total a x
  exact ⟨p, hp, (f_mem p).mpr ⟨a, x, ha, (s_mem x).mpr rfl, hp⟩⟩

include Z in
/-- 候选每个元素经常值代表进入实际原超幂；不预设该元素已在 `S(R)` 中。 -/
theoremₛ js_stack_candidate_factor_image_of_mem_l
    {ω Ω L X R F J O Usys A p T V q C W m a D Xc x : M.Domain}
    (closed : Rd_closed_d Xc) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (hx : M.mem x Xc) (family : Em_source_d ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d Ω m D) :
    ∃ E, Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
      (Xc := Xc) (C := C) (E := E) := by
  obtain_dep ⟨f, hfX, hf, _constant⟩ :=
    js_stack_candidate_constant_function_l Z closed hD hx
  obtain_dep ⟨E, hEC, hfE⟩ :=
    ep_repr_exists_l Z family full limit haJ ha space (inside f hfX) (hf.mono_target_l inside)
  exact ⟨E, f, hfX, hf, hEC, hfE⟩

include Z in
/-- 真实有界 Skolem 行的运算图、输入码和输出都进入候选因子像；输出同时落在
    原成员保持图的一条实际边上。 -/
theoremₛ js_stack_candidate_factor_row_closed_l
    {ω Ω L X R F J O Usys A p T V q b C W m a D Xc U Op x Top : M.Domain}
    (family : Em_source_d ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d Ω m D)
    (graph : Js_stack_candidate_membership_graph_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R))
    (closed : Rd_closed_d Xc) (trXc : M.TransitiveSet Xc)
    (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (hOp : M.mem Op Xc) (operation : Fc_value_d (kp_pair_l (ZF.modelsKP Z)) ω Top Op Xc x) :
    ∃ K₀ P₀ f B E,
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
        (Xc := Xc) (C := C) (E := K₀) ∧
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
        (Xc := Xc) (C := C) (E := P₀) ∧
      Rs_const_d D x f ∧
      Js_stack_candidate_membership_graph_at_d Z (q := q) (b := b) (C := C)
        (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (B := B) (E := E) ∧
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
        (Xc := Xc) (C := C) (E := E) := by
  obtain_dep ⟨V, Gc, cC, pC, CC, TC, g, hV, agree, hGc, rpModel, inj, read,
    graphModel, preserve⟩ := graph
  obtain_dep ⟨_n, _s, _t, code, _hn, _hs, _ht, _hcode, operationRow⟩ := operation
  have rowMem := rd_entry_transitive_l trXc hOp operationRow
  have hcodeXc : M.mem code Xc := rowMem.1
  have hxXc : M.mem x Xc := rowMem.2
  obtain_dep ⟨K₀, hK₀⟩ :=
    js_stack_candidate_factor_image_of_mem_l Z closed inside hD hOp family full limit haJ ha space
  obtain_dep ⟨P₀, hP₀⟩ :=
    js_stack_candidate_factor_image_of_mem_l Z closed inside hD hcodeXc family full limit haJ ha space
  obtain_dep ⟨f, hfX, hf, constant⟩ :=
    js_stack_candidate_constant_function_l Z closed hD hxXc
  have hfG : M.mem f Gc := (hGc f).mpr ⟨hfX, hf⟩
  obtain_dep ⟨B, hB, hfB⟩ := rpModel.map.projection.2.2 f hfG
  obtain_dep ⟨E, hEC, hfE⟩ :=
    ep_repr_exists_l Z family full limit haJ ha space (inside f hfX) (hf.mono_target_l inside)
  have member := rpModel.map.representative_l (kp_pair_l (ZF.modelsKP Z)) hV.base hfB
  have hBE : Rd_entry_d B E g := (read B E).mpr ⟨hB, f, hfG, member, hfE⟩
  refine ⟨K₀, P₀, f, B, E, hK₀, hP₀, constant, ?_, ?_⟩
  · exact ⟨V, Gc, cC, pC, CC, TC, g, hV, agree, hGc, rpModel, inj, read,
      graphModel, preserve, hB, hBE⟩
  · exact ⟨f, hfX, hf, hEC, hfE⟩

include Z in
/-- 比较末模型上的同一闭包定理；保留真实比较的同层或严格初段读法。 -/
theoremₛ js_stack_last_candidate_factor_row_closed_l
    {ω Ω len Tdiag Qdiag Jdiag lastCode lastRel N lastIndex θ G Btop
     L R F J O Usys A p T V q b C W Xc η P Astack m a D U c Op x Top : M.Domain}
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
    (space : Ep_space_d Ω m D) (extenderRow : Rd_entry_d a U F) (hD : M.mem D Xc)
    (hOp : M.mem Op Xc) (operation : Fc_value_d (kp_pair_l (ZF.modelsKP Z)) ω Top Op Xc x) :
    ∃ K₀ P₀ f B E,
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
        (Xc := Xc) (C := C) (E := K₀) ∧
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
        (Xc := Xc) (C := C) (E := P₀) ∧
      Rs_const_d D x f ∧
      Js_stack_candidate_membership_graph_at_d Z (q := q) (b := b) (C := C)
        (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (B := B) (E := E) ∧
      Js_stack_candidate_factor_image_d (q := q) (a := a) (D := D)
        (Xc := Xc) (C := C) (E := E) ∧
      ((Xc = N ∧ η = θ ∧ P = G ∧ Astack = Btop) ∨
        (M.mem Xc N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧
          Js_stack_top_rows_d G η Astack)) := by
  obtain_dep ⟨graph, aligned⟩ := js_stack_last_candidate_membership_graph_l Z hw diagram
    lastRow lastTag lastLevel level reflected sourceCode family full limit model haJ hm ha
    space extenderRow hD
  obtain_dep ⟨α, oα, lev⟩ := level
  have closed : Rd_closed_d Xc := (ja_value_closed_l (ZF.models_kpi_l Z) oα lev).1
  have trXc : M.TransitiveSet Xc := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have inside : M.MemberSubset Xc N := by
    rcases aligned with same | proper
    · exact fun x hx => same.1 ▸ hx
    · exact (ja_value_trans_l (ZF.models_kpi_l Z) lastLevel) Xc proper.1
  obtain_dep ⟨K₀, P₀, f, B, E, hK₀, hP₀, constant, atGraph, image⟩ :=
    js_stack_candidate_factor_row_closed_l Z family full limit haJ ha space graph
      closed trXc inside hD hOp operation
  exact ⟨K₀, P₀, f, B, E, hK₀, hP₀, constant, atGraph, image, aligned⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
