import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationExtensionCandidateMeasure

/-! # 并栈候选的限制商与真实原超幂图

先在候选的 rudimentary 闭包中构造两个代表的精确等号测试集，再把原测度
与该测试集的相遇读成商相等。随后以候选实际拥有的函数族形成规范商，
并用分离构造到真实原超幂的单射图；图中精确保留候选代表与原超幂代表的
对应。末模型版本从真实 Jensen 反射得到候选初段读法，并调用第 59 轮的
候选测度限制定理。本稿不声称该图是初等嵌入、像为初段或已进入 S(R)。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 候选函数图的交的定义域在候选内，并精确读取两个代表的等号测试集。 -/
theoremₛ js_stack_candidate_equalizer_l
    {X D f g : M.Domain}
    (closed : Rd_closed_d X) (hfX : M.mem f X) (hgX : M.mem g X)
    (hf : Fn0_d D X f) (_hg : Fn0_d D X g) :
    ∃ B, M.mem B X ∧ M.MemberSubset B D ∧
      ∀ i, M.mem i B ↔ ∃ x, M.mem x X ∧
        Rd_entry_d i x f ∧ Rd_entry_d i x g := by
  obtain_dep ⟨T, hT⟩ := rd_fun_exists_l (ZF.modelsKP Z) .diff f g f
  have hTX : M.mem T X := closed .diff f g f hfX hgX hfX T hT
  obtain_dep ⟨C, hC⟩ := rd_fun_exists_l (ZF.modelsKP Z) .diff f T f
  have hCX : M.mem C X := closed .diff f T f hfX hTX hfX C hC
  obtain_dep ⟨R, hR⟩ := rd_fun_exists_l (ZF.modelsKP Z) .range f f f
  have hRX : M.mem R X := closed .range f f f hfX hfX hfX R hR
  obtain_dep ⟨F, hF⟩ := rd_fun_exists_l (ZF.modelsKP Z) .fibers C R R
  have hFX : M.mem F X := closed .fibers C R R hCX hRX hRX F hF
  obtain_dep ⟨B, hB⟩ := rd_fun_exists_l (ZF.modelsKP Z) .union F F F
  have hBX : M.mem B X := closed .union F F F hFX hFX hFX B hB
  have t_mem (t : M.Domain) : M.mem t T ↔ M.mem t f ∧ ¬ M.mem t g := hT t
  have c_mem (t : M.Domain) : M.mem t C ↔ M.mem t f ∧ M.mem t g := by
    have c_diff : M.mem t C ↔ M.mem t f ∧ ¬ M.mem t T := hC t
    rw [c_diff, t_mem t]
    constructor
    · rintro ⟨hft, hnot⟩
      exact ⟨hft, Classical.byContradiction fun hgt => hnot ⟨hft, hgt⟩⟩
    · rintro ⟨hft, hgt⟩
      exact ⟨hft, fun h => h.2 hgt⟩
  have r_mem (t : M.Domain) : M.mem t R ↔ ∃ i, Rd_entry_d i t f := hR t
  have f_mem (t : M.Domain) : M.mem t F ↔ ∃ b, M.mem b R ∧ Rd_fiber_d C b t := hF t
  have b_mem (i : M.Domain) : M.mem i B ↔ ∃ t, M.mem t F ∧ M.mem i t := hB i
  refine ⟨B, hBX, ?_, ?_⟩
  · intro i hi
    obtain_dep ⟨t, htF, hit⟩ := (b_mem i).mp hi
    obtain_dep ⟨b, _hbR, hfiber⟩ := (f_mem t).mp htF
    have hibC : Rd_entry_d i b C := (hfiber i).mp hit
    obtain_dep ⟨p, hp, hpC⟩ := hibC
    exact (hf.bound_l ⟨p, hp, ((c_mem p).mp hpC).1⟩).1
  · intro i
    constructor
    · intro hi
      obtain_dep ⟨t, htF, hit⟩ := (b_mem i).mp hi
      obtain_dep ⟨b, _hbR, hfiber⟩ := (f_mem t).mp htF
      have hibC : Rd_entry_d i b C := (hfiber i).mp hit
      obtain_dep ⟨p, hp, hpC⟩ := hibC
      obtain ⟨hpf, hpg⟩ := (c_mem p).mp hpC
      have hibf : Rd_entry_d i b f := ⟨p, hp, hpf⟩
      have hibg : Rd_entry_d i b g := ⟨p, hp, hpg⟩
      exact ⟨b, (hf.bound_l hibf).2, hibf, hibg⟩
    · rintro ⟨x, _hxX, ixf, ixg⟩
      obtain_dep ⟨p, hp, hpf⟩ := ixf
      obtain_dep ⟨q, hq, hqg⟩ := ixg
      have hpq : p = q := kpair_unique_l M Z.1 hp hq
      have hpC : M.mem p C := (c_mem p).mpr ⟨hpf, hpq ▸ hqg⟩
      have hxR : M.mem x R := (r_mem x).mpr ⟨i, ⟨p, hp, hpf⟩⟩
      obtain_dep ⟨A, hA⟩ := rd_fiber_exists_l (ZF.modelsKP Z) C x
      have hAF : M.mem A F := (f_mem A).mpr ⟨x, hxR, hA⟩
      have hiA : M.mem i A := (hA i).mpr ⟨p, hp, hpC⟩
      exact (b_mem i).mpr ⟨A, hAF, hiA⟩

include Z in
/-- 候选上的限制测度与原测度在候选代表上给出同一个商。 -/
theoremₛ js_stack_candidate_quotient_agreement_l
    {N Xc D U V f g : M.Domain}
    (hU : Sf_ultra_d N D U) (hV : Sf_ultra_d Xc D V)
    (agree : ∀ A, M.mem A Xc → M.MemberSubset A D →
      (M.mem A V ↔ M.mem A U))
    (inside : M.MemberSubset Xc N) (closed : Rd_closed_d Xc)
    (hfX : M.mem f Xc) (hgX : M.mem g Xc)
    (hf : Fn0_d D Xc f) (hg : Fn0_d D Xc g) :
    Rp_eq_d N U f g ↔ Rp_eq_d Xc V f g := by
  obtain_dep ⟨B, hBX, hBD, hB⟩ :=
    js_stack_candidate_equalizer_l Z closed hfX hgX hf hg
  have hBN : M.mem B N := inside B hBX
  have original : M.mem B U ↔ Rp_eq_d N U f g := by
    constructor
    · intro hBU
      refine ⟨B, hBU, ?_⟩
      intro i hi
      obtain_dep ⟨x, hxX, ixf, ixg⟩ := (hB i).mp hi
      exact ⟨x, inside x hxX, ixf, ixg⟩
    · rintro ⟨A, hAU, hA⟩
      obtain_dep ⟨C, hCU, hCA, _hCD⟩ := hU.base.meet A D hAU hU.base.top
      apply hU.upward C B hCU hBN hBD
      intro i hi
      obtain_dep ⟨x, _hxN, ixf, ixg⟩ := hA i (hCA i hi)
      exact (hB i).mpr ⟨x, (hg.bound_l ixg).2, ixf, ixg⟩
  have candidate : M.mem B V ↔ Rp_eq_d Xc V f g := by
    constructor
    · intro hBV
      exact ⟨B, hBV, fun i hi => (hB i).mp hi⟩
    · rintro ⟨A, hAV, hA⟩
      obtain_dep ⟨C, hCV, hCA, _hCD⟩ := hV.base.meet A D hAV hV.base.top
      apply hV.upward C B hCV hBX hBD
      intro i hi
      exact (hB i).mpr (hA i (hCA i hi))
  exact original.symm.trans ((agree B hBX hBD).symm.trans candidate)

/-- 候选规范商到真实原超幂的单射图证书。 -/
def Js_stack_candidate_quotient_graph_d
    {q C a D Xc U R : M.Domain} : Prop :=
  ∃ V Gc cC pC CC TC g,
    Sf_ultra_d Xc D V ∧
    (∀ A, M.mem A Xc → M.MemberSubset A D → (M.mem A V ↔ M.mem A U)) ∧
    (∀ f, M.mem f Gc ↔ M.mem f Xc ∧ Fn0_d D Xc f) ∧
    Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D Xc V R cC Gc pC CC TC ∧
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g CC C ∧
    (∀ B E, Rd_entry_d B E g ↔ M.mem B CC ∧
      ∃ f, M.mem f Gc ∧ M.mem f B ∧ Ep_repr_d q a f E) ∧
    (∀ E, (∃ B, Rd_entry_d B E g) ↔
      ∃ f, M.mem f Gc ∧ Ep_repr_d q a f E) ∧
    (∀ f B E, M.mem f Gc → M.mem B CC → M.mem f B →
      (Rd_entry_d B E g ↔ Ep_repr_d q a f E))

include Z in
/-- 在候选内形成规范商，并构造到真实原超幂的实际单射图。 -/
theoremₛ js_stack_candidate_quotient_graph_of_measure_l
    {ω Ω L X R F J O Usys A p T V q C W m a D Xc U Vm : M.Domain}
    (family : Em_source_d ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (haJ : M.mem a J) (ha : Fn0_d m L a)
    (space : Ep_space_d Ω m D)
    (row : Rd_entry_d a U F)
    (closed : Rd_closed_d Xc) (inside : M.MemberSubset Xc X)
    (hD : M.mem D Xc)
    (hU : Sf_ultra_d X D U) (hV : Sf_ultra_d Xc D Vm)
    (agree : ∀ A, M.mem A Xc → M.MemberSubset A D →
      (M.mem A Vm ↔ M.mem A U)) :
    Js_stack_candidate_quotient_graph_d Z (q := q) (C := C) (a := a)
      (D := D) (Xc := Xc) (U := U) (R := R) := by
  obtain_dep ⟨f₀, hf₀X, hf₀⟩ := source_function_l (ZF.modelsKP Z) closed hD
  obtain_dep ⟨Gc, cC, pC, CC, TC, hGc, model⟩ :=
    rp_family_model_l (kp_pair_l (ZF.modelsKP Z)) Z hV.base hf₀X hf₀ R
  obtainₛ g, fg, spec := ⟪B ∈ CC ↦ E ∈ C |
    ∃ f ∈ Gc, f ∈ B ∧ Ep_repr_d(q, a, f, E)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro B hB
    obtain_dep ⟨f, hfpB⟩ := (model.map.range B).mp hB
    have hfB : M.mem f B := model.map.representative_l (kp_pair_l (ZF.modelsKP Z)) hV.base hfpB
    have hfG := model.map.member_family_l (kp_pair_l (ZF.modelsKP Z)) hB hfB
    obtain_dep ⟨E, _hEC, hfE⟩ := ep_repr_exists_l Z family full limit haJ ha space
      (inside f ((hGc f).mp hfG).1) (((hGc f).mp hfG).2.mono_target_l inside)
    exact ⟨E, f, hfG, hfB, hfE⟩
  case unique =>
    intro B hB E H hE hH
    obtain_dep ⟨f, hfG, hfB, hfE⟩ := hE
    obtain_dep ⟨k, hkG, hkB, hkH⟩ := hH
    have hfX := ((hGc f).mp hfG).1
    have hkX := ((hGc k).mp hkG).1
    have hf := ((hGc f).mp hfG).2
    have hk := ((hGc k).mp hkG).2
    have hfk : Rp_eq_d Xc Vm f k :=
      (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base model.map
        (model.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hB hfB)
        (model.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hB hkB)).mp rfl
    have hfkN : Rp_eq_d X U f k :=
      (js_stack_candidate_quotient_agreement_l Z hU hV agree inside closed
        hfX hkX hf hk).mpr hfk
    exact (ep_repr_atoms_l Z family full limit row hfE hkH).1.mpr hfkN
  case bound =>
    intro B E _hB hE
    obtain_dep ⟨f, _hfG, _hfB, hfE⟩ := hE
    obtain_dep ⟨u, B', _hu, _hfB', huE⟩ := hfE
    exact (limit.projection.bound_l huE).2
  have read (B E : M.Domain) : Rd_entry_d B E g ↔ M.mem B CC ∧
      ∃ f, M.mem f Gc ∧ M.mem f B ∧ Ep_repr_d q a f E := by
    constructor
    · intro hBE
      obtain_dep ⟨hB, f, hfG, hfB, hfE⟩ := (spec B E).mp hBE
      exact ⟨hB, f, hfG, hfB, hfE⟩
    · rintro ⟨hB, f, hfG, hfB, hfE⟩
      exact (spec B E).mpr ⟨hB, f, hfG, hfB, hfE⟩
  have inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) g := by
    intro B D E hBE hDE
    have hB := (read B E).mp hBE
    have hD := (read D E).mp hDE
    obtain_dep ⟨f, hfG, hfB, hfE⟩ := hB.2
    obtain_dep ⟨k, hkG, hkB, hkH⟩ := hD.2
    have hfX := ((hGc f).mp hfG).1
    have hkX := ((hGc k).mp hkG).1
    have hf := ((hGc f).mp hfG).2
    have hk := ((hGc k).mp hkG).2
    have hfkN : Rp_eq_d X U f k :=
      (ep_repr_atoms_l Z family full limit row hfE hkH).1.mp rfl
    have hfk : Rp_eq_d Xc Vm f k :=
      (js_stack_candidate_quotient_agreement_l Z hU hV agree inside closed
        hfX hkX hf hk).mp hfkN
    exact (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base model.map
      (model.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hB.1 hfB)
      (model.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hD.1 hkB)).mpr hfk
  have image (E : M.Domain) : (∃ B, Rd_entry_d B E g) ↔
      ∃ f, M.mem f Gc ∧ Ep_repr_d q a f E := by
    constructor
    · rintro ⟨B, hBE⟩
      obtain_dep ⟨_hB, f, hfG, _hfB, hfE⟩ := (read B E).mp hBE
      exact ⟨f, hfG, hfE⟩
    · rintro ⟨f, hfG, hfE⟩
      obtain_dep ⟨B, hB, hfpB⟩ := model.map.projection.2.2 f hfG
      have hfB : M.mem f B := model.map.representative_l (kp_pair_l (ZF.modelsKP Z)) hV.base hfpB
      exact ⟨B, (read B E).mpr ⟨hB, f, hfG, hfB, hfE⟩⟩
  have exactRep (f B E : M.Domain) (hfG : M.mem f Gc)
      (hB : M.mem B CC) (hfB : M.mem f B) :
      Rd_entry_d B E g ↔ Ep_repr_d q a f E := by
    constructor
    · intro hBE
      obtain_dep ⟨_hB, k, hkG, hkB, hkE⟩ := (read B E).mp hBE
      have hfX := ((hGc f).mp hfG).1
      have hkX := ((hGc k).mp hkG).1
      have hf := ((hGc f).mp hfG).2
      have hk := ((hGc k).mp hkG).2
      have hfk : Rp_eq_d Xc Vm f k :=
        (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base model.map
          (model.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hB hfB)
          (model.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hV.base hB hkB)).mp rfl
      have hfkN : Rp_eq_d X U f k :=
        (js_stack_candidate_quotient_agreement_l Z hU hV agree inside closed
          hfX hkX hf hk).mpr hfk
      obtain_dep ⟨H, _hHC, hfH⟩ := ep_repr_exists_l Z family full limit haJ ha space
        (inside f hfX) (hf.mono_target_l inside)
      have eqEH : E = H :=
        (ep_repr_atoms_l Z family full limit row hkE hfH).1.mpr hfkN.symm_l
      rw [eqEH]
      exact hfH
    · intro hfE
      exact (read B E).mpr ⟨hB, f, hfG, hfB, hfE⟩
  exact ⟨Vm, Gc, cC, pC, CC, TC, g, hV, agree, hGc, model, ⟨fg, inj⟩,
    read, image, exactRep⟩

include Z in
/-- 真实末模型候选的限制商图，并保留同层或严格初段的 Jensen 读法。 -/
theoremₛ js_stack_last_candidate_quotient_graph_l
    {ω Ω len Tdiag Qdiag Jdiag lastCode lastRel N lastIndex θ G Btop
     L R F J O Usys A p T V q C W Xc η P Astack m a D U : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len Tdiag Qdiag Jdiag)
    (lastRow : Rd_entry_d Ω lastCode Qdiag)
    (lastTag : KPair_d M lastCode N lastRel)
    (lastLevel : Ja_value_d G lastIndex N)
    (level : Ra_level_d P Xc)
    (reflected : Js_stack_candidate_reflection_d Z ω Ω Qdiag θ G Btop Xc η P Astack)
    (family : Em_source_d ω Ω L N F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L N R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (haJ : M.mem a J) (hm : M.mem m ω) (ha : Fn0_d m L a)
    (space : Ep_space_d Ω m D) (row : Rd_entry_d a U F) (hD : M.mem D Xc) :
    Js_stack_candidate_quotient_graph_d Z (q := q) (C := C) (a := a)
      (D := D) (Xc := Xc) (U := U) (R := R) ∧
      ((Xc = N ∧ η = θ ∧ P = G ∧ Astack = Btop) ∨
        (M.mem Xc N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧
          Js_stack_top_rows_d G η Astack)) := by
  have aligned := js_stack_candidate_in_comparison_last_l Z hw diagram lastRow lastTag reflected
  have trN : M.TransitiveSet N := ja_value_trans_l (ZF.models_kpi_l Z) lastLevel
  have inside : M.MemberSubset Xc N := by
    rcases aligned with same | proper
    · exact fun x hx => same.1 ▸ hx
    · exact trN Xc proper.1
  have candidateLevel := level
  obtain_dep ⟨α, oα, lev⟩ := candidateLevel
  have closed : Rd_closed_d Xc := (ja_value_closed_l (ZF.models_kpi_l Z) oα lev).1
  obtain_dep ⟨Vm, hV, agree⟩ :=
    js_stack_last_candidate_support_measure_l Z hw diagram lastRow lastTag lastLevel level
      reflected family hm ha space row hD
  have hU : Sf_ultra_d N D U := family.at_l Z.1 row ha space
  have graph := js_stack_candidate_quotient_graph_of_measure_l Z family full limit haJ ha space
    row closed inside hD hU hV agree
  exact ⟨graph, aligned⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
