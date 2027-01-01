import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationExtensionCandidateCapture
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationExtensionRepresentatives
import YesMetaZFC.SetTheory.Filter.SourceUltrafilter

/-! # 并栈候选的支撑测度测试与实际代表搬运

先把原支撑测度限制到末模型候选实际拥有的测试集，得到同一支撑上的测度
一致性。随后把实际代表的有限数据装入单一候选，并保留限制超幂代表到
原超幂的实际图。若该限制超幂模型已进入并栈，同一候选也含有搬运后的
代表元。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 候选实际初段于原源时，把支撑测度限制到候选拥有的测试集。 -/
theoremₛ js_stack_candidate_support_measure_restrict_l
    {ω κ L X F m a D U Xc : M.Domain}
    (family : Em_source_d ω κ L X F)
    (_hm : M.mem m ω) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
    (row : Rd_entry_d a U F)
    (closed : Rd_closed_d Xc) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc) :
    ∃ V, Sf_ultra_d Xc D V ∧
      ∀ A, M.mem A Xc → M.MemberSubset A D → (M.mem A V ↔ M.mem A U) := by
  have ultra : Sf_ultra_d X D U := family.at_l Z.1 row ha space
  obtain_dep ⟨P, hp, field⟩ := source_field_exists_l (ZF.modelsKP Z) closed hD
  have subPX : M.MemberSubset P X := fun A hA => inside A ((hp A).mp hA).1
  obtain_dep ⟨V, hv, read⟩ := ultra.restrict_l (ZF.modelsKP Z) subPX field
  have candidate : Sf_ultra_d Xc D V := hv.source_l hp
  refine ⟨V, candidate, ?_⟩
  intro A hAX hAD
  have hAP : M.mem A P := (hp A).mpr ⟨hAX, hAD⟩
  exact ⟨fun h => ((read A).mp h).2, fun h => (read A).mpr ⟨hAP, h⟩⟩

include Z in
/-- 候选作为比较末模型的实际初段时，其拥有的每个支撑测试集都与原测度
    作同一判定。这里不声称原源的全部测试集都已进入候选。 -/
theoremₛ js_stack_last_candidate_support_measure_l
    {ω Ω len Tdiag Qdiag Jdiag lastCode lastRel N lastIndex θ G Btop
     Xc η P Astack L F m a D U : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len Tdiag Qdiag Jdiag)
    (lastRow : Rd_entry_d Ω lastCode Qdiag)
    (lastTag : KPair_d M lastCode N lastRel)
    (lastLevel : Ja_value_d G lastIndex N)
    (level : Ra_level_d P Xc)
    (reflected : Js_stack_candidate_reflection_d Z ω Ω Qdiag θ G Btop Xc η P Astack)
    (family : Em_source_d ω Ω L N F)
    (hm : M.mem m ω) (ha : Fn0_d m L a) (space : Ep_space_d Ω m D)
    (row : Rd_entry_d a U F) (hD : M.mem D Xc) :
    ∃ V, Sf_ultra_d Xc D V ∧
      ∀ A, M.mem A Xc → M.MemberSubset A D → (M.mem A V ↔ M.mem A U) := by
  have aligned := js_stack_candidate_in_comparison_last_l Z hw diagram lastRow lastTag reflected
  have trN : M.TransitiveSet N := ja_value_trans_l (ZF.models_kpi_l Z) lastLevel
  have inside : M.MemberSubset Xc N := by
    rcases aligned with same | proper
    · exact fun x hx => same.1 ▸ hx
    · exact trN Xc proper.1
  obtain_dep ⟨α, oα, lev⟩ := level
  have closed : Rd_closed_d Xc := (ja_value_closed_l (ZF.models_kpi_l Z) oα lev).1
  exact js_stack_candidate_support_measure_restrict_l Z family hm ha space row closed inside hD

include Z in
/-- 实际限制超幂代表送入原超幂，同时把其有限数据装入一个末模型候选。
    若限制超幂模型已经在并栈中，该候选也含有实际搬运后的代表元。 -/
theoremₛ js_stack_candidate_representative_transport_l
    {ω Ω Ksrc L X R F Js Os Us As p Ts Vs q c C W d Y e z
     len Tdiag Qdiag Jdiag lastCode lastRel Nlast θ G Btop Cstack Ustack : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω Ksrc X R)
    (family : Em_source_d ω Ω L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F Js Os Us As p Ts Vs)
    (limit : Di_limit_d As p Ts Vs q C W) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    (wc : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (he : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C Y e) (zY : M.mem z Y)
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len Tdiag Qdiag Jdiag)
    (lastRow : Rd_entry_d Ω lastCode Qdiag)
    (lastTag : KPair_d M lastCode Nlast lastRel)
    (seed : ∃ r X η P A, M.mem r Cstack ∧ Rd_quad_d r X η P A)
    (members : ∀ x, M.mem x Ustack ↔ ∃ r X η P A,
      M.mem r Cstack ∧ Rd_quad_d r X η P A ∧ M.mem x X)
    (layers : ∀ {r X η P A : M.Domain}, M.mem r Cstack → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (comparable : ∀ {r s X η P A Y ζ Q B : M.Domain}, M.mem r Cstack → M.mem s Cstack →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (reflected : ∀ {r X η P A : M.Domain}, M.mem r Cstack → Rd_quad_d r X η P A →
      Js_stack_candidate_reflection_d Z ω Ω Qdiag θ G Btop X η P A)
    (dataInside : ∀ m b D' f', M.mem m ω → M.mem b Js → Fn0_d m L b →
      Ep_space_d Ω m D' → M.mem f' X → Fn0_d D' X f' →
      ∀ y, y ∈ [m, b, D', f'] → M.mem y Ustack) :
    ∃ B N σ x q₀ collapse₀ g m a D f r Xc η P Astack,
      Js_stack_finite_support_representative_d Z source family coherent full limit
        model he (B := B) (N := N) (σ := σ) (x := x) (z := z)
        (q₀ := q₀) (collapse₀ := collapse₀) (g := g) ∧
      M.mem r Cstack ∧ Rd_quad_d r Xc η P Astack ∧
      (∀ y, y ∈ [m, a, D, f] → M.mem y Xc) ∧
      (M.mem N Ustack → M.mem x Xc) ∧ M.TransitiveSet Xc ∧
      ((Xc = Nlast ∧ η = θ ∧ P = G ∧ Astack = Btop) ∨
        (M.mem Xc Nlast ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧
          Js_stack_top_rows_d G η Astack)) ∧ Ra_level_d P Xc ∧
      M.mem m ω ∧ M.mem a Js ∧ Fn0_d m B a ∧ Ep_space_d Ω m D ∧
      M.mem f X ∧ Fn0_d D X f ∧ M.mem x N ∧ Rd_entry_d x z σ ∧
      Ep_value_d q₀ collapse₀ a f x ∧ Ep_value_d q e a f z := by
  obtain_dep ⟨B, N, σ, x, q₀, collapse₀, g, representative⟩ :=
    js_stack_finite_support_representative_l Z source family coherent full limit
      model wc bij he zY
  have representativeOut := representative
  obtain_dep ⟨ultra, hxN, xz, m, a, D, f, E₀, E', hm, haJ, haB, space, hfX, hf,
    newRep, E₀E', oldRep, value₀, value⟩ := representative
  obtain_dep ⟨H, Grestricted, J₀, O₀, U₀, A₀, p₀, T₀, V₀, c₀, C₀, W₀, b, S₀,
    below, supports, restricted, family₀, small, limit₀, model₀, elem₀, hg, hc₀,
    targetModel, tN, hσ, reps, forward, image⟩ := ultra
  have haL : Fn0_d m L a := haB.mono_target_l below
  have dataU := dataInside m a D f hm haJ haL space hfX hf
  have cover (xs : List M.Domain) (inside : ∀ y, y ∈ xs → M.mem y Ustack) :
      ∃ r Xc η P Astack, M.mem r Cstack ∧ Rd_quad_d r Xc η P Astack ∧
        (∀ y, y ∈ xs → M.mem y Xc) ∧ M.TransitiveSet Xc ∧
        ((Xc = Nlast ∧ η = θ ∧ P = G ∧ Astack = Btop) ∨
          (M.mem Xc Nlast ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧
            Js_stack_top_rows_d G η Astack)) :=
    js_stack_candidate_finite_cover_last_l Z hw diagram lastRow lastTag seed members
      layers comparable reflected xs inside
  by_cases hN : M.mem N Ustack
  · have inside : ∀ y, y ∈ N :: [m, a, D, f] → M.mem y Ustack := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hN
      · exact dataU y hy
    obtain_dep ⟨r, Xc, η, P, Astack, hr, cr, all, trXc, aligned⟩ :=
      cover (N :: [m, a, D, f]) inside
    have data : ∀ y, y ∈ [m, a, D, f] → M.mem y Xc :=
      fun y hy => all y (List.mem_cons.mpr (Or.inr hy))
    have hxXc : M.mem x Xc := trXc N (all N (by simp)) x hxN
    exact ⟨B, N, σ, x, q₀, collapse₀, g, m, a, D, f, r, Xc, η, P, Astack,
      representativeOut, hr, cr, data, fun _ => hxXc, trXc, aligned, (layers hr cr).1,
      hm, haJ, haB, space, hfX, hf, hxN, xz, value₀, value⟩
  · obtain_dep ⟨r, Xc, η, P, Astack, hr, cr, data, trXc, aligned⟩ :=
      cover [m, a, D, f] dataU
    exact ⟨B, N, σ, x, q₀, collapse₀, g, m, a, D, f, r, Xc, η, P, Astack,
      representativeOut, hr, cr, data, fun h => (hN h).elim, trXc, aligned,
      (layers hr cr).1, hm, haJ, haB, space, hfX, hf, hxN, xz, value₀, value⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
