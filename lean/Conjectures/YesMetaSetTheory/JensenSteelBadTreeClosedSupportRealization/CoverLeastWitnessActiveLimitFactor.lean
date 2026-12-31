import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessActiveRecoveredUltrapower
import Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor.SupportFactor

/-! # Claim 5.4 active limit：从已有良基比较超幂恢复短图因子

Round 64 的规范短图 `G` 是完整顶图 `Ftop` 在支撑 `ν` 上的实际截取。先用
`ep_support_factor_l` 构造限制商到完整商的原生因子，再用 `ep_inclusion_l`
把 Round 64 的规范商与限制商按同一代表比较。两个实际函数图复合后给出
从 Round 64 商到完整比较商的直接因子；完整商良基性沿该因子回拉。

最后把回得到的良基性交给 Round 64 的 `it_ultra_l`，在同一个 `G` 上产生
普通超幂证书。有限幂一致或不同字面源之间的搬运不在本文件中充当因子前提。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 完整顶图超幂已经良基时，Round 64 的规范短商嵌入该完整商。返回的因子
    保持商关系，并在两侧使用同一个实际源函数代表。 -/
theoremₛ js_least_witness_active_limit_factor_l
    {ω κ ν L K X R Ftop G J O U A p T V q c C W qg cg Cg Vg : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ L X Ftop)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (below : M.MemberSubset ν L)
    (cut : Momega_support_cut_d ω ν Ftop G)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R Ftop J O U A p T V)
    (fullLimit : Di_limit_d A p T V q C W)
    (fullModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    (fullWf : Wf_rel_d C W)
    (cert : Js_least_witness_active_canonical_ultrapower_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X R G qg cg Cg Vg) :
    ∃ g, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g Cg C ∧
      (∀ B D B' D', Rd_entry_d B B' g → Rd_entry_d D D' g →
        (Rd_entry_d B D Vg ↔ Rd_entry_d B' D' W)) ∧
      (∀ a f E E', Ep_repr_d qg a f E →
        (Rd_entry_d E E' g ↔ Ep_repr_d q a f E')) ∧
      Wf_rel_d Cg Vg := by
  obtain_dep ⟨H, G₀, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g₀,
    supports, restriction, family₀, small, limit₀, model₀, _elem₀, factor₀, law₀⟩ :=
    ep_support_factor_l Z source family coherent below full fullLimit fullModel
  have supportRead a : M.mem a H ↔ ∃ n, M.mem n ω ∧ Fn0_d n ν a := by
    constructor
    · intro ha
      obtain_dep ⟨n, hn, fn⟩ := (supports a).mp ha
      exact ⟨n, hn, fn0_of_function_l (ZF.modelsKP Z) fn⟩
    · rintro ⟨n, hn, fn⟩
      exact (supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fn⟩
  have cut₀ : Momega_support_cut_d ω ν Ftop G₀ :=
    Momega_support_cut_d.of_entries_l Z.1 (fun p hp => restriction.1 p hp)
      (fun a U => (restriction.2 a U).trans (and_congr (supportRead a) Iff.rfl))
  have same : G₀ = G := cut₀.unique_l Z.1 cut
  subst G₀
  obtain_dep ⟨baseCode, base⟩ := source.code
  obtain_dep ⟨e, he, heRel, heLaw⟩ :=
    ep_inclusion_l Z base base (fun _ hx => hx) family₀ family₀
      cert.system cert.limit small limit₀
  obtainₛ g, hg, hgSpec := ⟪g₀ ∘ e⟫ via he.1, factor₀.1.1
  have hgInj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) g := by
    intro B D E hBE hDE
    obtain_dep ⟨_, B₀, eB, gB⟩ := (hgSpec B E).mp hBE
    obtain_dep ⟨_, D₀, eD, gD⟩ := (hgSpec D E).mp hDE
    have same : B₀ = D₀ := factor₀.1.2 B₀ D₀ E gB gD
    exact he.2 B D B₀ eB (same.symm ▸ eD)
  have hgRel : ∀ B D B' D', Rd_entry_d B B' g → Rd_entry_d D D' g →
      (Rd_entry_d B D Vg ↔ Rd_entry_d B' D' W) := by
    intro B D B' D' hBB' hDD'
    obtain_dep ⟨_, B₀, eB, gB⟩ := (hgSpec B B').mp hBB'
    obtain_dep ⟨_, D₀, eD, gD⟩ := (hgSpec D D').mp hDD'
    exact (heRel B D B₀ D₀ eB eD).trans
      (factor₀.relation_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega model₀ fullModel gB gD)
  have hgLaw : ∀ a f E E', Ep_repr_d qg a f E →
      (Rd_entry_d E E' g ↔ Ep_repr_d q a f E') := by
    intro a f E E' smallRep
    have hE : M.mem E Cg := by
      obtain_dep ⟨u, _, _, _, uE⟩ := smallRep
      exact (cert.limit.projection.bound_l uE).2
    constructor
    · intro edge
      obtain_dep ⟨_, E₀, eE, gE⟩ := (hgSpec E E').mp edge
      exact (law₀ a f E₀ E' ((heLaw a f E E₀ smallRep).mp eE)).mp gE
    · intro oldRep
      obtain_dep ⟨E₀, _, eE⟩ := he.1.2.2 E hE
      have newRep : Ep_repr_d q₀ a f E₀ := (heLaw a f E E₀ smallRep).mp eE
      have edge : Rd_entry_d E₀ E' g₀ := (law₀ a f E₀ E' newRep).mpr oldRep
      exact (hgSpec E E').mpr ⟨hE, E₀, eE, edge⟩
  have wf : Wf_rel_d Cg Vg := by
    apply wf_of_map_l Z fullWf (fn0_of_function_l (ZF.modelsKP Z) hg)
    intro B D E F hBD hBE hDF
    exact (hgRel B D E F hBE hDF).mp hBD
  exact ⟨g, ⟨hg, hgInj⟩, hgRel, hgLaw, wf⟩

/-- 将完整比较超幂的良基性用于 Round 64 的规范短图，并在同一字面源、
    同一短图 `G` 上材料化普通超幂与新实际源。 -/
theoremₛ js_least_witness_active_limit_it_ultra_l
    {ω κ ν L K X R Ftop G q c C V c₀ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ L X Ftop)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (below : M.MemberSubset ν L)
    (cut : Momega_support_cut_d ω ν Ftop G)
    (comparison : Ep_limit_d Z ω κ L X R Ftop)
    (cert : Js_least_witness_active_canonical_ultrapower_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X R G q c C V)
    (code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X R) :
    ∃ d j, It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c₀ d j ∧ It_source_d Z ω d := by
  obtain_dep ⟨J, O, codes, A, p, T, S, qf, cf, Cf, Wf, full, fullLimit,
    fullModel, fullWf, _elem, _collapse⟩ := comparison
  obtain_dep ⟨g, hg, hgRel, hgLaw, wf⟩ :=
    js_least_witness_active_limit_factor_l Z source family coherent below cut
      full fullLimit fullModel fullWf cert
  have shortFamily : Em_source_d ω κ ν X G :=
    Momega_support_cut_d.source_family_l Z family below cut
  exact Js_least_witness_active_canonical_ultrapower_d.it_ultra_l Z source
    shortFamily code cert wf

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
