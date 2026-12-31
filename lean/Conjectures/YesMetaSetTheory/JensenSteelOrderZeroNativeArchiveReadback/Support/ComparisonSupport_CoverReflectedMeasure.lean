import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.CollapsingIterationCofinality
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_CoverReflectedCofinality
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! # 反射壳排除追加 `W̄` 时的可测性反例

Jensen–Steel Claim 5.5 的矛盾使用同一条原迭代腿和同一张反塌缩图。
迭代腿与反塌缩腿先后保持背景共尾数。对实际集合 `W̄` 相对化可测性，
沿 `π(W̄)=W` 运送到原稳定化得到的 `W`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_relative_measurable_image_l
    {ω N V A B π U W η η' : M.Domain}
    (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π)
    (tu : M.TransitiveSet U) (tw : M.TransitiveSet W)
    (au : Sc_algebra_d U) (aw : Sc_algebra_d W)
    (uw : Rd_entry_d U W π) (ηη' : Rd_entry_d η η' π)
    (ηU : M.mem η U) (η'W : M.mem η' W) :
    Measurable_d (rt_pair_l tu ⟨⟨η, ηU⟩⟩ Z.1 au.pair) ⟨η, ηU⟩ ↔
      Measurable_d (rt_pair_l tw ⟨⟨η', η'W⟩⟩ Z.1 aw.pair) ⟨η', η'W⟩ := by
  let φ : Formula 1 1 := measurable_m (𝒞 := kpair_convention_l) .newest
  have φClosed : φ.FreeClosed := measurable_m_freeClosed _ rfl
  let args : Fin 1 → Term 2 := fun _ => .newest
  let env (α X : M.Domain) : Env M 2 := ⟨Fin.cases α (fun _ => X), fun _ => α⟩
  have read {α X : M.Domain} (tr : M.TransitiveSet X) (alg : Sc_algebra_d X) (h : M.mem α X) :
      Formula.satisfies (env α X) (lr_rel_m φ (.bound 1) args) ↔
        Measurable_d (rt_pair_l tr ⟨⟨α, h⟩⟩ Z.1 alg.pair) ⟨α, h⟩ := by
    let nx : Nonempty {x // M.mem x X} := ⟨⟨α, h⟩⟩
    let ρ : Env (rt_model_l X nx) 1 := ⟨fun _ => ⟨α, h⟩, fun _ => ⟨α, h⟩⟩
    exact (sc_relative_sat_l tr nx φ φClosed ρ (env α X) (.bound 1) args rfl (fun _ => rfl)).trans
      (measurable_sat_l (rt_pair_l tr nx Z.1 alg.pair) (rt_model_ext_l Z.1 tr nx) ρ .newest)
  have moved := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tn tv (lr_rel_m φ (.bound 1) args)
    (lr_rel_closed_l φ φClosed _ _ rfl (fun _ => rfl)) (lr_rel_delta_l ..)
    (env η U) (env η' W) (Fin.cases ηη' (fun _ => uw))
  exact (read tu au ηU).symm.trans (moved.trans (read tw aw η'W))

/-- 排除 Claim 5.5 中追加 `W̄` 后的可测点。原迭代腿在最大基数处连续，
    稳定化终点的禁止条件仅适用于低于原界和具有原背景共尾数的点。 -/
theoremₛ js_cover_reflected_measurable_excluded_l
    {ω Wbar W P c d R S i η₀ η ν N V A B π H κ κ' η' cut cut' : M.Domain}
    (hw : M.IsOmega ω)
    (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (cp : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S) (iteration : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W P i)
    (initialImage : Rd_entry_d η₀ η i) (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (iterationContinuous : ∀ y, M.mem y η →
      ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z i ∧ M.mem y z)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (contains : ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H) (closed : Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (reflectionImage : Rd_entry_d η η' π)
    (cutImage : Rd_entry_d cut cut' π) (low : M.mem η cut) (ηWbar : M.mem η Wbar)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ cut' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩) :
    ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  intro measurable
  obtain ⟨s, seq⟩ := initialCf.hasCofinalSequence
  have cf := (js_collapsing_iteration_ambient_cofinality_l Z hw tw tp cw cp iteration
    initialImage initialCf seq iterationContinuous).1
  have reflectedCf := (js_cover_reflected_ambient_cofinality_l Z hw tn tv emb crit hull
    contains closed reflectionImage cf).1
  have η'W := (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tn tv reflectionImage weaselImage).mp ηWbar
  have η'cut' := (ed_member_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tn tv reflectionImage cutImage).mp low
  have measured := (js_cover_relative_measurable_image_l Z hw tn tv emb tbar tw abar aw
    weaselImage reflectionImage ηWbar η'W).mp measurable
  exact stable η' η'W η'cut' reflectedCf measured

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
