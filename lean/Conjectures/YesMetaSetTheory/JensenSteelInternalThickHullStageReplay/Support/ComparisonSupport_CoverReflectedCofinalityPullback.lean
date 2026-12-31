import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_CoverReflectedMeasure

/-! # Claim 5.5 的反射共尾序列与可测性排除

同一条反塌缩图同时给出反射点的背景共尾数、目标序数的逐点回拉、
由原共尾序列逐行生成的像序列，以及追加 `W̄` 后该点的不可测性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Claim 5.5 矛盾分支所需的组合结论：原迭代腿先给出 `η` 的背景共尾数，
    同一反塌缩图 `π` 再把该共尾性、逐点回拉和整条共尾序列送到 `η'`，
    同时排除 `η` 在追加集合 `W̄` 中可测。 -/
theoremₛ js_cover_reflected_cofinal_pullback_measurable_excluded_l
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
    M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η' ∧
      (∀ y, M.mem y η' → ∃ x z, M.mem x η ∧ Rd_entry_d x z π ∧ M.mem y z) ∧
      (∃ s t, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν η ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν η' ∧
        Rd_entry_d s t π ∧
        ∀ i y, Rd_entry_d i y t ↔ ∃ x, Rd_entry_d i x s ∧ Rd_entry_d x y π) ∧
      ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  obtain ⟨s₀, seq₀⟩ := initialCf.hasCofinalSequence
  have cf := (js_collapsing_iteration_ambient_cofinality_l Z hw tw tp cw cp iteration
    initialImage initialCf seq₀ iterationContinuous).1
  obtain ⟨reflectedCf, pointwise, sequences⟩ :=
    js_cover_reflected_ambient_cofinality_l Z hw tn tv emb crit hull
      contains closed reflectionImage cf
  have excluded := js_cover_reflected_measurable_excluded_l Z hw tw tp cw cp iteration
    initialImage initialCf iterationContinuous tn tv emb crit hull contains closed
    tbar abar aw weaselImage reflectionImage cutImage low ηWbar stable
  exact ⟨reflectedCf, pointwise, sequences, excluded⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
