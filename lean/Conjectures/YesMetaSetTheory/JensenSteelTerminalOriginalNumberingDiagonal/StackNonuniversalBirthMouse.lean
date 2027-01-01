import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.StackNonuniversalComparisonSuccessorCut
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ProjectumSuccessorAmenability

/-! # Jensen–Steel 4.24 中遗漏子集首次出现层的第一投射 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_stack_projectum_lower_from_bounded_subsets_l
    {ω G U Ω N a s X Y P c R ρ : M.Domain}
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω) (ΩX : M.mem Ω X)
    (oa : M.IsOrdinal a) (os : M.IsOrdinal s) (succ : M.SuccessorOf s a)
    (level : Ja_value_d G a X) (nextLevel : Ja_value_d G s Y) (trace : Ra_cut_d G X P)
    (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X P R) (stackSub : M.MemberSubset U X)
    (stepSub : M.MemberSubset Y N)
    (low : ∀ ξ E, M.mem ξ Ω → M.mem E N → M.MemberSubset E ξ → M.mem E U)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c X ρ) : M.MemberSubset Ω ρ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oΩ projectum.1 with eq | lt | gt
  · exact fun i hi => eq ▸ hi
  · exact projectum.1.transitive Ω lt
  · obtain_dep ⟨E, missing, query⟩ := projectum.2.1
    have trX := ja_value_trans_l (ZF.models_kpi_l Z) level
    have ρX := trX Ω ΩX ρ gt
    have eY := (Ra_s1_subset_d.mem_successor_l Z hw oa os level nextLevel succ trace model
      projectum.1 (trX ρ ρX) query).2
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, spec⟩ := query
    have sub : M.MemberSubset E ρ := fun i hi => ((spec i).mp hi).1
    exact (missing (stackSub E (low ρ E gt (stepSub E eY) sub))).elim

/-- 原栈已含末模型的全部低子集，因此首次出现的前驱与后继都不投射到 Ω 以下。
    后继的第一约化严格早于该后继。利用原编号把约化高度单射进 Ω，得到实际后继
    的第一投射恰为 Ω。约化载体仍由原扩张子序列生成。 -/
theoremₛ js_stack_subset_birth_projectum_l
    {ω G U Ω b β L D a X Y f n N : M.Domain}
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω) (ΩU : M.mem Ω U) (on : M.IsOrdinal n)
    (stack : Ja_value_d G b U) (lastLevel : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n)
    (βn : M.mem β n) (limβ : M.IsLimitOrdinal β) (cutLevel : Ja_value_d G β L)
    (birth : Js_stack_subset_birth_d G U Ω b β D a X Y)
    (fY : M.mem f Y) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω)
    (low : ∀ ξ E, M.mem ξ Ω → M.mem E N → M.MemberSubset E ξ → M.mem E U) :
    ∃ s PX cX RX σ PY cY RY p t B Q d S,
      M.mem s β ∧ M.SuccessorOf s a ∧ Ja_value_d G s Y ∧ M.mem Y L ∧
      M.mem D Y ∧ M.mem Ω Y ∧ M.MemberSubset U Y ∧
      Ra_cut_d G X PX ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) cX X PX RX ∧ Ra_pr1_d (ZF.modelsKP Z) ω cX X σ ∧ M.MemberSubset Ω σ ∧
      Ra_cut_d G Y PY ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) cY Y PY RY ∧ Ra_acceptable_d (ZF.modelsKP Z) PY s ∧
      Ra_p1_d (ZF.modelsKP Z) ω cY Y Ω p ∧
      Ra_r1_d (ZF.modelsKP Z) ω PY s cY Y Ω p t B Q d S ∧ M.mem t s ∧ Ja_value_d G t B := by
  have oa := birth.ordinal
  have uX := ja_value_mono_l (ZF.models_kpi_l Z) birth.after_stack stack birth.predecessor
  have xY := (ja_step_spec_l (ZF.models_kpi_l Z) birth.step).2.1
  have ΩX := uX Ω ΩU
  have ΩY := xY Ω ΩX
  have aNonempty : ∃ x, M.mem x a := by
    apply Classical.byContradiction
    intro empty
    exact ja_zero_l (ZF.models_kpi_l Z) (fun i hi => empty ⟨i, hi⟩) birth.predecessor Ω ΩX
  obtain_dep ⟨s, os, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  have sβ : M.mem s β := by
    obtain_dep ⟨i, iβ, ai⟩ := limβ.2.2 a birth.before_cut
    have oi := limβ.1.mem iβ
    have si : M.MemberSubset s i := by
      intro x xs
      rcases (succ x).mp xs with xa | equal
      · exact oi.transitive a ai x xa
      · exact (Z.1.eq_of_same_members x a equal).symm ▸ ai
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) os oi with eq | lt | gt
    · exact eq.symm ▸ iβ
    · exact limβ.1.transitive i iβ s lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (si i gt)).elim
  have sn := on.transitive β βn s sβ
  obtain_dep ⟨Y', yLevel'⟩ := ja_value_exists_l (ZF.models_kpi_l Z) G s
  have equalY := ja_step_unique_l (ZF.models_kpi_l Z) birth.step (ja_successor_l (ZF.models_kpi_l Z) oa succ birth.predecessor yLevel')
  have yLevel : Ja_value_d G s Y := equalY.symm ▸ yLevel'
  have yL := ja_value_mem_l (ZF.models_kpi_l Z) sβ yLevel cutLevel
  have yN := ja_value_mono_l (ZF.models_kpi_l Z) (on.transitive s sn) yLevel lastLevel
  have uY : M.MemberSubset U Y := fun x hx => xY x (uX x hx)
  obtain_dep ⟨PX, traceX⟩ := ra_cut_exists_l (ZF.modelsKP Z) G X
  obtain_dep ⟨cX, RX, modelX⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨Ω, ΩX⟩ (fun x hx => (traceX.1 x hx).1)
  obtain_dep ⟨σ, projectumX, _⟩ := ra_pr1_exists_l Z hw modelX (ja_value_trans_l (ZF.models_kpi_l Z) birth.predecessor)
  have lowerX := js_stack_projectum_lower_from_bounded_subsets_l Z hw oΩ ΩX oa os succ
    birth.predecessor yLevel traceX modelX uX yN low projectumX
  obtain_dep ⟨PY, traceY⟩ := ra_cut_exists_l (ZF.modelsKP Z) G Y
  obtain_dep ⟨cY, RY, modelY⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨Ω, ΩY⟩ (fun x hx => (traceY.1 x hx).1)
  have same x (hx : M.mem x Y) : M.mem x G ↔ M.mem x PY :=
    ⟨traceY.2 x hx, fun h => (traceY.1 x h).2⟩
  have yTraceLevel := ja_value_trace_l (ZF.models_kpi_l Z) os yLevel traceY
  have accY : Ra_acceptable_d (ZF.modelsKP Z) G s := by
    intro i iS V W vLevel vStep
    exact acceptable i (on.transitive s sn i iS) V W vLevel vStep
  have accTrace := Ra_acceptable_d.congr_l Z os yLevel accY same
  obtain_dep ⟨ρ, p, param, subρ⟩ := ja_p1_exists_l Z hw os yLevel modelY same
  obtain_dep ⟨q, oq, nextIndex⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) os
  obtain_dep ⟨W, wLevel⟩ := ja_value_exists_l (ZF.models_kpi_l Z) G q
  have nextStep := ja_successor_l (ZF.models_kpi_l Z) os nextIndex yLevel wLevel
  have wN : M.MemberSubset W N := fun E hE =>
    (ja_value_equation_l (ZF.models_kpi_l Z) lastLevel E).mpr ⟨s, sn, Y, yLevel, W, nextStep, hE⟩
  have lowerY := js_stack_projectum_lower_from_bounded_subsets_l Z hw oΩ ΩY os oq nextIndex
    yLevel wLevel traceY modelY uY wN low param.1
  obtain_dep ⟨t, B, Q, d, S, reduct, _⟩ := param.reduct_l Z hw os yTraceLevel subρ
  have pY : M.mem p Y := param.2.1.2.2.elim fun _ h => h.2.1
  have ts : M.mem t s := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) reduct.index.1 os with eq | lt | gt
    · subst t
      exact (reduct.no_positive_successor_l Z hw os yTraceLevel modelY param.1 accTrace
        pY oa succ aNonempty).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (reduct.index.2.1 s gt)).elim
  have ta : M.MemberSubset t a := by
    rcases (succ t).mp ts with lt | eq
    · exact oa.transitive t lt
    · exact fun x hx => (eq x).mp hx
  have bLevel : Ja_value_d G t B := ja_value_congr_l (ZF.models_kpi_l Z) reduct.index.1 reduct.level
    (fun x hx => (same x (reduct.initial x hx)).symm)
  have bX := ja_value_mono_l (ZF.models_kpi_l Z) ta bLevel birth.predecessor
  have exactProjection : ρ = Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) param.1.1 oΩ with eq | lt | gt
    · exact eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ρ (lowerY ρ lt)).elim
    · have bY := ja_value_mem_l (ZF.models_kpi_l Z) ts bLevel yLevel
      obtain_dep ⟨θ, θY, hθ⟩ := ja_ordinal_part_l Z os yLevel bY
      have eqθ := Z.1.eq_of_same_members θ ρ (fun x => (hθ x).trans (reduct.height x).symm)
      have ρY : M.mem ρ Y := eqθ ▸ θY
      obtain_dep ⟨g, gY, small⟩ := ja_restrict_injection_l Z os yLevel fY ρY ΩY
        numbering (fun x hx => bX x ((reduct.height x).mp hx).1)
      exact (param.1.no_small_injection_l Z hw os yLevel modelY same gt gY small).elim
  subst ρ
  exact ⟨s, PX, cX, RX, σ, PY, cY, RY, p, t, B, Q, d, S, sβ, succ, yLevel, yL,
    birth.new_member, ΩY, uY, traceX, modelX, projectumX, lowerX, traceY, modelY, accTrace, param,
    reduct, ts, bLevel⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
