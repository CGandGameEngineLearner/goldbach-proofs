import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalEvaluation
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalPowerCode

/-! # 弱覆盖的终端集合预鼠步骤 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Jensen–Steel 定理 3.1 在 5.23 之后的集合预鼠分支。给出有限度
    Skolem 呈示后，由比较图及共同的 `κ` 子集恢复原传递载体和实际枚举。
    在 `W` 中对这个枚举作对角分离，得到无法属于原预鼠的 `κ` 子集。 -/
theoremₛ js_cover_terminal_finite_l
    {ω κ K W R S H Y P d A f j T q : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R)
    (trans : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y P)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y P) (hκY : M.mem κ Y) (inside : M.MemberSubset H Y)
    (hA : M.mem A Y) (names : M.MemberSubset A κ)
    (hS : M.TransitiveSet S) (present : Fn0_d A S f)
    (onto : ∀ x, M.mem x S → ∃ a, M.mem a A ∧ Rd_entry_d a x f)
    (comparison : Fn0_d S H j) (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (preserves : ∀ x y u v, Rd_entry_d x u j → Rd_entry_d y v j →
      (M.mem x y ↔ M.mem u v))
    (hqW : M.mem q W) (hqY : M.mem q Y)
    (square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ) (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ)
    (cover : ∀ C, M.mem C Y → M.MemberSubset C κ → M.mem C W)
    {ne : Nonempty {z // M.mem z Y}} {p : Nat}
    (evaluation : BinarySchema p) (ρ : Env (rt_model_l Y ne) p)
    (transport : ∀ (a u : (rt_model_l Y ne).Domain) x, Rd_entry_d a.val a.val j →
      Rd_entry_d a.val x f → Rd_entry_d x u.val j → evaluation.denote ρ a u)
    (single : ∀ (a u v : (rt_model_l Y ne).Domain), evaluation.denote ρ a u →
      evaluation.denote ρ a v → u = v) :
    M.mem S W ∧ M.mem f W ∧ ∃ D, M.mem D W ∧ M.MemberSubset D κ ∧ ¬ M.mem D S := by
  obtain_dep ⟨Q, hQY, rel, read⟩ := js_cover_terminal_name_relation_l Z root.omega trans owner theory hA inside
    evaluation ρ present comparison (fun a ha => fixed a (names a ha)) preserves transport single
  have bound : M.MemberSubset Q T := by
    intro t ht
    obtain_dep ⟨a, b, pair⟩ := rel.1 t ht
    obtain ⟨ha, hb⟩ := rel.2 a b ⟨t, pair, ht⟩
    exact (square t).mpr ⟨a, names a ha, b, names b hb, pair⟩
  have hQW := js_cover_terminal_relation_mem_l Z root trans owner theory hκY hqW hqY square number cover hQY bound
  have hAW := cover A hA names
  obtain_dep ⟨c, model⟩ := root.code
  have small := (rf_small_mem_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) root.transitive model hAW).mp
    (root.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) model hAW names)
  obtain ⟨hSW, hfW⟩ := sc_presentation_l Z root.omega root.transitive model root.theory root.collapse
    hAW hQW small rel hS present onto read
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 3)) (.neg (.mem (.bound 1) .newest))) }
  let τ : Env M 2 := ⟨Fin.cases S (fun _ => f), fun _ => κ⟩
  have sat a : φ.denote τ a ↔ ∃ x, M.mem x S ∧ Rd_entry_d a x f ∧ ¬ M.mem a x := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]; rfl
  obtain_dep ⟨D, hDW, diag⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega root.transitive model root.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))))
    τ (Fin.cases hSW (fun _ => hfW)) hAW
  have entries a : M.mem a D ↔ M.mem a A ∧ ∃ x, M.mem x S ∧ Rd_entry_d a x f ∧ ¬ M.mem a x :=
    (diag a).trans (and_congr_right fun _ => sat a)
  refine ⟨hSW, hfW, D, hDW, fun a ha => names a ((entries a).mp ha).1, ?_⟩
  intro hDS
  obtain_dep ⟨a, ha, aD⟩ := onto D hDS
  have paradox : M.mem a D ↔ ¬ M.mem a D := by
    constructor
    · intro ad
      obtain_dep ⟨_, x, _, ax, deny⟩ := (entries a).mp ad
      exact (fn0_function_l (ZF.modelsKP Z) present).1.2 a x D ax aD ▸ deny
    · intro deny
      exact (entries a).mpr ⟨ha, D, hDS, aD, deny⟩
  have absent : ¬ M.mem a D := fun ad => paradox.mp ad ad
  exact absent (paradox.mpr absent)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
