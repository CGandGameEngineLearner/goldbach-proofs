import Conjectures.YesMetaSetTheory.JensenSteelThickHullIncreasingLeastOmission.ThickFilter
import YesMetaZFC.SetTheory.FinitaryHull

/-! # 同一栈上所有厚种子壳的交

固定原栈载体和一张原 Skolem 图。对其厚种子的最小闭壳在背景模型内
取实际交。短序数段上的遗漏用同一张内部选择图收集；交取强厚见证后，
这一份原壳在整个短序数段上与交集一致。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project LargeCardinal

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 相对于固定原图，元素属于每个厚种子的最小闭壳。 -/
set_predicate Js_thick_def_member_d / js_thick_def_member_m[𝒞] (ω X T K U x) in M using I :=
  ⟪x ∈ X ∧ ∀ A ∈ U, ∀ H, Fc_hull_d(ω, X, T, K, A, H) → x ∈ H⟫

/-- 定义 4.28 的交是背景内的实际集合，且对用于生成各壳的同一张图封闭。 -/
theoremₛ js_thick_def_exists_l (Z : M.Models ZF) {ω X T D K U : M.Domain}
    (fn : M.IsSetFunctionFromTo I K D X) :
    ∃ Q, (∀ x, M.mem x Q ↔ Js_thick_def_member_d I ω X T K U x) ∧
      Fc_closed_d I ω T K Q := by
  obtainₛ Q, hQ := ⟪x ∈ X | Js_thick_def_member_d(ω, X, T, K, U, x)⟫ using I
  have read x : M.mem x Q ↔ Js_thick_def_member_d I ω X T K U x :=
    (hQ x).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩
  refine ⟨Q, read, ?_⟩
  intro x value
  have xX : M.mem x X := by
    obtain_dep ⟨n, s, t, p, hn, hs, ht, hp, px⟩ := value
    exact fn.output_mem_of_pairMember px
  refine (read x).mpr ⟨xX, ?_⟩
  intro A hA H hull
  exact hull.2.2.1 x (fc_value_mono_l I (fun y hy => ((read y).mp hy).2 A hA H hull) value)

private set_predicate Js_omit_thick_hull_d / js_omit_thick_hull_m[𝒞] (ω X T K U Q x A) in M using I :=
  ⟪A ∈ U ∧ (x ∈ Q ∨ ∃ H, Fc_hull_d(ω, X, T, K, A, H) ∧ ¬ x ∈ H)⟫

section Trace

variable (V : M.Models ZFC)

/-- 在指定厚种子内取一个强厚细化，使所生成的同一原壳与厚壳交在整个
    短段 `μ` 上相同。对每个不在交中的序数，实际选择一个遗漏它的厚种子，
    并用滤子的完备性同时保留这些遗漏。 -/
theoremₛ js_thick_hull_trace_l
    {ω Ω δ κ τ X allowed T D K μ base : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed X)
    (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed base)
    (small : M.mem μ Ω) (inside : M.MemberSubset μ X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X) :
    ∃ U Q Γ H, (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K Q ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧ ∀ x, M.mem x μ → (M.mem x H ↔ M.mem x Q) := by
  have ZFmodel : M.Models ZF := (ZFC.models_zf_l V)
  obtain_dep ⟨U, spec, filter, _, complete⟩ :=
    js_thick_filter_exists_l V hω hcf regular ωΩ τΩ Ωκ δX top
  obtain_dep ⟨Q, definition, closedQ⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) (T := T) (U := U) fn
  let ρ : Env M 6 := ⟨fun i => [Q, U, K, T, X, ω].get i, fun _ => X⟩
  let φ : BinarySchema 6 := {
    code := closedₛ js_omit_thick_hull_m kpair_convention_l (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x A : φ.denote ρ x A ↔ Js_omit_thick_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U Q x A :=
    readₛ js_omit_thick_hull_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 ..
  have omissions {x : M.Domain} (xμ : M.mem x μ) (outside : ¬ M.mem x Q) :
      ∃ A H, M.mem A U ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H ∧ ¬ M.mem x H := by
    apply Classical.byContradiction
    intro noOmission
    apply outside
    refine (definition x).mpr ⟨inside x xμ, ?_⟩
    intro A hA H hull
    exact Classical.byContradiction fun miss => noOmission ⟨A, H, hA, hull, miss⟩
  obtain_dep ⟨G, graph, choice⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V φ ρ (X := μ) (Y := U) (by
    intro x xμ
    by_cases hx : M.mem x Q
    · exact ⟨X, filter.2.1, (read x X).mpr ⟨filter.2.1, Or.inl hx⟩⟩
    · obtain_dep ⟨A, H, hA, hull, miss⟩ := omissions xμ hx
      exact ⟨A, hA, (read x A).mpr ⟨hA, Or.inr ⟨H, hull, miss⟩⟩⟩)
  obtain_dep ⟨R, hR, intersection⟩ := complete μ small G (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) graph)
  obtain_dep ⟨C, hC, CR, Cbase⟩ := filter.2.2.2 R base hR ((spec base).mpr baseThick)
  obtain_dep ⟨_, Γ, strong, ΓC⟩ := (spec C).mp hC
  have ΓU : M.mem Γ U := (spec Γ).mpr
    ⟨fun x hx => δX x (strong.1.1 x hx), Γ, strong, fun _ hx => hx⟩
  obtain_dep ⟨_, _, H, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) fn (filter.1 Γ ΓU)
  refine ⟨U, Q, Γ, H, spec, definition, closedQ, strong, fun x hx => Cbase x (ΓC x hx), hull, ?_⟩
  intro x xμ
  constructor
  · intro hxH
    by_cases hxQ : M.mem x Q
    · exact hxQ
    · obtain_dep ⟨A, hA, edge⟩ := graph.2.2 x xμ
      rcases ((read x A).mp (choice x A edge)).2 with hit | ⟨H', hH', miss⟩
      · exact (hxQ hit).elim
      · have ΓH' : M.MemberSubset Γ H' := fun y hy =>
          hH'.1 y (((intersection y).mp (CR y (ΓC y hy))).2 x xμ A hA edge)
        exact (miss (hull.2.2.2 H' ΓH' hH'.2.2.1 x hxH)).elim
  · intro hxQ
    exact ((definition x).mp hxQ).2 Γ ΓU H hull

end Trace

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
