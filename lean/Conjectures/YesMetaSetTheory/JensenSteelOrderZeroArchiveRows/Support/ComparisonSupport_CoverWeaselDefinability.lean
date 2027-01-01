import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.ThickIterationSeeds
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull

/-! # 带序数参数的 weasel 可定义性

Steel 定义 4.4 与 Jensen–Steel 5.6、5.9、5.15 的像点论证。对任意目标厚种子，
在原图上回拉一份厚细化。源种子并入该点以下的序数后，原壳的像仍在指定目标壳内。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

section Syntax

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 每个厚种子与序数参数段的并所生成的原壳都包含该点。 -/
set_predicate Js_weasel_def_at_d / js_weasel_def_at_m[𝒞] (ω X T K U μ) in M using I :=
  ⟪μ ∈ X ∧ ∀ A ∈ U, ∀ B H, (∀ x, x ∈ B ↔ x ∈ A ∨ x ∈ μ) →
    Fc_hull_d(ω, X, T, K, B, H) → μ ∈ H⟫

end Syntax

variable (Z : M.Models ZF)

/-- 搬运实际的参数壳。目标壳允许该点以下的全部序数，
    其中包含源端参数段在原迭代图下的像。 -/
theoremₛ js_weasel_def_iteration_image_l
    {ω c d R S e X Y U V T D F K D' K' μ μ' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e) (point : M.PairMember (kp_pair_l (ZF.modelsKP Z)) μ μ' e)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (refineSeed : ∀ B, M.mem B V →
      ∃ A B', M.mem A U ∧ M.MemberSubset B' B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B')
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e)
    (definable : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ) : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' V μ' := by
  refine ⟨arrow.1.1.output_mem_of_pairMember point, ?_⟩
  intro B hB Q J targetUnion targetHull
  obtain_dep ⟨A, B', hA, B'B, seedImage⟩ := refineSeed B hB
  obtainₛ P, read := ⟪x ∈ X | x ∈ A ∨ x ∈ μ⟫
  have μX := tX μ (arrow.1.1.input_mem_of_pairMember point)
  have union x : M.mem x P ↔ M.mem x A ∨ M.mem x μ :=
    (read x).trans ⟨And.right, fun h => ⟨h.elim (sourceSeeds A hA x) (μX x), h⟩⟩
  have PX : M.MemberSubset P X := fun x hx => ((read x).mp hx).1
  obtain_dep ⟨_, _, H, _, _, _, _, _, sourceHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := T) sourceGraph PX
  obtain_dep ⟨P', parameterImage⟩ := ev_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow.1.1 PX
  obtain_dep ⟨J', hullImage, imageHull⟩ := js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow.1
    sourceGraph targetGraph tuples tableDomain rows parameterImage sourceHull
  have imageInSeed : M.MemberSubset P' Q := by
    intro y hy
    obtain_dep ⟨x, hx, xy⟩ := (parameterImage y).mp hy
    apply (targetUnion y).mpr
    rcases (union x).mp hx with ax | below
    · exact Or.inl (B'B y ((seedImage y).mpr ⟨x, ax, xy⟩))
    · exact Or.inr ((Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target arrow xy point).mp below)
  have μH := definable.2 A hA P H union sourceHull
  have μ'J' := (hullImage μ').mpr ⟨μ, μH, point⟩
  exact imageHull.2.2.2 J (fun y hy => targetHull.1 y (imageInSeed y hy)) targetHull.2.2.1 μ' μ'J'

/-- 对原无下降迭代图的像点搬运可定义性析取。异常情形保留同一个
    (W_0) 的 phalanx-unstable 条件，以及稳定化 weasel 最大基数的背景共尾度。
    连续性用于搬运实际共尾列。 -/
theoremₛ js_weasel_def_thick_iteration_image_l
    {ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C U V
      T D F K D' K' μ μ' γ : M.Domain}
    {phalanxUnstable : Prop}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ) (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed A)
    (targetSpec : ∀ B, M.mem B V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed B)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e) (point : M.PairMember (kp_pair_l (ZF.modelsKP Z)) μ μ' e)
    (previous : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ ∨
      phalanxUnstable ∧ ∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ)
    (exceptionContinuous : ∀ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ∀ y, M.mem y μ' → ∃ x z, M.mem x μ ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z e ∧ M.mem y z) :
    Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' V μ' ∨
      phalanxUnstable ∧ ∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ' := by
  rcases previous with definable | ⟨unstable, ν, γcf, μcf⟩
  · refine Or.inl (js_weasel_def_iteration_image_l Z hω tX source target arrow point
      (fun A hA => ((sourceSpec A).mp hA).1) ?_ sourceGraph targetGraph tuples tableDomain rows definable)
    intro B hB
    exact js_thick_iteration_seed_pull_l Z hω tX tY source target ordinalMap arrow agrees δX θY
      sourceSpec targetSpec targetFilter strong continuous allowed hB
  · obtain_dep ⟨s, seq⟩ := μcf.hasCofinalSequence
    have imageCofinality := (js_collapsing_iteration_ambient_cofinality_l Z hω tX tY source target
      arrow point μcf seq (exceptionContinuous ν γcf μcf)).1
    exact Or.inr ⟨unstable, ν, γcf, imageCofinality⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
