import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSkolemWitness
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.ComparisonSupport_ThickHullGapFiniteParameterShift

/-!
# 4.31 原历史闭点反证：同一 Skolem 图上的具体项见证

本模块不引入新的闭包或回拉前提。给定原历史中的实际有限参数图，以及
该具体司寇伦标签的有限参数矩阵，现有复合句法定理实际编译公式并由旧壳的
Tarski–Vaught 性质取出 `e < bξ` 与 `bξ < τ[e,d] < b`。因此现有闭点消费者
中抽象的 `skolemWitness` 被消去；最终的 Mitchell 矛盾仍在原来的 `G,H,B`
三张历史上成立。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 同一原 Skolem 图上，从具体有限参数矩阵实际生产原 `ξ` 壳中的 Mitchell 见证。

这是对 `js_thick_gap_closure_point_not_mem_l` 的 `skolemWitness` 接口的实质实现：
不再假设旧壳满足目标公式，也不再假设目标公式已有回拉证书。矩阵提供真实
标签、原 AST、内部坐标、编译证书、全称存在与唯一性；既有句法层负责生成
公式码，TV 层负责把见证取回旧壳。 -/
theoremₛ js_thick_gap_original_history_skolem_witness_l
    {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B source R u C S : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T D K)
    (termSyntax : ∀ c d term,
      Js_gap_term_value_d V ω T K term c d ν →
      ∃ n P, M.mem n ω ∧ Fn0_d n P d ∧
        Nonempty (Js_gap_finite_parameter_term_matrix_d V ω source X R T term P n d sourceModel.1))
    {A J b c d term ξ Aξ Jξ bξ : M.Domain}
    (hA : Rd_entry_d ν₁ A G) (hJ : Rd_entry_d ν₁ J H) (hb : Rd_entry_d ν₁ b B)
    (hcν : M.mem c ν)
    (_finite : ∃ n, M.mem n ω ∧ Fn0_d n A d)
    (termAt : Js_gap_term_value_d V ω T K term c d ν)
    (hξν : M.mem ξ ν)
    (hAξ : Rd_entry_d ξ Aξ G) (hJξ : Rd_entry_d ξ Jξ H) (hbξ : Rd_entry_d ξ bξ B)
    (nextHull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (oldHull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Aξ Jξ)
    (seedDecrease : M.MemberSubset A Aξ)
    (hullDecrease : M.MemberSubset J Jξ)
    (hbξν : M.mem bξ ν) (hcBelow : M.mem c bξ) (hνb : M.mem ν b)
    (hbξJξ : M.mem bξ Jξ) (hbJξ : M.mem b Jξ)
    (paramsOld : ∀ i x, Rd_entry_d i x d → M.mem x Jξ) :
    ∃ e y,
      M.mem e Jξ ∧ M.mem e bξ ∧ M.mem bξ y ∧ M.mem y b ∧
        Js_gap_term_value_d V ω T K term e d y := by
  have termMem : M.mem term T := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, hterm, _, _⟩ := termAt
    exact hterm
  obtain_dep ⟨_, _, _, _, ⟨data⟩⟩ := termSyntax c d term termAt
  have tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C Jξ :=
    js_fc_hull_tv_of_skolem_l V hω sourceModel skolem
      (fun _ hx => hx) (fun _ _ hx => hx) oldHull
  exact js_gap_finite_parameter_term_witness_of_tv_l V
    (T₀ := T) (D₀ := D) (K₀ := K) (T := T) (K := K)
    hω hΩ ΩX νΩ sourceModel skolem data termMem tv
    (fun _ _ row => row) oldHull.2.1 hcν termAt
    hbξν hcBelow hνb hbξJξ hbJξ paramsOld

/-- 原历史闭点消费者的同图版本：消去抽象 `skolemWitness`。

`finiteNormalForm` 仍是原文的有限标准形义务；这里只替换其后的旧壳见证义务。
所有种子递减、最小遗漏点、闭点与零行论证均沿用原消费者。 -/
theoremₛ js_thick_gap_closure_point_not_mem_from_original_history_l
    {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ source R u C S : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (unbounded : ∀ x, M.mem x ν →
      ∃ ξ b, M.mem ξ ν ∧ Rd_entry_d ξ b B ∧ M.mem x b)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (finiteNormalForm :
      ∀ A seed hull,
        Rd_entry_d ν₁ A G →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ Fn0_d n A d) ∧
            Js_gap_term_value_d V ω T K term c d ν)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T D K)
    (termSyntax : ∀ c d term,
      Js_gap_term_value_d V ω T K term c d ν →
      ∃ n P, M.mem n ω ∧ Fn0_d n P d ∧
        Nonempty (Js_gap_finite_parameter_term_matrix_d V ω source X R T term P n d sourceModel.1)) :
    ∃ A seed hull,
      Rd_entry_d ν₁ A G ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
  refine js_thick_gap_closure_point_not_mem_l V history hω hΩ hν hν₁Ordinal hν₁ hν₂
    δX ΩX νΩ graph thickSpec defSpec zeroEmpty zeroRow defBelowZeroGap closed unbounded
    decreasing finiteNormalForm ?_
  intro A J b c d term ξ Aξ Jξ bξ hA hJ hb hcν finite termAt hξν hAξ hJξ hbξ
    nextHull oldHull seedDecrease hullDecrease hbξν hcBelow hνb hbξJξ hbJξ paramsOld
  exact js_thick_gap_original_history_skolem_witness_l V history hω hΩ ΩX νΩ
    sourceModel skolem termSyntax hA hJ hb hcν finite termAt hξν hAξ hJξ hbξ
    nextHull oldHull seedDecrease hullDecrease hbξν hcBelow hνb hbξJξ hbJξ paramsOld

/-- Jensen–Steel Lemma 4.31 的 mini-universe Mitchell 闭合点矛盾。

若 `ν` 是实际遗漏点列的闭点，且 `ν` 属于由 `ν ∪ A` 生成的任一实际原壳，
则同一原历史给出矛盾。结论不依赖 collapsing 档案索引单元。 -/
theoremₛ js_thick_gap_closure_point_contradiction_from_original_history_l
    {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ source R u C S : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (unbounded : ∀ x, M.mem x ν →
      ∃ ξ b, M.mem ξ ν ∧ Rd_entry_d ξ b B ∧ M.mem x b)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (finiteNormalForm :
      ∀ A seed hull,
        Rd_entry_d ν₁ A G →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ Fn0_d n A d) ∧
            Js_gap_term_value_d V ω T K term c d ν)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T D K)
    (termSyntax : ∀ c d term,
      Js_gap_term_value_d V ω T K term c d ν →
      ∃ n P, M.mem n ω ∧ Fn0_d n P d ∧
        Nonempty (Js_gap_finite_parameter_term_matrix_d V ω source X R T term P n d sourceModel.1))
    (A seed hull : M.Domain)
    (hA : Rd_entry_d ν₁ A G)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (hullRelation : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull)
    (νhull : M.mem ν hull) : False := by
  obtain_dep ⟨A', seed', hull', hA', _, seedUnion', hullRelation', miss⟩ :=
    js_thick_gap_closure_point_not_mem_from_original_history_l V
      history hω hΩ hν hν₁Ordinal hν₁ hν₂ δX ΩX νΩ graph thickSpec defSpec
      zeroEmpty zeroRow defBelowZeroGap closed unbounded decreasing finiteNormalForm
      sourceModel skolem termSyntax
  have sameA : A' = A :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.seeds).1.2 ν₁ A' A hA' hA
  rw [sameA] at seedUnion'
  have sameSeed : seed' = seed := V.1.eq_of_same_members seed' seed
    (fun x => (seedUnion' x).trans (seedUnion x).symm)
  have sameHull : hull' = hull :=
    fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 hullRelation' (sameSeed.symm ▸ hullRelation)
  exact miss (sameHull.symm ▸ νhull)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
