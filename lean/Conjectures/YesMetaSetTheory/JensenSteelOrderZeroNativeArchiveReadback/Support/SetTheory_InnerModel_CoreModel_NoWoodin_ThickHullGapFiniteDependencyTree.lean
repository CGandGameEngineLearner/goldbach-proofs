import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSuccessorClosure
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 4.31 原司寇伦行的有限深度依赖

在同一条内部闭包链上，每个结点取值的最早出现阶段。每条原实参行各有一棵子树，
保留原坐标、标签及选择语义。宿主递归使用标准阶段以下的成员可达性，参数长度仍为
任意内部自然数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 实际闭包链的行、后继运算及其并。 -/
structure Js_gap_dependency_chain_d
    (Jp : kpair_convention_l.Interpretation M)
    (ω X T K seed hull space trace : M.Domain) : Prop where
  power : M.IsPowerSetOf space X
  graph : M.IsSetFunctionFromTo Jp trace ω space
  base : ∀ z, Num_d 0 z → M.PairMember Jp z seed trace
  step : ∀ j i P B, M.SuccessorOf i j → M.PairMember Jp j P trace →
    M.PairMember Jp i B trace → Fc_step_d Jp ω T K P B
  union : Cc_union_d Jp trace hull

/-- 最早出现于后继阶段的值，连同原图中实际生成该值的行。 -/
structure Js_gap_first_dependency_row_d
    (Jp : kpair_convention_l.Interpretation M)
    (ω source X point T K trace stage value : M.Domain) : Type u where
  previous : M.Domain
  previousSet : M.Domain
  currentSet : M.Domain
  arity : M.Domain
  args : M.Domain
  label : M.Domain
  key : M.Domain
  successor : M.SuccessorOf stage previous
  previousRow : M.PairMember Jp previous previousSet trace
  currentRow : M.PairMember Jp stage currentSet trace
  currentMem : M.mem value currentSet
  first : ∀ j P, M.mem j stage → M.PairMember Jp j P trace → ¬ M.mem value P
  arityω : M.mem arity ω
  argsFunction : M.IsSetFunctionFromTo Jp args arity previousSet
  labelMem : M.mem label T
  pair : Jp.Codes key label args
  output : M.PairMember Jp key value K
  selection : Ssk_choice_d Jp ω source X point key value

/-- 沿原标签读出见证分支或无见证时的基点分支。 -/
theoremₛ Js_gap_first_dependency_row_d.selected_source_l
    {ω source X point C S T D K trace stage value : M.Domain}
    (row : Js_gap_first_dependency_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K trace stage value)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K) :
    ∃ a i, M.mem a C ∧ M.mem i ω ∧ (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes row.label a i ∧
      (Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point a i row.args value ∨
        (¬ ∃ y, M.mem y X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point a i row.args y) ∧
          value = point) := by
  obtain_dep ⟨a, ha, i, hi, label⟩ := (skolem.labels row.label).mp row.labelMem
  obtain_dep ⟨b, j, t, s, label', pair', selected⟩ := row.selection
  obtain ⟨sameLabel, sameArgs⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective row.pair pair'
  subst t
  subst s
  obtain ⟨sameCode, sameIndex⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective label label'
  subst b
  subst j
  exact ⟨a, i, ha, hi, label, selected⟩

/-- 子树按原实参行索引，其最早阶段至迟是父结点的前驱阶段。 -/
inductive Js_gap_finite_dependency_tree_d
    (Jp : kpair_convention_l.Interpretation M)
    (ω source X point T K seed trace : M.Domain) : M.Domain → M.Domain → Type u where
  | seed {stage value : M.Domain} (empty : Num_d 0 stage)
      (base : M.PairMember Jp stage seed trace) (hit : M.mem value seed) :
      Js_gap_finite_dependency_tree_d Jp ω source X point T K seed trace stage value
  | app {stage value : M.Domain}
      (row : Js_gap_first_dependency_row_d Jp ω source X point T K trace stage value)
      (childStage : ∀ i x, M.PairMember Jp i x row.args → M.Domain)
      (earlier : ∀ i x ix, childStage i x ix = row.previous ∨
        M.mem (childStage i x ix) row.previous)
      (children : ∀ i x ix,
        Js_gap_finite_dependency_tree_d Jp ω source X point T K seed trace (childStage i x ix) x) :
      Js_gap_finite_dependency_tree_d Jp ω source X point T K seed trace stage value

/-- 从指定树根经实际实参行到达种子叶子的路径。 -/
inductive Js_gap_dependency_leaf_d
    {Jp : kpair_convention_l.Interpretation M}
    {ω source X point T K seed trace : M.Domain} (leaf : M.Domain) :
    {stage value : M.Domain} →
    Js_gap_finite_dependency_tree_d Jp ω source X point T K seed trace stage value → Prop where
  | seed {stage : M.Domain} (empty : Num_d 0 stage)
      (base : M.PairMember Jp stage seed trace) (hit : M.mem leaf seed) :
      Js_gap_dependency_leaf_d (Jp := Jp) (ω := ω) (source := source) (X := X)
        (point := point) (T := T) (K := K) (seed := seed) (trace := trace)
        leaf (.seed empty base hit)
  | child {stage value : M.Domain}
      {row : Js_gap_first_dependency_row_d Jp ω source X point T K trace stage value}
      {childStage : ∀ i x, M.PairMember Jp i x row.args → M.Domain}
      {earlier : ∀ i x ix, childStage i x ix = row.previous ∨
        M.mem (childStage i x ix) row.previous}
      {children : ∀ i x ix,
        Js_gap_finite_dependency_tree_d Jp ω source X point T K seed trace (childStage i x ix) x}
      (i x : M.Domain) (ix : M.PairMember Jp i x row.args)
      (path : Js_gap_dependency_leaf_d leaf (children i x ix)) :
      Js_gap_dependency_leaf_d leaf (.app row childStage earlier children)

theoremₛ Js_gap_dependency_leaf_d.mem_seed_l
    {Jp : kpair_convention_l.Interpretation M}
    {ω source X point T K seed trace stage value a : M.Domain}
    {tree : Js_gap_finite_dependency_tree_d Jp ω source X point T K seed trace stage value}
    (path : Js_gap_dependency_leaf_d a tree) : M.mem a seed := by
  induction path with
  | seed _ _ hit => exact hit
  | child _ _ _ _ ih => exact ih

/-- 若旧壳包含每个种子叶子，则逐行重放同一张选择图，根值也属于旧壳。 -/
theoremₛ Js_gap_finite_dependency_tree_d.mem_closed_l
    {Jp : kpair_convention_l.Interpretation M}
    {ω source X point T K seed trace stage value J : M.Domain}
    (tree : Js_gap_finite_dependency_tree_d Jp ω source X point T K seed trace stage value)
    (closed : Fc_closed_d Jp ω T K J) :
    (∀ a, Js_gap_dependency_leaf_d a tree → M.mem a J) → M.mem value J := by
  induction tree with
  | seed empty base hit =>
    intro leaves
    exact leaves _ (.seed empty base hit)
  | app row childStage earlier children ih =>
    intro leaves
    have intoJ : M.IsSetFunctionFromTo Jp row.args row.arity J := by
      refine ⟨row.argsFunction.1, row.argsFunction.2.1, ?_⟩
      intro i hi
      obtain_dep ⟨x, _, ix⟩ := row.argsFunction.2.2 i hi
      exact ⟨x, ih i x ix (fun a path => leaves a (.child i x ix path)), ix⟩
    exact closed _ ⟨row.arity, row.args, row.label, row.key, row.arityω, intoJ,
      row.labelMem, row.pair, row.output⟩

theoremₛ Js_gap_finite_dependency_tree_d.leaf_outside_l
    {Jp : kpair_convention_l.Interpretation M}
    {ω source X point T K seed trace stage value J : M.Domain}
    (tree : Js_gap_finite_dependency_tree_d Jp ω source X point T K seed trace stage value)
    (closed : Fc_closed_d Jp ω T K J) (outside : ¬ M.mem value J) :
    ∃ a, Js_gap_dependency_leaf_d a tree ∧ M.mem a seed ∧ ¬ M.mem a J := by
  apply Classical.byContradiction
  intro none
  refine outside (tree.mem_closed_l closed ?_)
  intro a path
  exact Classical.byContradiction (fun absent => none ⟨a, path, path.mem_seed_l, absent⟩)

/-- 从一个已知出现阶段，在原内部链中取最早出现阶段。 -/
private theoremₛ js_gap_dependency_least_stage_l
    {ω space trace bound B value : M.Domain}
    (hω : M.IsOmega ω) (chain : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace ω space)
    (boundRow : Rd_entry_d bound B trace) (hit : M.mem value B) :
    ∃ stage C, (stage = bound ∨ M.mem stage bound) ∧
      Rd_entry_d stage C trace ∧ M.mem value C ∧
      ∀ j P, M.mem j stage → Rd_entry_d j P trace → ¬ M.mem value P := by
  obtainₛ stages, read := ⟪i ∈ ω | ∃ C, rd_entry0_sat_l(i, C, trace) ∧ value ∈ C⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have boundHit : M.mem bound stages :=
    (read bound).mpr ⟨chain.input_mem_of_pairMember boundRow, B, boundRow, hit⟩
  obtain_dep ⟨stage, stageHit, least⟩ := (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).least_eq_l (ZFC.models_zf_l V).1
    (fun i hi => ((read i).mp hi).1) ⟨bound, boundHit⟩
  obtain_dep ⟨stageω, C, row, valueC⟩ := (read stage).mp stageHit
  refine ⟨stage, C, least bound boundHit, row, valueC, ?_⟩
  intro j P before jP valueP
  have jHit : M.mem j stages :=
    (read j).mpr ⟨chain.input_mem_of_pairMember jP, P, jP, valueP⟩
  rcases least j jHit with same | after
  · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) stage (same.symm ▸ before)
  · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) stage
      ((hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) stage stageω).transitive j before stage after)

private theoremₛ js_gap_dependency_tree_at_least_l
    {ω source X point C S T D K seed space trace stage : M.Domain}
    (hω : M.IsOmega ω) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (chain : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace ω space)
    (base : ∀ z, Num_d 0 z → Rd_entry_d z seed trace)
    (step : ∀ j i P B, M.SuccessorOf i j → Rd_entry_d j P trace →
      Rd_entry_d i B trace → Fc_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K P B)
    (accessible : Acc M.mem stage) :
    ∀ B value, Rd_entry_d stage B trace → M.mem value B →
      (∀ j P, M.mem j stage → Rd_entry_d j P trace → ¬ M.mem value P) →
      Nonempty (Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage value) := by
  classical
  induction accessible with
  | intro stage _ ih =>
    intro B value currentRow currentMem first
    rcases omega_cases_l (ZF.modelsKP (ZFC.models_zf_l V)) hω (chain.input_mem_of_pairMember currentRow) with
      empty | ⟨previous, previousω, successor⟩
    · have zeroRow := base stage empty
      have same := chain.1.2 stage B seed currentRow zeroRow
      exact ⟨.seed empty zeroRow (same ▸ currentMem)⟩
    · obtain_dep ⟨P, _, previousRow⟩ := chain.2.2 previous previousω
      obtain_dep ⟨n, args, label, key, nω, argsFn, labelMem, pair, output⟩ :=
        ((step previous stage P B successor previousRow currentRow value).mp currentMem).resolve_left
          (first previous P successor.predecessor_mem previousRow)
      let row : Js_gap_first_dependency_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K trace stage value :=
        ⟨previous, P, B, n, args, label, key, successor, previousRow, currentRow,
          currentMem, first, nω, argsFn, labelMem, pair, output, skolem.select key value output⟩
      have below (i x : M.Domain) (ix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x row.args) :
          ∃ j, (j = row.previous ∨ M.mem j row.previous) ∧
            Nonempty (Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace j x) := by
        obtain_dep ⟨j, E, bounded, jE, xE, xFirst⟩ :=
          js_gap_dependency_least_stage_l V hω chain previousRow (argsFn.output_mem_of_pairMember ix)
        have before : M.mem j stage := by
          rcases bounded with same | less
          · exact same.symm ▸ successor.predecessor_mem
          · exact (successor j).mpr (Or.inl less)
        exact ⟨j, bounded, ih j before E x jE xE xFirst⟩
      let childStage (i x : M.Domain) (ix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x row.args) : M.Domain :=
        Classical.choose (below i x ix)
      have childEarlier (i x : M.Domain) (ix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x row.args) :
          childStage i x ix = row.previous ∨ M.mem (childStage i x ix) row.previous :=
        (Classical.choose_spec (below i x ix)).1
      let children (i x : M.Domain) (ix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x row.args) :
          Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace (childStage i x ix) x :=
        Classical.choice (Classical.choose_spec (below i x ix)).2
      exact ⟨.app row childStage childEarlier children⟩

/-- 只需该值有一个标准的出现阶段，整条内部 `ω` 可以有非标准成员。 -/
theoremₛ js_gap_finite_dependency_tree_of_chain_stage_l
    {ω source X point C S T D K seed space trace bound B value : M.Domain}
    (hω : M.IsOmega ω) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (chain : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) trace ω space)
    (base : ∀ z, Num_d 0 z → Rd_entry_d z seed trace)
    (step : ∀ j i P A, M.SuccessorOf i j → Rd_entry_d j P trace →
      Rd_entry_d i A trace → Fc_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K P A)
    (boundStandard : Std_d bound) (boundRow : Rd_entry_d bound B trace)
    (hit : M.mem value B) :
    ∃ stage, Std_d stage ∧
      Nonempty (Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage value) := by
  obtain_dep ⟨stage, A, bounded, stageRow, valueA, first⟩ :=
    js_gap_dependency_least_stage_l V hω chain boundRow hit
  have stageStandard : Std_d stage := by
    rcases bounded with same | less
    · exact same.symm ▸ boundStandard
    · exact boundStandard.down_l (ZFC.models_zf_l V).1 less
  obtain ⟨depth, numeral⟩ := stageStandard
  exact ⟨stage, ⟨depth, numeral⟩,
    js_gap_dependency_tree_at_least_l V hω skolem chain base step (num_acc_l numeral)
      A value stageRow valueA first⟩

/-- 在标准 `ω` 分支，从实际最小闭壳及其内部闭包链生产整棵依赖树。 -/
theoremₛ js_gap_finite_dependency_tree_of_hull_l
    {ω source X point C S T D K seed hull value : M.Domain}
    (hω : M.IsOmega ω) (standard : Omega_std_d ω)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (hullRel : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull) (hit : M.mem value hull) :
    ∃ space trace stage, Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace ∧
      Std_d stage ∧
      Nonempty (Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage value) := by
  obtain_dep ⟨space, trace, actual, power, chain, base, step, union, actualHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) skolem.graph (fun x hx => hullRel.2.1 x (hullRel.1 x hx))
  have same := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 actualHull hullRel
  subst actual
  obtain_dep ⟨bound, B, boundRow, valueB⟩ := (union value).mp hit
  obtain_dep ⟨stage, stageStandard, tree⟩ := js_gap_finite_dependency_tree_of_chain_stage_l V
    hω skolem chain base step (standard bound (chain.input_mem_of_pairMember boundRow)) boundRow valueB
  exact ⟨space, trace, stage, ⟨power, chain, base, step, union⟩, stageStandard, tree⟩

/-- Mitchell 闭点处，树上有一个真正来自 `ν` 且未进下一厚壳的种子叶子。 -/
theoremₛ js_thick_gap_closure_point_dependency_leaf_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      G H B zero b₀ source point ν ν₁ A seed J trace stage : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν) (νΩ : M.mem ν Ω)
    (hν₁ : M.SuccessorOf ν₁ ν) (ν₁Length : M.mem ν₁ length)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (hA : Rd_entry_d ν₁ A G) (hJ : Rd_entry_d ν₁ J H)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (tree : Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage ν) :
    ∃ c, Js_gap_dependency_leaf_d c tree ∧ M.mem c ν ∧ ¬ M.mem c J := by
  have νν₁ := hν₁.predecessor_mem
  have νLength := history.lengthOrdinal.transitive ν₁ ν₁Length ν νν₁
  obtain_dep ⟨upper, _, upperRow⟩ := history.gaps.2.1 ν₁ ν₁Length
  have upperΩ := (history.firstGaps ν₁ J upper hJ upperRow).1
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νLength
  have bνUpper := history.increasing ν ν₁ bν upper νν₁ hbν upperRow
  have νUpper : M.mem ν upper := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν hbν with same | less
    · exact same.symm ▸ bνUpper
    · exact (hΩ.mem upperΩ).transitive bν bνUpper ν less
  have zeroν : M.mem zero ν := by
    obtain_dep ⟨β, hβ⟩ := hν.2.1
    have oz : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hβ) with same | less | greater
    · exact same ▸ hβ
    · exact hν.1.transitive β hβ zero less
    · exact (zeroEmpty β greater).elim
  have νNotJ : ¬ M.mem ν J := by
    intro νJ
    have νQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ upperRow νJ νUpper
    have νb₀ := defBelowZeroGap ν νΩ νQ
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν (hν.1.transitive b₀ (closed zero b₀ zeroν zeroRow) ν νb₀)
  have hullA := history.oldHulls ν₁ A J hA hJ
  obtain_dep ⟨c, path, cSeed, cNotJ⟩ := tree.leaf_outside_l hullA.2.2.1 νNotJ
  have cν : M.mem c ν := ((seedUnion c).mp cSeed).resolve_right (fun cA => cNotJ (hullA.1 c cA))
  exact ⟨c, path, cν, cNotJ⟩

/-- 从原闭壳生产最早输出的依赖树，并在同一真实历史上定位 `ν` 种子。 -/
theoremₛ js_thick_gap_closure_point_finite_dependency_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B zero b₀ source point C S ν ν₁ A seed hull : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (standard : Omega_std_d ω)
    (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν) (νΩ : M.mem ν Ω)
    (hν₁ : M.SuccessorOf ν₁ ν) (ν₁Length : M.mem ν₁ length)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K) (hA : Rd_entry_d ν₁ A G)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (hullRel : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull) (νHull : M.mem ν hull) :
    ∃ J space trace stage, Rd_entry_d ν₁ J H ∧
      Js_gap_dependency_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull space trace ∧ Std_d stage ∧
      ∃ tree : Js_gap_finite_dependency_tree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point T K seed trace stage ν,
        ∃ c, Js_gap_dependency_leaf_d c tree ∧ M.mem c ν ∧ ¬ M.mem c J := by
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁Length
  obtain_dep ⟨space, trace, stage, chain, stageStandard, ⟨tree⟩⟩ :=
    js_gap_finite_dependency_tree_of_hull_l V hω standard skolem hullRel νHull
  exact ⟨J, space, trace, stage, hJ, chain, stageStandard, tree,
    js_thick_gap_closure_point_dependency_leaf_l V history hΩ hν νΩ hν₁ ν₁Length
      zeroEmpty zeroRow defBelowZeroGap closed hA hJ seedUnion tree⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
