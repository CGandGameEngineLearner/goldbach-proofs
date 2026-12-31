import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreOldRootCanonicalLabelInputs

/-! # Lemma 6.1：common-root 首腿的实际 R1 反射行

沿真实首映射取得根规则默认值的像，再由实际 R1 反射表构造首腿目标图、
双向行读回和根到首非根节点的行。所得图可作为后续首尾分支合成的唯一
首腿目标图；本叶不把它与尚未证明同图的任意 stage 规则混用。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际首腿 R1 表及其行读回。

构造函数同时给出默认值像、参数空间像、目标定义域、目标函数图和双向
行成员等价；现有 `js_skolem_reflected_hull_rows_l` 立即消费该行读回，
产出同一目标图上的 `Js_hull_rows_on_d`。 -/
theoremₛ js_old_root_first_selected_reflected_rows_l
    {ω rootCode stageCode W R X P e rootDefault rootCodes rootParams
      rootDomain rootRuleGraph hullTable : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (hωW : M.mem ω W)
    (pair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value) :
    ∃ stageDefault' stageParams stageDomain stageGraph,
      Rd_entry_d rootDefault stageDefault' e ∧
      (∀ s', M.mem s' stageParams ↔
        ∃ s, M.mem s rootParams ∧ Rd_entry_d s s' e) ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) stageDomain hullTable stageParams ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) stageGraph stageDomain X ∧
      (∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y stageGraph ↔
        ∃ p x, M.mem p rootDomain ∧ M.mem x W ∧
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph ∧
          Rd_entry_d p q e ∧ Rd_entry_d x y e) ∧
      Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph stageGraph e W X := by
  obtain_dep ⟨stageDefault', _, stageDefaultImage⟩ :=
    firstArrow.1.1.2.2 rootDefault rootRule.point
  obtain_dep ⟨finiteMem, codeMem, valueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω hW pair union hωW rootRule
  have ruleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hW hX
    rootModel stageModel firstArrow rootRule hωW pair union
  obtain_dep ⟨stageParams, stageDomain, stageGraph, paramsImage, _finiteImage,
      stageDomainSpec, stageGraphFn, _targetSelect, rowMem⟩ :=
    js_skolem_reflected_rule_from_table_l Z hω hW hX
      rootModel stageModel firstArrow rootRule hωW stageDefaultImage
      finiteMem codeMem valueBound ruleFixed
  have rows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph stageGraph e W X :=
    js_skolem_reflected_hull_rows_l Z hω hW hX
      rootModel stageModel firstArrow rootRule rowMem hωW finiteMem
      codeMem valueBound ruleFixed
  exact ⟨stageDefault', stageParams, stageDomain, stageGraph,
    stageDefaultImage, paramsImage, stageDomainSpec, stageGraphFn, rowMem, rows⟩

/-- 首腿实际 R1 行与原分支方形的合成。

`tailRows` 必须针对首腿构造函数输出的同一个 `stageGraph`。本定理消费
`js_old_root_first_selected_reflected_rows_l` 的全部图证据，再把所得首腿行
与尾行送入现有分支行合成定理。 -/
theoremₛ js_old_root_first_selected_reflected_branch_rows_l
    {ω rootCode stageCode tipCode W R X P Y S e f h
      rootDefault rootCodes rootParams rootDomain rootRuleGraph hullTable
      tipGraph rootHull : M.Domain}
    (hω : M.IsOmega ω)
    (rootTransitive : M.TransitiveSet W) (stageTransitive : M.TransitiveSet X)
    (tipTransitive : M.TransitiveSet Y)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (tailArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode tipCode X Y h)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (hωW : M.mem ω W) (hωX : M.mem ω X)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (stageFiniteMem : ∀ {n s}, M.mem n ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → M.mem s X)
    (stageValueBound : ∀ {n s}, M.mem n ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      ∃ A, M.mem A X ∧ Fn0_d n A s)
    (subRootHull : M.MemberSubset rootHull W)
    (branch : It_comp_d e h f)
    (tailRows : ∀ {stageParams stageDomain stageGraph : M.Domain},
      (∀ s', M.mem s' stageParams ↔
        ∃ s, M.mem s rootParams ∧ Rd_entry_d s s' e) →
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) stageDomain hullTable stageParams →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) stageGraph stageDomain X →
      (∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y stageGraph ↔
        ∃ p x, M.mem p rootDomain ∧ M.mem x W ∧
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph ∧
          Rd_entry_d p q e ∧ Rd_entry_d x y e) →
      Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable stageGraph tipGraph h X Y) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph tipGraph f rootHull Y := by
  obtain_dep ⟨_, stageParams, stageDomain, stageGraph, _, paramsImage,
      stageDomainSpec, stageGraphFn, rowMem, rootTailRows⟩ :=
    js_old_root_first_selected_reflected_rows_l Z hω
      rootTransitive stageTransitive rootModel stageModel firstArrow rootRule
      hωW rootPair rootUnion
  have sameGraphTailRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable stageGraph tipGraph h X Y :=
    tailRows paramsImage stageDomainSpec stageGraphFn rowMem
  have rootRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph stageGraph e rootHull X := by
    intro n t s s' p x y hn ht hs hs' align code row image
    exact rootTailRows hn ht (hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) subRootHull) hs' align code row image
  obtain_dep ⟨rootFiniteMem, _, rootValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω rootTransitive
      rootPair rootUnion hωW rootRule
  intro n t s s' p x y hn ht hs hs' align code row image
  exact js_old_root_hull_rows_on_of_branch_rows_l Z hω
    rootTransitive stageTransitive tipTransitive rootModel stageModel tipModel
    firstArrow tailArrow hωW hωX
    rootFiniteMem rootValueBound stageFiniteMem stageValueBound
    subRootHull branch rootRows sameGraphTailRows hn ht hs hs' align code row image

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
