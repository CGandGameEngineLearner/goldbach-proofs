import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreOldRootSelectedReadback

/-! # Lemma 6.1：共根首腿受限图的实际尾腿反射

首腿的实际 `stageGraph` 只定义在反射参数空间上，不把它扩成完整的 stage
Skolem 规则。本叶沿真实尾映射反射这张受限图，取得精确目标域、目标行图和
双向行读回，再把所得尾行送入既有分支行合成。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_old_root_selected_tail_row_d / js_old_root_selected_tail_row_m
    (X e z w) in M :=
  ⟪∃ p x q y, kpair0_sat_l(z, p, x) ∧ p ∈ X ∧ x ∈ X ∧
    rd_entry0_sat_l(p, q, e) ∧ rd_entry0_sat_l(x, y, e) ∧ kpair0_sat_l(w, q, y)⟫

private theoremₛ js_old_root_selected_image_on_l
    {A B e source : M.Domain}
    (arrow : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e A B)
    (inside : ∀ a, M.mem a source → M.mem a A) :
    ∃ image, ∀ b, M.mem b image ↔
      ∃ a, M.mem a source ∧ Rd_entry_d a b e := by
  let ρ : Env M 1 := ⟨fun _ => e, fun _ => e⟩
  let φ : BinarySchema 1 :=
    { code := closedₛ rd_entry_m (.bound 1) .newest (.bound 2) }
  have sat a b : φ.denote ρ a b ↔ Rd_entry_d a b e := readₛ rd_entry_sat_l Z.1 ..
  obtain_dep ⟨image, spec⟩ := ZF.exists_functionalImageOn Z φ ρ source
    (fun a ha => by
      obtain_dep ⟨b, _, hab⟩ := arrow.1.2.2 a (inside a ha)
      exact ⟨b, (sat a b).mpr hab⟩)
    (fun a _ b c hab hac => arrow.1.1.2 a b c ((sat a b).mp hab) ((sat a c).mp hac))
  exact ⟨image, fun b => (spec b).trans
    (exists_congr fun a => and_congr Iff.rfl (sat a b))⟩

private theoremₛ js_old_root_selected_tail_finite_function_l
    {ω c d X R Y S e n s s' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (hn : M.mem n ω) (hss' : Rd_entry_d s s' e)
    {A : M.Domain} (hA : M.mem A X) (hs : Fn0_d n A s) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y := by
  have natural := arrow.natural_l Z hω hX hY source target hωX n hn
  obtain_dep ⟨A', hA', hAA'⟩ := arrow.1.1.2.2 A hA
  have moved := (arrow.function_l Z hω hX hY source target natural hAA' hss').mp hs
  exact (fn0_function_l (ZF.modelsKP Z) moved).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (hY A' hA')

private theoremₛ js_old_root_selected_tail_finite_align_l
    {ω c d X R Y S e n s s' j a b : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (hss' : Rd_entry_d s s' e)
    (ja : M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a s) (ab : Rd_entry_d a b e) :
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b s' := by
  have hjω := hω.transitive (ZF.modelsKP Z) n hn j (hs.input_mem_of_pairMember ja)
  have natural := arrow.natural_l Z hω hX hY source target hωX j hjω
  obtain_dep ⟨a', _, ha'⟩ := arrow.1.1.2.2 a (hs.output_mem_of_pairMember ja)
  have moved := (arrow.entry_l Z hω hX hY source target natural ha' hss').mp ja
  have same : a' = b := arrow.1.1.1.2 a a' b ha' ab
  exact same ▸ moved

private theoremₛ js_old_root_selected_tail_row_image_on_l
    {X Y e D K : M.Domain}
    (arrow : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e X Y)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (inputMem : ∀ p, M.mem p D → M.mem p X) :
    ∃ K', ∀ w, M.mem w K' ↔
      ∃ z, M.mem z K ∧ Js_old_root_selected_tail_row_d X e z w := by
  let ρ : Env M 2 := ⟨Fin.cases e (fun _ => X), fun _ => X⟩
  let φ : BinarySchema 2 :=
    { code := closedₛ js_old_root_selected_tail_row_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat z w : φ.denote ρ z w ↔ Js_old_root_selected_tail_row_d X e z w :=
    readₛ js_old_root_selected_tail_row_sat_l Z.1 ..
  obtain_dep ⟨K', spec⟩ := ZF.exists_functionalImageOn Z φ ρ K
    (fun z hz => by
      obtain_dep ⟨p, x, hzpx⟩ := graph.1.1 z hz
      have hpD : M.mem p D := graph.input_mem_of_pairMember ⟨z, hzpx, hz⟩
      have hpX : M.mem p X := inputMem p hpD
      have hxX : M.mem x X := graph.output_mem_of_pairMember ⟨z, hzpx, hz⟩
      obtain_dep ⟨q, _, hpq⟩ := arrow.1.2.2 p hpX
      obtain_dep ⟨y, _, hxy⟩ := arrow.1.2.2 x hxX
      obtain_dep ⟨w, hw⟩ := (kp_pair_l (ZF.modelsKP Z)).total q y
      exact ⟨w, (sat z w).mpr ⟨p, x, q, y, hzpx, hpX, hxX, hpq, hxy, hw⟩⟩)
    (fun z _ w₁ w₂ hw₁ hw₂ => by
      obtain_dep ⟨p, x, q, y, hzpx, _, _, hpq, hxy, hw⟩ := (sat z w₁).mp hw₁
      obtain_dep ⟨p', x', q', y', hzpx', _, _, hpq', hxy', hw'⟩ := (sat z w₂).mp hw₂
      obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hzpx hzpx'
      have qq : q = q' := arrow.1.1.2 p q q' hpq hpq'
      have yy : y = y' := arrow.1.1.2 x y y' hxy hxy'
      subst q'
      subst y'
      exact (kp_pair_l (ZF.modelsKP Z)).unique hw hw')
  exact ⟨K', fun w => (spec w).trans (exists_congr fun z => and_congr Iff.rfl (sat z w))⟩

private theoremₛ js_old_root_selected_tail_row_membership_l
    {X e D K K' : M.Domain}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (inputMem : ∀ p, M.mem p D → M.mem p X)
    (image : ∀ w, M.mem w K' ↔
      ∃ z, M.mem z K ∧ Js_old_root_selected_tail_row_d X e z w) :
    ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' ↔
      ∃ p x, M.mem p D ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K ∧
        Rd_entry_d p q e ∧ Rd_entry_d x y e := by
  intro q y
  constructor
  · rintro ⟨w, hwy, hw⟩
    obtain_dep ⟨z, hz, row⟩ := (image w).mp hw
    obtain_dep ⟨p, x, q₀, y₀, hzpx, _, hx, hpq, hxy, hw₀⟩ := row
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hwy hw₀
    exact ⟨p, x, graph.input_mem_of_pairMember ⟨z, hzpx, hz⟩, hx,
      ⟨z, hzpx, hz⟩, hpq, hxy⟩
  · rintro ⟨p, x, hp, hx, hpx, hpq, hxy⟩
    obtain_dep ⟨z, hzpx, hz⟩ := hpx
    obtain_dep ⟨w, hw⟩ := (kp_pair_l (ZF.modelsKP Z)).total q y
    exact ⟨w, hw, (image w).mpr
      ⟨z, hz, ⟨p, x, q, y, hzpx, inputMem p hp, hx, hpq, hxy, hw⟩⟩⟩

/-- 沿真实尾腿反射首腿受限图，取得同一源行图上的尾行交换。

`stageRule` 只供应实际语法标签的固定性和源内有限闭包；本定理不读取
`stageRule.graph`，也不把受限参数空间扩大成完整参数空间。 -/
theoremₛ js_old_root_selected_reflected_tail_rows_l
    {ω stageCode tipCode X P Y S e
      stageDefault stageCodes stageParams stageRuleDomain stageRuleGraph
      hullTable reflectedParams reflectedDomain stageGraph : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (stage : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode tipCode X Y e)
    (stageRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X stageDefault stageCodes stageParams
      hullTable stageRuleDomain stageRuleGraph)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (reflectedDomainSpec : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) reflectedDomain hullTable reflectedParams)
    (stageGraphFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) stageGraph reflectedDomain X)
    (reflectedFinite : ∀ s', M.mem s' reflectedParams →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n X) :
    ∃ tipDomain tipGraph,
      (∀ q, M.mem q tipDomain ↔
        ∃ p, M.mem p reflectedDomain ∧ Rd_entry_d p q e) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph tipDomain Y ∧
      (∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y tipGraph ↔
        ∃ p x, M.mem p reflectedDomain ∧ M.mem x X ∧
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x stageGraph ∧ Rd_entry_d p q e ∧ Rd_entry_d x y e) ∧
      Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable stageGraph tipGraph e X Y := by
  obtain_dep ⟨finiteMem, codeMem, valueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω hX pair union hωX stageRule
  have ruleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hX hY
    stage tip arrow stageRule hωX pair union
  have inputMem : ∀ p, M.mem p reflectedDomain → M.mem p X := by
    intro p hp
    obtain_dep ⟨t, ht, s', hs', hps⟩ := (reflectedDomainSpec p).mp hp
    obtain_dep ⟨n, hn, hs'fn⟩ := reflectedFinite s' hs'
    exact codeMem hn ht hs'fn hps
  obtain_dep ⟨tipDomain, domainImage⟩ :=
    js_old_root_selected_image_on_l Z arrow.1 inputMem
  obtain_dep ⟨tipGraph, image⟩ :=
    js_old_root_selected_tail_row_image_on_l Z arrow.1 stageGraphFn inputMem
  have rowMem := js_old_root_selected_tail_row_membership_l Z stageGraphFn inputMem image
  have totalRow (q : M.Domain) (hq : M.mem q tipDomain) :
      ∃ y, M.mem y Y ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y tipGraph := by
    obtain_dep ⟨p, hp, hpq⟩ := (domainImage q).mp hq
    obtain_dep ⟨x, hx, hpx⟩ := stageGraphFn.2.2 p hp
    obtain_dep ⟨y, hy, hxy⟩ := arrow.1.1.2.2 x hx
    exact ⟨y, hy, (rowMem q y).mpr ⟨p, x, hp, hx, hpx, hpq, hxy⟩⟩
  have tipGraphFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph tipDomain Y := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      obtain_dep ⟨z, hz, row⟩ := (image w).mp hw
      obtain_dep ⟨p, x, q, y, _, _, _, _, _, hwy⟩ := row
      exact ⟨q, y, hwy⟩
    · intro q y z hy hz
      obtain_dep ⟨p, x, _, _, hpx, hpq, hxy⟩ := (rowMem q y).mp hy
      obtain_dep ⟨p', x', _, _, hpx', hpq', hxy'⟩ := (rowMem q z).mp hz
      have pp : p = p' := arrow.1.2 p p' q hpq hpq'
      subst p'
      have xx : x = x' := stageGraphFn.1.2 p x x' hpx hpx'
      subst x'
      exact arrow.1.1.1.2 x y z hxy hxy'
    · intro q
      constructor
      · intro hq
        obtain_dep ⟨y, _, hy⟩ := totalRow q hq
        exact ⟨y, hy⟩
      · rintro ⟨y, hy⟩
        obtain_dep ⟨p, x, hp, _, hpx, hpq, _⟩ := (rowMem q y).mp hy
        exact (domainImage q).mpr ⟨p, hp, hpq⟩
    · exact totalRow
  refine ⟨tipDomain, tipGraph, domainImage, tipGraphFn, rowMem, ?_⟩
  intro n t s s' p x y hn ht hs hs' align hp px xy
  obtain_dep ⟨g, _, sg⟩ := arrow.1.1.2.2 s (finiteMem hn hs)
  obtain_dep ⟨A, hA, hbound⟩ := valueBound hn hs
  have hfg := js_old_root_selected_tail_finite_function_l Z hω hX hY stage tip arrow
    hωX hn sg hA hbound
  have same : s' = g := (fn0_of_function_l (ZF.modelsKP Z) hs').ext_l Z.1
    (fn0_of_function_l (ZF.modelsKP Z) hfg) (fun i hi => by
      obtain_dep ⟨a, ha, ia⟩ := hs.2.2 i hi
      obtain_dep ⟨b, _, ab⟩ := arrow.1.1.2.2 a ha
      exact ⟨b, align i a b ia ab,
        js_old_root_selected_tail_finite_align_l Z hω hX hY stage tip arrow
          hωX hn hs sg ia ab⟩)
  subst s'
  obtain_dep ⟨q, _, pq⟩ := arrow.1.1.2.2 p (codeMem hn ht hs hp)
  have codeQ := (arrow.kpair_l Z hω hX hY stage tip pq (ruleFixed t ht) sg).mp hp
  exact ⟨q, codeQ, (rowMem q y).mpr ⟨p, x,
    stageGraphFn.input_mem_of_pairMember px, stageGraphFn.output_mem_of_pairMember px,
    px, pq, xy⟩⟩

/-- 共根首腿的实际反射图经真实尾腿反射后，直接接入既有分支行合成。 -/
theoremₛ js_old_root_first_selected_tail_branch_rows_l
    {ω rootCode stageCode tipCode W R X P Y S e f h
      rootDefault rootCodes rootParams rootDomain rootRuleGraph hullTable
      stageDefault stageCodes stageParams stageRuleDomain stageRuleGraph
      rootHull : M.Domain}
    (hω : M.IsOmega ω)
    (rootTransitive : M.TransitiveSet W) (stageTransitive : M.TransitiveSet X)
    (tipTransitive : M.TransitiveSet Y)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (tailArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode tipCode X Y h)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (stageRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X stageDefault stageCodes stageParams
      hullTable stageRuleDomain stageRuleGraph)
    (hωW : M.mem ω W) (hωX : M.mem ω X)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (stagePair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (stageUnion : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (subRootHull : M.MemberSubset rootHull W)
    (branch : It_comp_d e h f) :
    ∃ tipDomain tipGraph,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph tipDomain Y ∧
      Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph tipGraph f rootHull Y := by
  obtain_dep ⟨_, reflectedParams, reflectedDomain, stageGraph,
      _, paramsImage, reflectedDomainSpec, stageGraphFn, _, rootTailRows⟩ :=
    js_old_root_first_selected_reflected_rows_l Z hω
      rootTransitive stageTransitive rootModel stageModel firstArrow rootRule
      hωW rootPair rootUnion
  obtain_dep ⟨rootFiniteMem, _, rootValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω rootTransitive
      rootPair rootUnion hωW rootRule
  have reflectedFinite : ∀ s', M.mem s' reflectedParams →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n X := by
    intro s' hs'
    obtain_dep ⟨s, hs, hss'⟩ := (paramsImage s').mp hs'
    obtain_dep ⟨n, hn, hsn⟩ := (rootRule.params s).mp hs
    obtain_dep ⟨A, hA, hbound⟩ := rootValueBound hn hsn
    exact ⟨n, hn, js_old_root_selected_tail_finite_function_l Z hω
      rootTransitive stageTransitive rootModel stageModel firstArrow
      hωW hn hss' hA hbound⟩
  obtain_dep ⟨tipDomain, tipGraph, _, tipGraphFn, _, tailRows⟩ :=
    js_old_root_selected_reflected_tail_rows_l Z hω stageTransitive tipTransitive
      stageModel tipModel tailArrow stageRule hωX stagePair stageUnion
      reflectedDomainSpec stageGraphFn reflectedFinite
  have rootRows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph stageGraph
      e rootHull X := by
    intro n t s s' p x y hn ht hs hs' align code row image
    exact rootTailRows hn ht (hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) subRootHull) hs' align code row image
  obtain_dep ⟨stageFiniteMem, _, stageValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω stageTransitive
      stagePair stageUnion hωX stageRule
  refine ⟨tipDomain, tipGraph, tipGraphFn, ?_⟩
  exact js_old_root_hull_rows_on_of_branch_rows_l Z hω
    rootTransitive stageTransitive tipTransitive rootModel stageModel tipModel
    firstArrow tailArrow hωW hωX
    rootFiniteMem rootValueBound stageFiniteMem stageValueBound
    subRootHull branch rootRows tailRows

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
