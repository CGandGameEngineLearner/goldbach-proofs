import YesMetaZFC.SetTheory.FinitaryProof
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootReflectionRangeFromTerminalGraph


/-! # Lemma 6.1：实际厚种子内的旧根 Skolem 实参

在给定阶段厚种子内沿原首腿取精确厚像。阶段的固定值从这个像壳读回
原根的有限推导。对非种子值，原推导的末行参数列及其输入码经原终点图
搬运，所得行在第 114 轮合成的反射表中求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Move the actual finite function by the typed terminal graph. Its image
    has the same internal finite length and agrees at each coordinate. -/
private theoremₛ js_old_root_terminal_finite_tuple_l
    {ω c d W R Y S f n s : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hY : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y f)
    (hωW : M.mem ω W) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W) (hsW : M.mem s W)
    {A : M.Domain} (hA : M.mem A W) (bound : Fn0_d n A s) :
    ∃ s', Rd_entry_d s s' f ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y ∧
      ∀ j a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a s → Rd_entry_d a b f → M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b s' := by
  obtain_dep ⟨s', _, edge⟩ := arrow.1.1.2.2 s hsW
  obtain_dep ⟨A', hA', boundEdge⟩ := arrow.1.1.2.2 A hA
  have natural := arrow.natural_l Z hω hW hY root tip hωW n hn
  have moved := (arrow.function_l Z hω hW hY root tip natural boundEdge edge).mp bound
  refine ⟨s', edge, (fn0_function_l (ZF.modelsKP Z) moved).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (hY A' hA'), ?_⟩
  intro j a b ja ab
  have hjω := hω.transitive (ZF.modelsKP Z) n hn j (hs.input_mem_of_pairMember ja)
  have fixed := arrow.natural_l Z hω hW hY root tip hωW j hjω
  exact (arrow.entry_l Z hω hW hY root tip fixed ab edge).mp ja

/-- Select inside the given stage seed with the original trace and filters.
    The root seed is thick and its exact first-leg image is itself thick. -/
private theoremₛ js_old_root_thick_seed_inside_stage_seed_l
    {ω rootCode stageCode W R X P e traceMap δ θ τ rootAllowed stageAllowed
      C U V seed : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (trace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP Z)) ω W X e traceMap δ θ τ
      rootAllowed stageAllowed C U V)
    (seedMem : M.mem seed V) :
    ∃ A B, M.mem A U ∧ M.mem B V ∧ M.MemberSubset B seed ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B := by
  obtain_dep ⟨A₀, B₀, hA₀, B₀seed, image₀⟩ :=
    js_thick_iteration_seed_pull_l Z hω hW hX root stage trace.ordinalMap first
      trace.agrees trace.δX trace.θY trace.sourceSpec trace.targetSpec trace.targetFilter
      trace.strong trace.continuous trace.allowed seedMem
  obtain_dep ⟨A, B, hA, AA₀, hB, image⟩ :=
    js_thick_iteration_seed_image_l Z trace.ordinalMap first.1.1
      trace.agrees trace.δX trace.θY trace.sourceSpec trace.targetSpec trace.sourceFilter
      trace.strong trace.continuous trace.allowed hA₀
  refine ⟨A, B, hA, hB, ?_, image⟩
  intro b hb
  obtain_dep ⟨a, ha, ab⟩ := (image b).mp hb
  exact B₀seed b ((image₀ b).mpr ⟨a, AA₀ a ha, ab⟩)

/-- Produce the original root preimage of the same tail-fixed point.
    When the preimage is a Skolem value, the terminal graph contains both
    the original parameter vector and the original row code as inputs.
    Their images give a row on the actual terminal Skolem graph. The target
    hull in the conclusion uses the given target seed. -/
theoremₛ js_old_root_fixed_skolem_domain_l
    {ω rootCode stageCode tipCode W R X P Y S e h f
      rootDefault tailDefault rootCodes tailCodes rootParams tailParams
      rootDomain tailDomain rootRuleGraph hullGraph hullTable
      traceMap δ θ τ rootAllowed stageAllowed C U V seed targetSeed κ : M.Domain}
    (hω : M.IsOmega ω)
    (hW : M.TransitiveSet W) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S)
    (first : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode tipCode X Y h)
    (terminal : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode tipCode W Y f)
    (branch : It_comp_d e h f)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (hωW : M.mem ω W) (hωX : M.mem ω X)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (stagePair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (stageUnion : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (trace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP Z)) ω W X e traceMap δ θ τ
      rootAllowed stageAllowed C U V)
    (stageDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph V κ)
    (seedMem : M.mem seed V)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (tailFixed : Rd_entry_d κ κ h) :
    ∃ tipDomain tipGraph A B H J x,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph tipDomain Y ∧
      M.mem A U ∧ M.mem B V ∧ M.MemberSubset B seed ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable rootRuleGraph A H ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable tipGraph targetSeed J ∧
      M.mem x H ∧ Rd_entry_d x κ f ∧ M.mem κ J ∧
      (M.mem x A ∨ ∃ n t s s' p q,
        M.mem n ω ∧ M.mem t hullTable ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n H ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n J ∧
        M.mem s W ∧ Rd_entry_d s s' f ∧ M.mem p W ∧ Rd_entry_d p q f ∧
        (kp_pair_l (ZF.modelsKP Z)).Codes p t s ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph ∧
        (kp_pair_l (ZF.modelsKP Z)).Codes q t s' ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q κ tipGraph) := by
  obtain_dep ⟨A, B, hA, hB, Bseed, firstSeedImage⟩ :=
    js_old_root_thick_seed_inside_stage_seed_l Z hω hW hX root stage first trace seedMem
  obtain_dep ⟨_, _, H, _, chain, chainZero, chainStep, chainUnion, rootHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := hullTable) rootRule.graph ((trace.sourceSpec A).mp hA).1
  have firstRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph e := js_old_root_first_leg_rows_l Z hω root stage first rootRule tailRule
    rootTailDefault tailFunctional
  obtain_dep ⟨G, firstHullImage, stageHull⟩ :=
    js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z first.1 rootRule.graph tailRule.graph
      rootRule.params rootRule.domain firstRows firstSeedImage rootHull
  have κG := stageDef.2 B hB G stageHull
  obtain_dep ⟨x, xH, xκ⟩ := (firstHullImage κ).mp κG
  have terminalEntry : Rd_entry_d x κ f := (branch.2 x κ).mpr ⟨κ, xκ, tailFixed⟩

  have stageFinite : ∀ s, M.mem s tailParams →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X :=
    fun s hs => (tailRule.params s).mp hs
  obtain_dep ⟨tipDomain, tipGraph, _, tipGraphFn, _, tailRows⟩ :=
    js_old_root_selected_reflected_tail_rows_l Z hω hX hY stage tip tail tailRule
      hωX stagePair stageUnion tailRule.domain tailRule.graph stageFinite
  obtain_dep ⟨_, _, G₀, _, _, _, _, _, stageHull₀⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := hullTable) tailRule.graph ((trace.targetSpec seed).mp seedMem).1
  obtain_dep ⟨J, tailHullImage, tipHull⟩ :=
    js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z tail.1 tailRule.graph tipGraphFn
      tailRule.params tailRule.domain tailRows seedImage stageHull₀
  have GG₀ := stageHull.2.2.2 G₀ (fun b hb => stageHull₀.1 b (Bseed b hb)) stageHull₀.2.2.1

  have terminalRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph tipGraph f :=
    js_old_root_terminal_graph_reflection_rows_l Z hω hW hX hY root stage tip
      first tail rootRule tailRule rootTailDefault tailFunctional hωW hωX
      rootPair rootUnion stagePair stageUnion branch tailRows
  obtain_dep ⟨E, ranks, _, EH, xE, _, proofRows⟩ :=
    ZF.fc_chain_proof_l (kp_pair_l (ZF.modelsKP Z)) Z hω chain chainZero chainStep chainUnion x xH
  refine ⟨tipDomain, tipGraph, A, B, H, J, x, tipGraphFn, hA, hB, Bseed, firstSeedImage,
    rootHull, tipHull, xH, terminalEntry, ?_⟩
  rcases proofRows x xE with xA | ⟨j, p, _, row⟩
  · have κB := (firstSeedImage κ).mpr ⟨x, xA, xκ⟩
    have κTarget := (seedImage κ).mpr ⟨κ, Bseed κ κB, tailFixed⟩
    exact ⟨tipHull.1 κ κTarget, Or.inl xA⟩
  · obtain_dep ⟨n, s, t, hn, hs, ht, hp, px, _⟩ := row
    have hsH := hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) EH
    have hsW := hsH.mono_target_l (kp_pair_l (ZF.modelsKP Z)) rootHull.2.1
    obtain_dep ⟨finiteMem, codeMem, valueBound⟩ :=
      js_skolem_finite_source_inputs_of_pair_union_l Z hω hW rootPair rootUnion hωW rootRule
    have sW := finiteMem hn hsW
    have pW := codeMem hn ht hsW hp
    obtain_dep ⟨D, hD, bound⟩ := valueBound hn hsW
    obtain_dep ⟨s', ss', hs'Y, align⟩ :=
      js_old_root_terminal_finite_tuple_l Z hω hW hY root tip terminal hωW hn hsW sW hD bound
    have hs'J : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n J := by
      refine ⟨hs'Y.1, hs'Y.2.1, ?_⟩
      intro i hi
      obtain_dep ⟨a, ha, ia⟩ := hsH.2.2 i hi
      obtain_dep ⟨b, hb, ab⟩ := first.1.1.2.2 a (rootHull.2.1 a ha)
      obtain_dep ⟨c, _, bc⟩ := tail.1.1.2.2 b hb
      have bG := (firstHullImage b).mpr ⟨a, ha, ab⟩
      have cJ := (tailHullImage c).mpr ⟨b, GG₀ b bG, bc⟩
      exact ⟨c, cJ, align i a c ia ((branch.2 a c).mpr ⟨b, ab, bc⟩)⟩
    obtain_dep ⟨q, hq, qκ⟩ := terminalRows hn ht hsW hs'Y align hp px terminalEntry
    obtain_dep ⟨q', _, pq'⟩ := terminal.1.1.2.2 p pW
    have fixedLabel := js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hW hY
      root tip terminal rootRule hωW rootPair rootUnion t ht
    have hq' := (terminal.kpair_l Z hω hW hY root tip pq' fixedLabel ss').mp hp
    have pq : Rd_entry_d p q f := ((kp_pair_l (ZF.modelsKP Z)).unique hq' hq) ▸ pq'
    exact ⟨tipHull.2.2.1 κ ⟨n, s', t, q, hn, hs'J, ht, hq, qκ⟩,
      Or.inr ⟨n, t, s, s', p, q, hn, ht, hsH, hs'J, sW, ss', pW, pq, hp, px, hq, qκ⟩⟩

/-- The actual phalanx maps supply the typed branch square. The finite
    Skolem domain producer gives an original terminal preimage at the same
    critical point, which the existing critical-point theorem excludes. -/
theoremₛ js_local_core_weasel_old_root_fixed_skolem_domain_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable collapseTable
      terminalNode f rootCode W R tipCode Y S s i p e h κ image stageCode X P
      rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodes tailParams tailDomain hullGraph hullTable
      traceMap δ θ τ rootAllowed stageAllowed C U V seed targetSeed : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (hW : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (hY : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stage : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (hX : M.TransitiveSet X)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (hωW : M.mem ω W) (hωX : M.mem ω X)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (stagePair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (stageUnion : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (trace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP Z)) ω W X e traceMap δ θ τ
      rootAllowed stageAllowed C U V)
    (stageDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph V κ)
    (seedMem : M.mem seed V)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed) : False := by
  have first := maps.typed zero s e rootCode W R stageCode X P
    start.first_map rootRow stageRow root.1 stage.1
  have tail := maps.typed s terminalNode h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stage.1 tip.1
  have terminal := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow root.1 tip.1
  have commute := maps.commute zero s terminalNode e h f
    start.first_map start.tail_map terminalMap
  have branch : It_comp_d e h f := by
    refine ⟨terminal.1.1.1.1, fun x z => ⟨?_, ?_⟩⟩
    · intro xz
      obtain_dep ⟨y, hy, xy⟩ := first.1.1.2.2 x
        (terminal.1.1.input_mem_of_pairMember xz)
      obtain_dep ⟨z', _, yz⟩ := tail.1.1.2.2 y hy
      have same := terminal.1.1.1.2 x z' z (commute x y z' xy yz) xz
      exact ⟨y, xy, same ▸ yz⟩
    · rintro ⟨y, xy, yz⟩
      exact commute x y z xy yz
  obtain_dep ⟨_, _, _, _, _, _, x, _, _, _, _, _, _, _, _, edge, _, _⟩ :=
    js_old_root_fixed_skolem_domain_l Z maps.omega hW hX hY root stage tip first tail terminal
      branch rootRule tailRule rootTailDefault tailFunctional hωW hωX rootPair rootUnion
      stagePair stageUnion trace stageDef seedMem seedImage tailFixed
  exact js_local_core_weasel_critical_not_in_range_l Z maps.omega hW hY root tip terminal
    terminalCritical ⟨x, edge⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
