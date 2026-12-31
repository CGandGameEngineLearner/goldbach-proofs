import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.ComparisonSupport_CoverComparisonCofinalRestriction
import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootFixedSkolemDomainProduction


/-! # Lemma 6.1：原首腿的连续极限跨越

用原首腿源内的短共尾图排除源极限处严格越过候选点的情形。由同一首腿图
构造厚壳交所用的限制迹，把这个低参数的 Def 见证搬到实际阶段，再由
终点图的单射性识别固定 Skolem 实参消费者给出的原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (zfc : M.Models ZFC)

/-- At a first crossing at a source limit, a cofinal graph in the original
    root with index below the first critical point excludes a strict gap. -/
theoremₛ js_old_root_entry_at_continuous_limit_crossing_l
    {ω rootCode stageCode W R X P e firstCrit firstCritImage b κ s η : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode stageCode W X e)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e firstCrit firstCritImage)
    (bW : M.mem b W) (bLimit : M.IsLimitOrdinal b)
    (sW : M.mem s W) (cofinal : Js_cofinal_map_d s η b)
    (short : M.mem η firstCrit)
    (below : ∀ a a', M.mem a b → Rd_entry_d a a' e → M.mem a' κ)
    (reaches : ∀ b', Rd_entry_d b b' e → κ = b' ∨ M.mem κ b') :
    Rd_entry_d b κ e := by
  obtain_dep ⟨b', _, bb'⟩ := first.1.1.2.2 b bW
  rcases reaches b' bb' with equal | gap
  · exact equal.symm ▸ bb'
  · obtain_dep ⟨a, y, ab, ay, κy⟩ :=
      js_smap_continuous_of_internal_cofinal_map_l zfc hω hW hX root stage first
        firstCritical sW cofinal short bb' κ gap
    have imageLimit := (first.limit_l (ZFC.models_zf_l zfc) hω hW hX root stage bb').mp bLimit
    have κOrdinal := imageLimit.1.mem gap
    have κκ := κOrdinal.transitive y (below a y ab ay) κ κy
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) κ κκ).elim

/-- Restrict the original graph at the given image of the source height.
    Internal short cofinal graphs give continuity at the height and at
    the points of the strong seed where the thick-hull proof needs it. -/
theoremₛ js_old_root_def_trace_of_internal_cofinal_maps_l
    {ω rootCode stageCode W R X P e firstCrit firstCritImage
      δ θ τ heightGraph heightLen rootAllowed stageAllowed C U V : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode stageCode W X e)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e firstCrit firstCritImage)
    (heightEntry : Rd_entry_d δ θ e) (heightLimit : M.IsLimitOrdinal δ)
    (heightGraphMem : M.mem heightGraph W)
    (heightCofinal : Js_cofinal_map_d heightGraph heightLen δ)
    (heightShort : M.mem heightLen firstCrit)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W δ τ rootAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) X θ τ stageAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) W U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) X V)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) δ τ rootAllowed C)
    (seedGraphs : ∀ a, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a →
      ∃ η s, M.mem s W ∧ Js_cofinal_map_d s η a ∧ M.mem η firstCrit)
    (allowed : ∀ a b, M.mem a C → Rd_entry_d a b e → M.mem b stageAllowed) :
    ∃ traceMap, Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W X e traceMap δ θ τ
      rootAllowed stageAllowed C U V := by
  obtain_dep ⟨traceMap, ordinalMap, restriction, _⟩ :=
    js_smap_ordinal_restriction_cofinal_l zfc hω hW hX root stage first firstCritical
      heightGraphMem heightCofinal heightLimit heightShort heightEntry
  have agrees (a b : M.Domain) (ab : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) a b traceMap) : Rd_entry_d a b e :=
    ((restriction.2 a b).mp ab).2
  have δW := first.1.1.input_mem_of_pairMember heightEntry
  have θX := first.1.1.output_mem_of_pairMember heightEntry
  exact ⟨traceMap, {
    ordinalMap := ordinalMap
    agrees := agrees
    δX := hW δ δW
    θY := hX θ θX
    sourceSpec := sourceSpec
    targetSpec := targetSpec
    sourceFilter := sourceFilter
    targetFilter := targetFilter
    strong := strong
    continuous := js_smap_restriction_seed_continuous_l zfc hω hW hX root stage
      first firstCritical ordinalMap restriction strong seedGraphs
    allowed := fun a b ha ab => allowed a b ha (agrees a b ab)
  }⟩

/-- The first crossing gives the actual image of the low root argument.
    Transport its Def witness through the resulting trace. The fixed
    Skolem arguments come from the same root argument on the branch square. -/
theoremₛ js_old_root_fixed_skolem_domain_of_continuous_limit_crossing_l
    {ω rootCode stageCode tipCode W R X P Y S e h f
      rootDefault tailDefault rootCodes tailCodes rootParams tailParams
      rootDomain tailDomain rootRuleGraph hullGraph hullTable
      δ θ τ rootAllowed stageAllowed C U V seed targetSeed
      firstCrit firstCritImage heightGraph heightLen b κ s η : M.Domain}
    (hω : M.IsOmega ω)
    (hW : M.TransitiveSet W) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (tip : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) tipCode Y S)
    (first : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode stageCode W X e)
    (tail : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω stageCode tipCode X Y h)
    (terminal : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode tipCode W Y f)
    (branch : It_comp_d e h f)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e firstCrit firstCritImage)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω stageCode X tailDefault a i s z → y = z)
    (hωW : M.mem ω W) (hωX : M.mem ω X)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (stagePair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (stageUnion : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (heightEntry : Rd_entry_d δ θ e) (heightLimit : M.IsLimitOrdinal δ)
    (heightGraphMem : M.mem heightGraph W)
    (heightCofinal : Js_cofinal_map_d heightGraph heightLen δ)
    (heightShort : M.mem heightLen firstCrit)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W δ τ rootAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) X θ τ stageAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) W U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) X V)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) δ τ rootAllowed C)
    (seedGraphs : ∀ a, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a →
      ∃ ν q, M.mem q W ∧ Js_cofinal_map_d q ν a ∧ M.mem ν firstCrit)
    (allowed : ∀ a b, M.mem a C → Rd_entry_d a b e → M.mem b stageAllowed)
    (lowCut : M.MemberSubset τ δ)
    (rootLow : ∀ x, M.mem x τ → Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W hullTable rootRuleGraph U x)
    (bτ : M.mem b τ) (bLimit : M.IsLimitOrdinal b)
    (sW : M.mem s W) (cofinal : Js_cofinal_map_d s η b)
    (short : M.mem η firstCrit)
    (below : ∀ a a', M.mem a b → Rd_entry_d a a' e → M.mem a' κ)
    (reaches : ∀ b', Rd_entry_d b b' e → κ = b' ∨ M.mem κ b')
    (seedMem : M.mem seed V)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) h seed targetSeed)
    (tailFixed : Rd_entry_d κ κ h) :
    Rd_entry_d b κ e ∧
    ∃ tipDomain tipGraph A B H J,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) tipGraph tipDomain Y ∧
      M.mem A U ∧ M.mem B V ∧ M.MemberSubset B seed ∧ Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) e A B ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W hullTable rootRuleGraph A H ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω Y hullTable tipGraph targetSeed J ∧
      M.mem b H ∧ Rd_entry_d b κ f ∧ M.mem κ J ∧
      (M.mem b A ∨ ∃ n t s₀ s' p q,
        M.mem n ω ∧ M.mem t hullTable ∧
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) s₀ n H ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) s' n J ∧
        M.mem s₀ W ∧ Rd_entry_d s₀ s' f ∧ M.mem p W ∧ Rd_entry_d p q f ∧
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))).Codes p t s₀ ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) p b rootRuleGraph ∧
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))).Codes q t s' ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) q κ tipGraph) := by
  obtain_dep ⟨traceMap, trace⟩ :=
    js_old_root_def_trace_of_internal_cofinal_maps_l zfc hω hW hX root stage first
      firstCritical heightEntry heightLimit heightGraphMem heightCofinal heightShort
      sourceSpec targetSpec sourceFilter targetFilter strong seedGraphs allowed
  have bW := trace.δX b (lowCut b bτ)
  have edge := js_old_root_entry_at_continuous_limit_crossing_l zfc hω hW hX root stage
    first firstCritical bW bLimit sW cofinal short below reaches
  have stageDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω X hullTable hullGraph V κ := by
    obtain_dep ⟨rootDefSet, defRoot, _⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc)
      (ω := ω) (T := hullTable) (U := U) rootRule.graph
    obtain_dep ⟨stageDefSet, defStage, _⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc)
      (ω := ω) (T := hullTable) (U := V) tailRule.graph
    have rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W X hullTable rootRuleGraph hullGraph e :=
      js_old_root_first_leg_rows_l (ZFC.models_zf_l zfc) hω root stage first
      rootRule tailRule rootTailDefault tailFunctional
    have image := js_thick_def_iteration_image_l (ZFC.models_zf_l zfc) hω hW hX root stage trace.ordinalMap
      first trace.agrees trace.δX trace.θY trace.sourceSpec trace.targetSpec
      trace.sourceFilter trace.targetFilter trace.strong trace.continuous trace.allowed
      rootRule.graph tailRule.graph rootRule.params rootRule.domain rows defRoot defStage
    exact (defStage κ).mp ((image κ).mpr ⟨b, (defRoot b).mpr (rootLow b bτ), edge⟩)
  obtain_dep ⟨tipDomain, tipGraph, A, B, H, J, x, graph, hA, hB, Bseed, seedEdge,
      rootHull, tipHull, xH, terminalX, κJ, args⟩ :=
    js_old_root_fixed_skolem_domain_l (ZFC.models_zf_l zfc) hω hW hX hY root stage tip first tail terminal
      branch rootRule tailRule rootTailDefault tailFunctional hωW hωX rootPair rootUnion
      stagePair stageUnion trace stageDef seedMem seedImage tailFixed
  have terminalB : Rd_entry_d b κ f := (branch.2 b κ).mpr ⟨κ, edge, tailFixed⟩
  have same : x = b := terminal.1.2 x b κ terminalX terminalB
  subst x
  exact ⟨edge, tipDomain, tipGraph, A, B, H, J, graph, hA, hB, Bseed, seedEdge,
    rootHull, tipHull, xH, terminalB, κJ, args⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
