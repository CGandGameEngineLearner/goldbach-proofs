import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootFixedSkolemDomainProduction


/-! # Lemma 6.1：原首腿的后继切口与阶段 Def

当低迹在一个源后继切口越过候选点时，搬运后继关系可确定原迹在该点的
精确像。这个像将源端的低 Def 实参搬入每个阶段厚壳。第 115 轮的
固定 Skolem 实参消费者随后沿原尾腿与终点图搬运。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The actual first leg preserves the successor relation between the two
    adjacent source rows. A point strictly above the lower image and at most
    the upper image is the upper image. -/
private theoremₛ js_old_root_trace_row_at_successor_crossing_l
    {ω rootCode stageCode W R X P e traceMap δ θ τ rootAllowed stageAllowed
      C U V a b κ : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (trace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP Z)) ω W X e traceMap δ θ τ
      rootAllowed stageAllowed C U V)
    (aδ : M.mem a δ) (bδ : M.mem b δ) (successor : M.SuccessorOf b a)
    (below : ∀ a', M.PairMember (kp_pair_l (ZF.modelsKP Z)) a a' traceMap → M.mem a' κ)
    (reaches : ∀ b', M.PairMember (kp_pair_l (ZF.modelsKP Z)) b b' traceMap → κ = b' ∨ M.mem κ b') :
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) b κ traceMap := by
  obtain_dep ⟨a', a'θ, aa'⟩ := trace.ordinalMap.isSetFunctionFromTo.2.2 a aδ
  obtain_dep ⟨b', _, bb'⟩ := trace.ordinalMap.isSetFunctionFromTo.2.2 b bδ
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω hW hX root stage first (n := 2)
    (KP.succ0_m .newest (.bound 1)) (by simp -implicitDefEqProofs)
    (KP.succ0_delta_l ..) ⟨Fin.cases b (fun _ => a), fun _ => a⟩
    ⟨Fin.cases b' (fun _ => a'), fun _ => a'⟩
    (Fin.cases (trace.agrees b b' bb') (fun _ => trace.agrees a a' aa'))
  simp only [KP.succ0_sat_l Z.1] at moved
  have successor' : M.SuccessorOf b' a' := moved.mp successor
  have equal : κ = b' := by
    rcases reaches b' bb' with eq | κb'
    · exact eq
    · have a'κ := below a' aa'
      rcases (successor' κ).mp κb' with κa' | same
      · have ordinal := trace.ordinalMap.isLimitOrdinal.1.mem a'θ
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) a' (ordinal.transitive κ κa' a' a'κ)).elim
      · have eq := Z.1.eq_of_same_members κ a' same
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) a' (eq ▸ a'κ)).elim
  exact equal.symm ▸ bb'

/-- A first crossing at a source successor below τ transports the root
    Def witness into every stage thick hull. Pull back each given seed
    separately and use the leastness of its original stage hull. -/
private theoremₛ js_old_root_stage_def_of_successor_crossing_l
    {ω rootCode stageCode W R X P e
      rootDefault tailDefault rootCodes tailCodes rootParams tailParams
      rootDomain tailDomain rootRuleGraph hullGraph hullTable
      traceMap δ θ τ rootAllowed stageAllowed C U V a b κ : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (trace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP Z)) ω W X e traceMap δ θ τ
      rootAllowed stageAllowed C U V)
    (τOrd : M.IsOrdinal τ) (lowCut : M.MemberSubset τ δ)
    (rootLow : ∀ x, M.mem x τ → Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable rootRuleGraph U x)
    (bτ : M.mem b τ) (successor : M.SuccessorOf b a)
    (below : ∀ a', M.PairMember (kp_pair_l (ZF.modelsKP Z)) a a' traceMap → M.mem a' κ)
    (reaches : ∀ b', M.PairMember (kp_pair_l (ZF.modelsKP Z)) b b' traceMap → κ = b' ∨ M.mem κ b') :
    Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph V κ := by
  have aτ := τOrd.transitive b bτ a successor.predecessor_mem
  have bκ := js_old_root_trace_row_at_successor_crossing_l Z hω hW hX root stage
    first trace (lowCut a aτ) (lowCut b bτ) successor below reaches
  have edge : Rd_entry_d b κ e := trace.agrees b κ bκ
  have rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph e :=
    js_old_root_first_leg_rows_l Z hω root stage first
    rootRule tailRule rootTailDefault tailFunctional
  refine ⟨first.1.1.output_mem_of_pairMember edge, ?_⟩
  intro B hB H hull
  obtain_dep ⟨A, D, hA, DB, seedImage⟩ :=
    js_thick_iteration_seed_pull_l Z hω hW hX root stage trace.ordinalMap first
      trace.agrees trace.δX trace.θY trace.sourceSpec trace.targetSpec trace.targetFilter
      trace.strong trace.continuous trace.allowed hB
  obtain_dep ⟨_, _, G, _, _, _, _, _, rootHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := hullTable) rootRule.graph ((trace.sourceSpec A).mp hA).1
  have bG := (rootLow b bτ).2 A hA G rootHull
  obtain_dep ⟨J, hullImage, stageHull⟩ :=
    js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z first.1 rootRule.graph tailRule.graph
      rootRule.params rootRule.domain rows seedImage rootHull
  have κJ := (hullImage κ).mpr ⟨b, bG, edge⟩
  exact stageHull.2.2.2 H (fun d hd => hull.1 d (DB d hd)) hull.2.2.1 κ κJ

/-- For a tail-fixed point at a successor crossing of the original trace,
    the stage Def proof supplies the actual fixed Skolem arguments on the
    same branch square, including the original parameter and row-code images. -/
theoremₛ js_old_root_fixed_skolem_domain_of_successor_crossing_l
    {ω rootCode stageCode tipCode W R X P Y S e h f
      rootDefault tailDefault rootCodes tailCodes rootParams tailParams
      rootDomain tailDomain rootRuleGraph hullGraph hullTable
      traceMap δ θ τ rootAllowed stageAllowed C U V seed targetSeed a b κ : M.Domain}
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
    (τOrd : M.IsOrdinal τ) (lowCut : M.MemberSubset τ δ)
    (rootLow : ∀ x, M.mem x τ → Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable rootRuleGraph U x)
    (bτ : M.mem b τ) (successor : M.SuccessorOf b a)
    (below : ∀ a', M.PairMember (kp_pair_l (ZF.modelsKP Z)) a a' traceMap → M.mem a' κ)
    (reaches : ∀ b', M.PairMember (kp_pair_l (ZF.modelsKP Z)) b b' traceMap → κ = b' ∨ M.mem κ b')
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
  have stageDef := js_old_root_stage_def_of_successor_crossing_l Z hω hW hX root stage
    first rootRule tailRule rootTailDefault tailFunctional trace τOrd lowCut rootLow
    bτ successor below reaches
  exact js_old_root_fixed_skolem_domain_l Z hω hW hX hY root stage tip first tail terminal
    branch rootRule tailRule rootTailDefault tailFunctional hωW hωX rootPair rootUnion
    stagePair stageUnion trace stageDef seedMem seedImage tailFixed

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
