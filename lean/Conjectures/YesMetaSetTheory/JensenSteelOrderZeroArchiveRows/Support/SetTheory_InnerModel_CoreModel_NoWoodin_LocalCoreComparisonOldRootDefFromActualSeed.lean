import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonCandidateTerminalPredecessor
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.ThickDefComparison
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_CoverWeaselCriticalDefinability


/-!
# Actual-seed `Def` readback for the old-root comparison

The original `Js_thick_def_member_d` predicate is used unchanged.  A low
witness fixed by the common initial trace is transported to the actual first
non-root stage by `js_thick_def_iteration_image_l`.  The first-leg rows are
produced from the two original Skolem rules on their canonical labels.

The critical point of the first leg is treated separately.  Under the same
actual trace and filter data, `js_weasel_first_moved_omitted_l` shows that it
is omitted from the target thick range hull, hence cannot be the low fixed
witness used by the readback.  The final consumer therefore starts from a
row of the first divergence which is low, tail-fixed, root-definable, and
missed by the terminal root map.  It does not assume that the candidate root
has won.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The actual common-trace and thick-filter data needed to move the original
    `Def` intersection along the first old-root leg.  No conclusion about the
    terminal root is part of this record. -/
structure Js_old_root_def_trace_d
    (Ip : kpair_convention_l.Interpretation M)
    (ω X Y e i δ θ τ rootAllowed stageAllowed C U V : M.Domain) : Prop where
  ordinalMap : M.IsCofinalOrdinalSequence Ip i δ θ
  agrees : ∀ a b, M.PairMember Ip a b i → M.PairMember Ip a b e
  δX : M.MemberSubset δ X
  θY : M.MemberSubset θ Y
  sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d Ip X δ τ rootAllowed A
  targetSpec : ∀ A, M.mem A V ↔ Js_thick_d Ip Y θ τ stageAllowed A
  sourceFilter : FilterZF.IsFilter_d (ℳ := M) X U
  targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V
  strong : Js_strong_thick_d Ip δ τ rootAllowed C
  continuous : ∀ a b, M.mem a C → M.IsCofinality Ip τ a → M.PairMember Ip a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember Ip x z i ∧ M.mem y z
  allowed : ∀ a b, M.mem a C → M.PairMember Ip a b i → M.mem b stageAllowed

/-- The original root and first-stage Skolem rules give full first-leg row
    transport on their shared canonical labels. -/
theoremₛ js_old_root_first_leg_rows_l
    {ω rootCode stageCode W Rroot X Pstage e
      rootDefault tailDefault rootCodes tailCodes rootParams tailParams
      rootDomain tailDomain rootRuleGraph hullGraph hullTable : M.Domain}
    (hω : M.IsOmega ω)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W Rroot) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X Pstage)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z) :
    Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph e := by
  intro n t s s' p x y hn ht hs hs' align hp px xy
  exact js_skolem_hull_rows_on_canonical_labels_unique_existence_l Z hω
    rootModel stageModel firstArrow rootRule tailRule
    (Selected := hullTable) (A := W) (fun _ ht => ht) (fun _ hx => hx)
    rootTailDefault tailFunctional hn ht hs hs' align hp px xy

/-- Membership in the original thick `Def` intersection implies membership in
    every hull of a thick seed joined with the ordinal segment below the
    witness.  This is the bridge used by the critical-point obstruction. -/
theoremₛ js_old_root_thick_def_to_weasel_def_l
    {ω X T K D U μ : M.Domain}
    (hω : M.IsOmega ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (seedSubset : ∀ A, M.mem A U → M.MemberSubset A X)
    (defμ : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ) :
    Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ := by
  refine ⟨defμ.1, ?_⟩
  intro A hA B H union hull
  obtain_dep ⟨_, _, H_A, _, _, _, _, _, hullA⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := T) graph (seedSubset A hA)
  have AH : M.MemberSubset A H := by
    intro x hx
    exact hull.1 x ((union x).mpr (Or.inl hx))
  have sub : M.MemberSubset H_A H := hullA.2.2.2 H AH hull.2.2.1
  exact sub μ (defμ.2 A hA H_A hullA)

/-- A root `Def` witness at a low point fixed by the actual common trace is a
    real `Def` witness at the first non-root stage.  The proof constructs both
    original `Def` sets and applies the existing iteration-image theorem; no
    `stageDefOfRootDef` premise is introduced. -/
theoremₛ js_old_root_stage_def_of_root_def_fixed_l
    {ω rootCode stageCode W Rroot X Pstage e traceMap δ θ τ
      rootAllowed stageAllowed C U V
      rootDefault tailDefault rootCodes tailCodes rootParams tailParams
      rootDomain tailDomain rootRuleGraph hullGraph hullTable κ : M.Domain}
    (hω : M.IsOmega ω)
    (rootTransitive : M.TransitiveSet W) (stageTransitive : M.TransitiveSet X)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W Rroot) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X Pstage)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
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
    (κδ : M.mem κ δ)
    (traceFixedκ : M.PairMember (kp_pair_l (ZF.modelsKP Z)) κ κ traceMap)
    (rootDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable rootRuleGraph U κ) :
    Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph V κ := by
  have rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph e := by
    intro n t s s' p x y hn ht hs hs' align hp px xy
    exact js_old_root_first_leg_rows_l Z hω rootModel stageModel firstArrow
      rootRule tailRule rootTailDefault tailFunctional hn ht hs hs' align hp px xy
  obtain_dep ⟨rootDefSet, defRoot, _⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
    (ω := ω) (T := hullTable) (U := U) rootRule.graph
  obtain_dep ⟨stageDefSet, defStage, _⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
    (ω := ω) (T := hullTable) (U := V) tailRule.graph
  have image := js_thick_def_iteration_image_l Z
    (ω := ω) (c := rootCode) (d := stageCode) (R := Rroot) (S := Pstage)
    (i := traceMap) (e := e) (X := W) (Y := X)
    (δ := δ) (θ := θ) (τ := τ)
    (sourceAllowed := rootAllowed) (targetAllowed := stageAllowed)
    (C := C) (U := U) (V := V)
    (T := hullTable) (D := rootDomain) (F := rootParams)
    (K := rootRuleGraph) (D' := tailDomain) (K' := hullGraph)
    (P := rootDefSet) (Q := stageDefSet)
    hω rootTransitive stageTransitive rootModel stageModel
    trace.ordinalMap firstArrow trace.agrees trace.δX trace.θY
    trace.sourceSpec trace.targetSpec trace.sourceFilter trace.targetFilter
    trace.strong trace.continuous trace.allowed
    rootRule.graph tailRule.graph rootRule.params rootRule.domain rows defRoot defStage
  have _κW : M.mem κ W := trace.δX κ κδ
  have firstFixed : M.PairMember (kp_pair_l (ZF.modelsKP Z)) κ κ e := trace.agrees κ κ traceFixedκ
  have stageMem : M.mem κ stageDefSet :=
    (image κ).mpr ⟨κ, (defRoot κ).mpr rootDef, firstFixed⟩
  exact (defStage κ).mp stageMem

/-- The critical point of the actual first leg is not a low fixed witness.
    Under the same trace and filter data it is omitted from the target thick
    range hull, so the original critical-point `stageDefOfRootDef` route
    cannot be repaired by fixed-point transport. -/
theoremₛ js_old_root_critical_not_stage_def_l
    {ω rootCode stageCode W Rroot X Pstage e traceMap δ θ τ
      rootAllowed stageAllowed C U V
      rootDefault tailDefault rootCodes tailCodes rootParams tailParams
      rootDomain tailDomain rootRuleGraph hullGraph hullTable κ κImage : M.Domain}
    (hω : M.IsOmega ω)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W Rroot) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X Pstage)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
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
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κImage) :
    ¬ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph V κ := by
  have rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph e := by
    intro n t s s' p x y hn ht hs hs' align hp px xy
    exact js_old_root_first_leg_rows_l Z hω rootModel stageModel firstArrow
      rootRule tailRule rootTailDefault tailFunctional hn ht hs hs' align hp px xy
  obtain_dep ⟨_, _, _, _, _, _, omitted⟩ :=
    js_weasel_first_moved_omitted_l Z
      (ω := ω) (c := rootCode) (d := stageCode) (R := Rroot) (S := Pstage)
      (i := traceMap) (e := e) (X := W) (Y := X)
      (δ := δ) (θ := θ) (τ := τ)
      (sourceAllowed := rootAllowed) (targetAllowed := stageAllowed)
      (C := C) (V := V)
      (T := hullTable) (D := rootDomain) (F := rootParams)
      (K := rootRuleGraph) (D' := tailDomain) (K' := hullGraph)
      (κ := κ) (κ' := κImage)
      hω rootModel stageModel trace.ordinalMap firstArrow trace.agrees
      trace.targetSpec trace.strong trace.continuous trace.allowed
      rootRule.graph tailRule.graph rootRule.params rootRule.domain rows critical
  intro defκ
  exact omitted (js_old_root_thick_def_to_weasel_def_l Z hω tailRule.graph
    (fun A hA => ((trace.targetSpec A).mp hA).1) defκ)

/-- A row outside the image of the source owner has no preimage in that owner
    under the actual terminal root map. -/
theoremₛ js_old_root_owner_image_row_miss_l
    {f A B row : M.Domain}
    (ownerImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f A B)
    (rowNotB : ¬ M.mem row B) :
    ¬ ∃ preimage, M.mem preimage A ∧ Rd_entry_d preimage row f := by
  rintro ⟨preimage, preimageA, entry⟩
  exact rowNotB ((ownerImage row).mpr ⟨preimage, preimageA, entry⟩)

/-- The hull-image half of the old-root contradiction with an explicit missed
    low witness.  This variant does not require the witness to be a critical
    point, so it can consume the low actual-seed readback above. -/
theoremₛ js_local_core_weasel_tail_hull_root_miss_l
    {ω tailCode tipCode X Y tailMap rootMap rootOwner
      seed targetSeed hull hullTable hullDomain hullDomain' hullSeq hullGraph
      hullGraph' sourceAllowed targetAllowed rootRangeSet κ : M.Domain}
    (hω : M.IsOmega ω)
    (tailArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω tailCode tipCode X Y tailMap)
    (tailFixed : Rd_entry_d κ κ tailMap)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph hullDomain X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph' hullDomain' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X hullSeq)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) hullDomain hullTable hullSeq)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph hullGraph' tailMap)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) tailMap seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph seed hull)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, M.mem x rootOwner ∧ Rd_entry_d x y rootMap)
    (rootMisses : ¬ ∃ x, M.mem x rootOwner ∧ Rd_entry_d x κ rootMap)
    (reflectionHullRange : M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) tailMap hull imageSet →
        Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable hullGraph' targetSeed imageSet →
        M.mem κ imageSet → M.mem κ rootRangeSet) :
    False := by
  obtain_dep ⟨imageSet, hullImage, targetHull⟩ :=
    js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z tailArrow.1 sourceGraph targetGraph
      tuples tableDomain rows seedImage sourceHull
  have κInImage : M.mem κ imageSet :=
    (hullImage κ).mpr ⟨κ, sourceDef.2 seed sourceSeedMem hull sourceHull, tailFixed⟩
  have κInRootRange := reflectionHullRange targetSeedMem imageSet hullImage
    targetHull κInImage
  exact rootMisses (rootRange κ κInRootRange)

/-- End-to-end actual-seed old-root contradiction from the first divergence.
    The low witness is root-definable and fixed by the common initial trace;
    its first-leg `Def` readback is constructed internally.  The terminal
    root misses it on the owner domain because the actual owner-predicate
    image omits the selected divergence row.  No candidate-root terminal conclusion is assumed. -/
theoremₛ js_local_core_weasel_old_root_first_divergence_actual_seed_l
    {ω zero one β treeTable modelTable mapTable extenderTable collapseTable terminalNode f
      rootCode W Rroot tipCode Y Rtip s i p e h stageCode X Pstage
      rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
      rootAllowed stageAllowed targetAllowed C U V traceMap δ θ τ
      A B seed targetSeed rootRangeSet κ : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W Rroot) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y Rtip) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X Pstage) (stageTransitive : M.TransitiveSet X)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (trace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP Z)) ω W X e traceMap δ θ τ
      rootAllowed stageAllowed C U V)
    (κδ : M.mem κ δ)
    (traceFixedκ : M.PairMember (kp_pair_l (ZF.modelsKP Z)) κ κ traceMap)
    (rootDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable rootRuleGraph U κ)
    (tailFixed : Rd_entry_d κ κ h)
    (ownerImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f A B)
    (κNotB : ¬ M.mem κ B)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceSeedMem : M.mem seed V)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, M.mem x A ∧ Rd_entry_d x y f)
    (reflectionHullRange : ∀ tipDomain' tipGraph' sourceHull',
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph' tipDomain' Y →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph seed sourceHull' →
      M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h sourceHull' imageSet →
        Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable tipGraph' targetSeed imageSet →
        M.mem κ imageSet → M.mem κ rootRangeSet) :
    False := by
  have firstArrow := maps.typed zero s e rootCode W Rroot stageCode X Pstage
    start.first_map rootRow stageRow rootModel.1 stageModel.1
  have tailArrow := maps.typed s terminalNode h stageCode X Pstage tipCode Y Rtip
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  have rootMisses : ¬ ∃ preimage, M.mem preimage A ∧ Rd_entry_d preimage κ f :=
    js_old_root_owner_image_row_miss_l Z ownerImage κNotB
  have sourceDef := js_old_root_stage_def_of_root_def_fixed_l Z
    (ω := ω) (rootCode := rootCode) (stageCode := stageCode)
    (W := W) (Rroot := Rroot) (X := X) (Pstage := Pstage)
    (e := e) (traceMap := traceMap) (δ := δ) (θ := θ) (τ := τ)
    (rootAllowed := rootAllowed) (stageAllowed := stageAllowed)
    (C := C) (U := U) (V := V)
    (rootDefault := rootDefault) (tailDefault := tailDefault)
    (rootCodes := rootCodes) (tailCodes := tailCodeSet)
    (rootParams := rootParams) (tailParams := tailTupleSpace)
    (rootDomain := rootDomain) (tailDomain := hullDomain)
    (rootRuleGraph := rootRuleGraph) (hullGraph := hullGraph)
    (hullTable := hullTable) (κ := κ)
    maps.omega rootTransitive stageTransitive rootModel stageModel firstArrow
    rootRule tailRule rootTailDefault tailFunctional trace κδ traceFixedκ rootDef
  have reflectedFinite : ∀ s', M.mem s' tailTupleSpace →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n X := by
    intro s' hs'
    obtain_dep ⟨n, hn, hfn⟩ := (tailRule.params s').mp hs'
    exact ⟨n, hn, hfn⟩
  obtain_dep ⟨tipDomain, tipGraph, _, tipGraphFn, _, tailRows⟩ :=
    js_old_root_selected_reflected_tail_rows_l Z maps.omega
      stageTransitive tipTransitive stageModel tipModel tailArrow tailRule
      hωX pair union tailRule.domain tailRule.graph reflectedFinite
  obtain_dep ⟨_, _, hull, _, _, _, _, _, sourceHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega (T := hullTable) tailRule.graph seedStage
  exact js_local_core_weasel_tail_hull_root_miss_l Z maps.omega
    (rootMap := f)
    tailArrow tailFixed tailRule.graph tipGraphFn tailRule.params tailRule.domain
    tailRows seedImage sourceHull sourceDef sourceSeedMem targetSeedMem
    rootRange rootMisses
    (fun targetSeedMem => reflectionHullRange tipDomain tipGraph hull tipGraphFn
      sourceHull targetSeedMem)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
