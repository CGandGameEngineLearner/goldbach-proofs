import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootShortCofinalSource


/-! # Lemma 6.1：原首腿支撑和共同厚端点

对原阶段的种子截迹，用同一首用扩张子的支撑控制枚举域。阶段内截取这张图，
由最短性给出严格跨越所需的共尾长度界。若候选点本身是首腿临界点，则还可
沿对侧原树把低段的厚壳交送到共同终点，用同一原 owner 排除该分支。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}} (zfc : M.Models ZFC)

/-- Keep the enumerated seed values below the endpoint and fill the other
    indices with a point of the endpoint. Bounded choice in the actual stage
    makes the resulting cofinal graph a member of that stage. -/
private theoremₛ js_old_root_stage_cofinal_map_of_seed_cut_l
    {ω stageCode X P index ceiling C enumeration y : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω X P)
    (indexX : M.mem index X) (yX : M.mem y X)
    (enumerationX : M.mem enumeration X) (enumFn : Fn0_d index ceiling enumeration)
    (seedRead : ∀ z, M.mem z ceiling →
      (M.mem z C ↔ ∃ i, Rd_entry_d i z enumeration))
    (ceilingOrdinal : M.IsOrdinal ceiling)
    (endpoint : y = ceiling ∨ M.mem y ceiling) (acc : Oc_acc_d C y) :
    ∃ s, M.mem s X ∧ Js_cofinal_map_d s index y := by
  obtain_dep ⟨dummy, dummyY, _⟩ := acc.1
  let φ : BinarySchema 2 := {
    code := closedₛ .disj (rd_entry0_m (.bound 1) .newest (.bound 3))
      (.neg (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 2) .newest (.bound 4)))) }
  let ρ : Env M 2 := ⟨Fin.cases y (fun _ => enumeration), fun _ => y⟩
  have read i z : φ.denote ρ i z ↔ Rd_entry_d i z enumeration ∨
      ¬ (∃ w, M.mem w y ∧ Rd_entry_d i w enumeration) := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l zfc).1] <;> rfl
  have total : ∀ i, M.mem i index → ∃ z, M.mem z y ∧ φ.denote ρ i z := by
    intro i _
    by_cases hit : ∃ w, M.mem w y ∧ Rd_entry_d i w enumeration
    · obtain_dep ⟨z, zy, iz⟩ := hit
      exact ⟨z, zy, (read i z).mpr (Or.inl iz)⟩
    · exact ⟨dummy, dummyY, (read i dummy).mpr (Or.inr hit)⟩
  obtain_dep ⟨s, sX, sFn, sRead⟩ := sc_uniform_source_l (ZFC.models_zf_l zfc) hω hX stage theory φ
    (by
      simp only [schema_read, φ]
      exact .disj (rd_entry0_delta_l ..) (.neg (.existsMem _ (rd_entry0_delta_l ..))))
    ρ (Fin.cases yX (fun _ => enumerationX)) indexX yX total
  refine ⟨s, sX, sFn, ?_⟩
  intro b by'
  obtain_dep ⟨z, zy, bz, zC⟩ := acc.2 b by'
  have zCeiling := endpoint.elim (fun eq => eq ▸ zy)
    (fun lt => ceilingOrdinal.transitive y lt z zy)
  obtain_dep ⟨i, iz⟩ := (seedRead z zCeiling).mp zC
  have iIndex := (enumFn.bound_l iz).1
  obtain_dep ⟨value, _, ivalue⟩ := sFn.2.1 i iIndex
  rcases (read i value).mp (sRead i value ivalue) with retained | missed
  · have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l zfc)) enumFn).1.2 i value z retained iz
    exact ⟨i, iIndex, z, zy, same ▸ ivalue, bz⟩
  · exact (missed ⟨z, zy, iz⟩).elim

/-- Use the support of the actual first ultrapower to bound the index of the
    original stage seed enumeration. Its internal cut at the strict crossing
    bounds the shortest cofinality there. Round 118 consumes that bound on
    the same branch and uses the original terminal owner. -/
theoremₛ js_local_core_old_root_first_divergence_native_cofinal_length_l
    {ω zero one β treeTable modelTable mapTable extenderTable collapseTable terminalNode
      f rootCode W R tipCode Y S s i p e h stageCode X P τ κ firstCrit firstCritImage
      activeOwnerCode activeOwner activeOwnerRel ownerAlphabet rootAlphabet length F
      supportTuple supportMeasure coordinate index height stageAllowed C ceiling enumeration
      owner ownerImageSet cut imageCut : M.Domain}
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l zfc) ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable) (tip : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) tipCode Y S)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P) (hX : M.TransitiveSet X)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e firstCrit firstCritImage)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) activeOwnerCode activeOwner activeOwnerRel)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ω ownerAlphabet activeOwner activeOwnerRel)
    (rootSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ω rootAlphabet W R)
    (active : It_active_d (ZFC.models_zf_l zfc) ω activeOwnerCode rootCode stageCode e p)
    (payload : It_payload_d p firstCrit length F)
    (supportRow : Rd_entry_d supportTuple supportMeasure F)
    (indexRow : Rd_entry_d coordinate index supportTuple)
    (stageTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω X P)
    (heightOrdinal : M.IsOrdinal height)
    (stageSeed : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) height τ stageAllowed C)
    (ceilingSeed : M.mem ceiling C)
    (enumerationX : M.mem enumeration X) (enumFn : Fn0_d index ceiling enumeration)
    (seedRead : ∀ z, M.mem z ceiling →
      (M.mem z C ↔ ∃ j, Rd_entry_d j z enumeration))
    (τOrdinal : M.IsOrdinal τ) (κLimit : M.IsLimitOrdinal κ)
    (lowAbove : ∃ a y, M.mem a τ ∧ Rd_entry_d a y e ∧ M.mem κ y)
    (seedAtCrossing : ∀ b y, M.mem b τ → M.IsLimitOrdinal b →
      Rd_entry_d b y e → M.mem κ y →
      (∀ a a', M.mem a b → Rd_entry_d a a' e → M.mem a' κ) →
      (y = ceiling ∨ M.mem y ceiling) ∧ Oc_acc_d C y)
    (tailFixed : Rd_entry_d κ κ h)
    (ownerTransitive : M.TransitiveSet owner) (cutOwner : M.mem cut owner)
    (cutEdge : Rd_entry_d cut imageCut f) (κBelowImageCut : M.mem κ imageCut)
    (ownerImage : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) f owner ownerImageSet) (κNotImage : ¬ M.mem κ ownerImageSet) :
    False := by
  have first := maps.typed zero s e rootCode W R stageCode X P
    start.first_map rootRow stageRow root.1 stage.1
  obtain_dep ⟨loc, agree, actual⟩ := active.read_l (ZFC.models_zf_l zfc) ownerSource rootSource
    ownerModel root stage hX payload
  have lengthOrdinal := (loc.ordinals_l (ZF.modelsKP (ZFC.models_zf_l zfc)) ownerSource.transitive ownerSource.code).2
  obtain_dep ⟨_, firstInOwner, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ownerSource.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_, ownerAtCrit⟩ := ownerSource.rebase_l firstInOwner
    (firstCritical.ordinal.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l (ZFC.models_zf_l zfc) ownerSource.omega ownerSource.transitive ownerModel
      ownerSource.theory firstInOwner firstCritical.ordinal)
  obtain_dep ⟨_, source⟩ := agree.subset_l.alphabet_l (ZFC.models_zf_l zfc) ownerAtCrit rootSource firstCritical.ordinal
  have reverse : Ea_agree_d ω firstCrit W activeOwner :=
    fun n D A hn hd sub => (agree n D A hn hd sub).symm
  have powers := js_phalanx_owner_finite_powers_l (ZFC.models_zf_l zfc) ownerSource loc
  have family := (loc.measures_l (ZFC.models_zf_l zfc) ownerSource.omega (ownerAtCrit.read_source_l (ZFC.models_zf_l zfc))
    ownerAtCrit.code ownerAtCrit.theory powers).transfer_l agree
  have coherent := (loc.coherent_l (ZFC.models_zf_l zfc) (ownerAtCrit.read_source_l (ZFC.models_zf_l zfc)) ownerAtCrit.code).transfer_l (ZFC.models_zf_l zfc) agree
  have atoms := loc.atoms_l (ZFC.models_zf_l zfc) (ownerAtCrit.read_source_l (ZFC.models_zf_l zfc)) ownerAtCrit.code
  have normal := (loc.normal_l (ZFC.models_zf_l zfc) (ownerAtCrit.read_source_l (ZFC.models_zf_l zfc)) ownerAtCrit.code).transfer_l
    (ZFC.models_zf_l zfc) ownerAtCrit source reverse.subset_l
  have support := actual.support_l (ZFC.models_zf_l zfc) source family coherent atoms normal
    firstCritical.ordinal lengthOrdinal root stage firstCritical.image
  obtain_dep ⟨_, _, _, tupleFn, _, _⟩ := family.measure supportTuple supportMeasure supportRow
  have indexBound : M.mem index firstCritImage := support index (tupleFn.bound_l indexRow).2
  have indexX := hX firstCritImage (first.1.1.output_mem_of_pairMember firstCritical.image) index indexBound
  have ceilingOrdinal := heightOrdinal.mem (stageSeed.1.1 ceiling ceilingSeed)
  refine js_local_core_old_root_first_divergence_short_cofinal_crossing_l zfc
    maps start terminalMap rootRow root source.transitive tipRow tip stageRow stage hX
    firstCritical source.theory τOrdinal κLimit lowAbove ?_ tailFixed ownerTransitive
    cutOwner cutEdge κBelowImageCut ownerImage κNotImage
  intro b y bτ bLimit byImage gap below ν inside
  obtain_dep ⟨endpoint, acc⟩ := seedAtCrossing b y bτ bLimit byImage gap below
  obtain_dep ⟨graph, graphX, cofinal⟩ :=
    js_old_root_stage_cofinal_map_of_seed_cut_l zfc maps.omega hX stage stageTheory
      indexX (first.1.1.output_mem_of_pairMember byImage)
      enumerationX enumFn seedRead ceilingOrdinal endpoint acc
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l zfc)) inside.ordinal (firstCritical.ordinal_image.mem indexBound)
    with same | short | long
  · exact same.symm ▸ indexBound
  · exact firstCritical.ordinal_image.transitive index indexBound ν short
  · exact (inside.least index graph long graphX cofinal).elim

/-- When the candidate is the first critical point, the opposing original
    branch with larger critical point fixes it. The two original thick traces
    identify the terminal thick-hull intersection, so the moving branch has
    an actual terminal preimage, in conflict with the original owner. -/
theoremₛ js_local_core_old_root_critical_crossing_of_common_thick_tip_l
    {ω zero one β treeTable modelTable mapTable extenderTable collapseTable terminalNode
      f rootCode W R tipCode Y S s i p e h stageCode X P τ κ firstCritImage
      otherZero otherLength otherTreeTable otherModelTable otherMapTable otherExtenderTable
      otherTip g otherCrit otherCritImage
      traceF traceG δ θ rootAllowed tipAllowed seedF seedG U V
      rootDefault rootCodes rootParams rootDomain rootGraph hullTable
      tipDefault tipCodes tipParams tipDomain tipGraph owner ownerImageSet cut imageCut : M.Domain}
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l zfc) ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (hW : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tip : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) tipCode Y S) (hY : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e κ firstCritImage)
    (τOrdinal : M.IsOrdinal τ)
    (lowAbove : ∃ a y, M.mem a τ ∧ Rd_entry_d a y e ∧ M.mem κ y)
    (otherTree : It_tree_core_d (ZFC.models_zf_l zfc) ω rootCode otherLength otherTreeTable
      otherModelTable otherMapTable otherExtenderTable)
    (otherEmpty : ∀ x, ¬ M.mem x otherZero)
    (otherTerminalMap : It_map_d otherMapTable otherZero otherTip g)
    (otherTipRow : Rd_entry_d otherTip tipCode otherModelTable)
    (otherCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W g otherCrit otherCritImage)
    (κBelowOtherCrit : M.mem κ otherCrit)
    (leftTrace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W Y f traceF δ θ τ
      rootAllowed tipAllowed seedF U V)
    (rightTrace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W Y g traceG δ θ τ
      rootAllowed tipAllowed seedG U V)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootGraph)
    (tipRule : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω tipCode Y tipDefault tipCodes tipParams hullTable tipDomain tipGraph)
    (leftDefault : Rd_entry_d rootDefault tipDefault f)
    (rightDefault : Rd_entry_d rootDefault tipDefault g)
    (tipFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω tipCode Y tipDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω tipCode Y tipDefault a i s z → y = z)
    (rootLow : ∀ a, M.mem a τ → Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W hullTable rootGraph U a)
    (ownerTransitive : M.TransitiveSet owner) (cutOwner : M.mem cut owner)
    (cutEdge : Rd_entry_d cut imageCut f) (κBelowImageCut : M.mem κ imageCut)
    (ownerImage : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) f owner ownerImageSet) (κNotImage : ¬ M.mem κ ownerImageSet) :
    False := by
  have first := maps.typed zero s e rootCode W R stageCode X P
    start.first_map rootRow stageRow root.1 stage.1
  have terminal := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow root.1 tip.1
  have competitor := otherTree.diagram.elementary otherZero otherTip g
    rootCode W R tipCode Y S otherTerminalMap (otherTree.root otherZero otherEmpty)
    otherTipRow root.1 tip.1
  have κτ : M.mem κ τ := by
    obtain_dep ⟨a, y, aτ, ay, κy⟩ := lowAbove
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l zfc)) (τOrdinal.mem aτ) firstCritical.ordinal
      with equal | small | large
    · exact equal ▸ aτ
    · have same := first.1.1.1.2 a y a ay (firstCritical.fixed a small)
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) κ (firstCritical.ordinal.transitive a small κ (same ▸ κy))).elim
    · exact τOrdinal.transitive a aτ κ large
  obtain_dep ⟨rootDef, rootRead, _⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc)
    (ω := ω) (T := hullTable) (U := U) rootRule.graph
  obtain_dep ⟨tipDef, tipRead, _⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc)
    (ω := ω) (T := hullTable) (U := V) tipRule.graph
  have defImage {map trace seed : M.Domain}
      (arrow : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode tipCode W Y map)
      (thickTrace : Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W Y map trace δ θ τ
        rootAllowed tipAllowed seed U V)
      (defaultEdge : Rd_entry_d rootDefault tipDefault map) : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) map rootDef tipDef := by
    have rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W Y hullTable rootGraph tipGraph map := by
      intro n t s s' p x y hn ht hs hs' align hp px xy
      exact js_old_root_first_leg_rows_l (ZFC.models_zf_l zfc) maps.omega root tip arrow
        rootRule tipRule defaultEdge tipFunctional hn ht hs hs' align hp px xy
    exact js_thick_def_iteration_image_l (ZFC.models_zf_l zfc) maps.omega hW hY root tip thickTrace.ordinalMap
      arrow thickTrace.agrees thickTrace.δX thickTrace.θY thickTrace.sourceSpec thickTrace.targetSpec
      thickTrace.sourceFilter thickTrace.targetFilter thickTrace.strong thickTrace.continuous
      thickTrace.allowed rootRule.graph tipRule.graph rootRule.params rootRule.domain rows
      rootRead tipRead
  have tipMember := (defImage competitor rightTrace rightDefault κ).mpr
    ⟨κ, (rootRead κ).mpr (rootLow κ κτ), otherCritical.fixed κ κBelowOtherCrit⟩
  obtain_dep ⟨a, _, aκ⟩ := (defImage terminal leftTrace leftDefault κ).mp tipMember
  have missed := js_old_root_owner_image_global_row_miss_of_bound_l (ZFC.models_zf_l zfc) maps.omega root tip
    terminal ownerTransitive cutOwner cutEdge κBelowImageCut ownerImage κNotImage
  exact missed ⟨a, aκ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
