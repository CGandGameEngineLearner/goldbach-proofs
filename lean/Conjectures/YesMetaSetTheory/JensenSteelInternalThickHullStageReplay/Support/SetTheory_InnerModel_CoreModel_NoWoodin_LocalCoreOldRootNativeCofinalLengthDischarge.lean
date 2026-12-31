import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootCofinalLengthFromNativeBound
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreWeaselFirstArrow.LocalCoreComparisonBranch


/-! # Lemma 6.1 的旧根等号分支

从原终点图截取原根全高以下的序数。终点高度界和初等性给出该截取的
共同共尾端点。原厚种子的局部连续性沿截取回读，再交给原终点的厚壳
值域排除。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Restrict the original arrow to the ordinal part of its source. The
    upper height bound on the target puts each ordinal image below Ω.
    The map is increasing, and each image is at least its source ordinal,
    so the restricted graph has supremum exactly Ω. -/
theoremₛ js_old_root_full_height_cofinal_restriction_l
    {ω c d W R Y S f Ω : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hY : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y f)
    (height : Ra_height_d Ω W) (limit : M.IsLimitOrdinal Ω)
    (noΩ : ¬ M.mem Ω Y) :
    ∃ q, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) q Ω Ω ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) q f Ω ∧
      M.MemberSubset Ω Y := by
  have sourceLow : M.MemberSubset Ω W := fun a ha => ((height a).mp ha).1
  have targetLow : M.MemberSubset Ω Y := fun a ha =>
    map.ordinal_mem_l Z hω hW hY root tip (sourceLow a ha) (limit.1.mem ha)
  obtain_dep ⟨q, restriction⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) f Ω
  have broadFn := restriction.isSetFunctionFromTo map.1.1 sourceLow
  have ordinalImage {a b : M.Domain} (ha : M.mem a Ω) (ab : Rd_entry_d a b f) :
      M.mem b Ω := by
    have ordinal := map.ordinal_l Z hω hW hY root tip ab (limit.1.mem ha)
    have memTip := map.1.1.output_mem_of_pairMember ab
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ordinal limit.1 with same | below | above
    · exact (noΩ (same ▸ memTip)).elim
    · exact below
    · exact (noΩ (hY b memTip Ω above)).elim
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) q Ω Ω := by
    refine ⟨broadFn.1, broadFn.2.1, ?_⟩
    intro a ha
    obtain_dep ⟨b, _, ab⟩ := broadFn.2.2 a ha
    exact ⟨b, ordinalImage ha ((restriction.2 a b).mp ab).2, ab⟩
  have ordinalValues : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) q Ω :=
    ⟨⟨limit.1, fn.1, fn.2.1⟩, fun _ _ _ ab =>
      limit.1.mem (fn.output_mem_of_pairMember ab)⟩
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) q Ω :=
    ⟨ordinalValues, fun a _ b _ ab x y ax by' =>
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω root tip map
        ((restriction.2 a x).mp ax).2 ((restriction.2 b y).mp by').2).mp ab⟩
  obtainₛ range, rangeRead := ⟪ranₛ(q)⟫ using (kp_pair_l (ZF.modelsKP Z)) via fn
  have union : M.IsUnionOf Ω range := by
    intro y
    constructor
    · intro hy
      obtain_dep ⟨a, ha, ya⟩ := limit.2.2 y hy
      obtain_dep ⟨b, _, ab⟩ := fn.2.2 a ha
      have byMap := ((restriction.2 a b).mp ab).2
      have yb := (map.ordinal_le_l Z hω hW hY root tip byMap (limit.1.mem ha)) y ya
      exact ⟨b, (rangeRead b).mpr ⟨a, ab⟩, yb⟩
    · rintro ⟨b, hb, yb⟩
      obtain_dep ⟨a, ab⟩ := (rangeRead b).mp hb
      exact limit.1.transitive b (fn.output_mem_of_pairMember ab) y yb
  exact ⟨q, ⟨limit, increasing, ⟨limit.1, ordinalValues, range, rangeRead, union⟩,
    fun _ _ _ ab => fn.output_mem_of_pairMember ab⟩, restriction, targetLow⟩

/-- The thick seed conditions are read on the original arrow. Transport each
    lower witness back into its exact height restriction. -/
private theoremₛ js_old_root_thick_trace_from_height_restriction_l
    {ω W Y f q Ω τ rootAllowed tipAllowed C U V : M.Domain}
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) q Ω Ω)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) q f Ω)
    (lowW : M.MemberSubset Ω W) (lowY : M.MemberSubset Ω Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) W Ω τ rootAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y Ω τ tipAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) W U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) Ω τ rootAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → Rd_entry_d a b f →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z f ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → Rd_entry_d a b f → M.mem b tipAllowed) :
    Js_old_root_def_trace_d (kp_pair_l (ZF.modelsKP Z)) ω W Y f q Ω Ω τ rootAllowed tipAllowed C U V := by
  have agrees a b (ab : M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b q) : Rd_entry_d a b f :=
    ((restriction.2 a b).mp ab).2
  refine ⟨ordinalMap, agrees, lowW, lowY, sourceSpec, targetSpec, sourceFilter, targetFilter,
    strong, ?_, fun a b ha ab => allowed a b ha (agrees a b ab)⟩
  intro a b ha cf ab y yb
  obtain_dep ⟨x, z, xa, xz, yz⟩ := continuous a b ha cf (agrees a b ab) y yb
  have xΩ : M.mem x Ω :=
    ordinalMap.isLimitOrdinal.1.transitive a (strong.1.1 a ha) x xa
  exact ⟨x, z, xa, (restriction.2 x z).mpr ⟨xΩ, xz⟩, yz⟩

variable (zfc : M.Models ZFC)

/-- At the first-leg critical point the old-root side moves the point,
    while the competing original leg fixes it. Both terminal restrictions
    have the same cofinal height. Their thick traces feed the original
    terminal owner contradiction. -/
theoremₛ js_local_core_old_root_critical_crossing_of_native_restrictions_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary degreesTable
      exchangeTable lambdaTable collapseTable terminalNode α Ω
      f rootCode W R tipCode Y S s i p e h stageCode X P τ κ firstCritImage length F
      otherZero otherLength otherTreeTable otherModelTable otherMapTable otherExtenderTable
      otherTip g otherCrit otherCritImage rootAllowed tipAllowed seedF seedG U V
      rootDefault rootCodes rootParams rootDomain rootGraph hullTable
      tipDefault tipCodes tipParams tipDomain tipGraph owner ownerImageSet cut imageCut : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l zfc) one β treeTable modelTable mapTable extenderTable
      auxiliary degreesTable exchangeTable lambdaTable collapseTable)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l zfc) ω one treeTable modelTable mapTable collapseTable)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (firstExchange : Js_first_exchange_d treeTable extenderTable exchangeTable)
    (exchange : Rd_entry_d zero α exchangeTable)
    (τOrdinal : M.IsOrdinal τ) (ατ : α = τ ∨ M.mem α τ)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (payload : It_payload_d p κ length F)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (hW : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tip : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) tipCode Y S) (hY : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e κ firstCritImage)
    (height : Ra_height_d Ω W) (limit : M.IsLimitOrdinal Ω)
    (tipBound : ¬ M.mem Ω Y)
    (otherTree : It_tree_core_d (ZFC.models_zf_l zfc) ω rootCode otherLength otherTreeTable
      otherModelTable otherMapTable otherExtenderTable)
    (otherEmpty : ∀ x, ¬ M.mem x otherZero)
    (otherTerminalMap : It_map_d otherMapTable otherZero otherTip g)
    (otherTipRow : Rd_entry_d otherTip tipCode otherModelTable)
    (otherCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W g otherCrit otherCritImage)
    (κBelowOtherCrit : M.mem κ otherCrit)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W Ω τ rootAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) Y Ω τ tipAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) W U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (strongF : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) Ω τ rootAllowed seedF)
    (strongG : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) Ω τ rootAllowed seedG)
    (continuousF : ∀ a b, M.mem a seedF → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a → Rd_entry_d a b f →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z f ∧ M.mem y z)
    (continuousG : ∀ a b, M.mem a seedG → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a → Rd_entry_d a b g →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z g ∧ M.mem y z)
    (allowedF : ∀ a b, M.mem a seedF → Rd_entry_d a b f → M.mem b tipAllowed)
    (allowedG : ∀ a b, M.mem a seedG → Rd_entry_d a b g → M.mem b tipAllowed)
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
  have κExchange := (js_local_core_exchange_root_iff_l (ZFC.models_zf_l zfc) tree empty second firstExchange
    exchange start.successor start.predecessor start.operation payload).mp rfl
  have κτ : M.mem κ τ := ατ.elim (fun eq => eq ▸ κExchange)
    (fun inside => τOrdinal.transitive α inside κ κExchange)
  have κMovedUp : M.mem κ firstCritImage := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l zfc)) firstCritical.ordinal firstCritical.ordinal_image
      with same | up | down
    · exact (firstCritical.moved same).elim
    · exact up
    · have same := first.1.2 κ firstCritImage firstCritImage firstCritical.image
        (firstCritical.fixed firstCritImage down)
      exact (firstCritical.moved same).elim
  have lowAbove : ∃ a y, M.mem a τ ∧ Rd_entry_d a y e ∧ M.mem κ y :=
    ⟨κ, firstCritImage, κτ, firstCritical.image, κMovedUp⟩
  have terminal := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow root.1 tip.1
  have competitor := otherTree.diagram.elementary otherZero otherTip g
    rootCode W R tipCode Y S otherTerminalMap (otherTree.root otherZero otherEmpty)
    otherTipRow root.1 tip.1
  obtain_dep ⟨qF, ordinalF, restrictionF, lowY⟩ :=
    js_old_root_full_height_cofinal_restriction_l (ZFC.models_zf_l zfc) maps.omega hW hY root tip
      terminal height limit tipBound
  obtain_dep ⟨qG, ordinalG, restrictionG, _⟩ :=
    js_old_root_full_height_cofinal_restriction_l (ZFC.models_zf_l zfc) maps.omega hW hY root tip
      competitor height limit tipBound
  have lowW : M.MemberSubset Ω W := fun a ha => ((height a).mp ha).1
  have leftTrace := js_old_root_thick_trace_from_height_restriction_l (ZFC.models_zf_l zfc)
    (ω := ω) ordinalF restrictionF lowW lowY sourceSpec targetSpec sourceFilter targetFilter
    strongF continuousF allowedF
  have rightTrace := js_old_root_thick_trace_from_height_restriction_l (ZFC.models_zf_l zfc)
    (ω := ω) ordinalG restrictionG lowW lowY sourceSpec targetSpec sourceFilter targetFilter
    strongG continuousG allowedG
  exact js_local_core_old_root_critical_crossing_of_common_thick_tip_l zfc
    maps start terminalMap rootRow root hW tipRow tip hY stageRow stage firstCritical
    τOrdinal lowAbove otherTree otherEmpty otherTerminalMap otherTipRow otherCritical
    κBelowOtherCrit leftTrace rightTrace rootRule tipRule leftDefault rightDefault
    tipFunctional rootLow ownerTransitive cutOwner cutEdge κBelowImageCut ownerImage κNotImage

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
