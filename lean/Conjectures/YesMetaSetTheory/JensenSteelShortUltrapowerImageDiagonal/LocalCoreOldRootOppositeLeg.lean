import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.LocalCoreOldRootOppositeOwnerPrefix
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensation


/-! # 引理 6.1 的对侧根腿与认证候选像

给定原比较的对侧锚点，把对侧根图读到实际操作的所属节点。沿这同一张图
识别所属序列，并从源端有界候选族搬运一条足够高的原记录，供旧根尾档案使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两个节点都在原对侧锚点的前驱链上。较晚的所属节点继承从对侧根出发的
    原映射区间，根阻断和下降阻断都会延伸到锚点。 -/
theoremₛ js_old_root_opposite_owner_legs_l
    {ω one β T Q G E Applied Degrees N L D i oppositeTip f : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (oppositeMap : It_map_d G one oppositeTip f)
    (ownerBelow : Rd_entry_d i oppositeTip T) (late : M.mem one i) :
    ∃ g k, It_map_d G one i g ∧ It_map_d G i oppositeTip k := by
  have rootBelow := tree.map_order one oppositeTip f oppositeMap
  have noReturn (backward : Rd_entry_d i one T) : False := by
    rcases tree.order.forward i one backward with same | earlier
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) one (same ▸ late)
    · have ordOne := tree.order.ordinal.mem tree.last_root
      exact KP.mem_irrefl_d (ZF.modelsKP Z) one (ordOne.transitive i earlier one late)
  have rootOwner : Rd_entry_d one i T := by
    rcases tree.order.chain one i oppositeTip rootBelow ownerBelow with forward | backward
    · exact forward
    · exact (noReturn backward).elim
  have unblocked {r : M.Domain} (rootR : Rd_entry_d one r T) (rTip : Rd_entry_d r oppositeTip T)
      (different : r ≠ one) : ¬ (M.mem r one ∨ r = one ∨ M.mem r D) := by
    intro blocked
    rcases blocked with earlier | root | drop
    · exact different (tree.map_root one oppositeTip f r oppositeMap (Or.inl earlier) rootR rTip).symm
    · exact different root
    · exact different (tree.map_drop one oppositeTip f r oppositeMap drop rootR rTip)
  obtain_dep ⟨g, leg⟩ := maps.available one i rootOwner (by
    intro r rootR rOwner different
    exact unblocked rootR (tree.order.trans r i oppositeTip rOwner ownerBelow) different)
  obtain_dep ⟨k, tail⟩ := maps.available i oppositeTip ownerBelow (by
    intro r ir rTip _
    exact unblocked (tree.order.trans one i r rootOwner ir) rTip
      (fun same => noReturn (same ▸ ir)))
  exact ⟨g, k, leg, tail⟩

include Z in
private theoremₛ js_old_root_opposite_height_ordinal_l {X η : M.Domain}
    (transitive : M.TransitiveSet X) (height : Ra_height_d η X) : M.IsOrdinal η := by
  refine KP.ordinal_of_transitive_l (ZF.modelsKP Z) (A := η) ?_ ?_
  · intro x hx y hy
    obtain ⟨xX, ox⟩ := (height x).mp hx
    exact (height y).mpr ⟨transitive x xX y hy, ox.mem hy⟩
  · intro x hx
    exact ((height x).mp hx).2

include Z in
private theoremₛ js_old_root_opposite_candidate_image_l
    {ω w W R c Y S g candidate₀ X₀ η₀ P₀ top₀ : M.Domain}
    (hω : M.IsOmega ω) (tw : M.TransitiveSet W) (ty : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) w W R) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S) (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω w c W Y g)
    (resident : M.mem candidate₀ W) (tag : Rd_quad_d candidate₀ X₀ η₀ P₀ top₀) :
    ∃ candidate X η P top, Rd_entry_d candidate₀ candidate g ∧
      Rd_quad_d candidate X η P top ∧ Rd_entry_d η₀ η g := by
  obtain_dep ⟨pair₀, pairTag₀, tail₀, tailTag₀, headTag₀⟩ := tag
  have headMem := headTag₀.mem_l M tw resident
  have tailMem := tailTag₀.mem_l M tw headMem.2
  have pairMem := pairTag₀.mem_l M tw tailMem.2
  have total := arrow.1.1.2.2
  obtain_dep ⟨candidate, _, codeImage⟩ := total candidate₀ resident
  obtain_dep ⟨X, _, carrierImage⟩ := total X₀ headMem.1
  obtain_dep ⟨tail, _, tailImage⟩ := total tail₀ headMem.2
  obtain_dep ⟨η, _, heightImage⟩ := total η₀ tailMem.1
  obtain_dep ⟨pair, _, pairImage⟩ := total pair₀ tailMem.2
  obtain_dep ⟨P, _, passiveImage⟩ := total P₀ pairMem.1
  obtain_dep ⟨top, _, topImage⟩ := total top₀ pairMem.2
  have headTag := (arrow.kpair_l Z hω tw ty root owner codeImage carrierImage tailImage).mp headTag₀
  have tailTag := (arrow.kpair_l Z hω tw ty root owner tailImage heightImage pairImage).mp tailTag₀
  have pairTag := (arrow.kpair_l Z hω tw ty root owner pairImage passiveImage topImage).mp pairTag₀
  exact ⟨candidate, X, η, P, top, codeImage, ⟨pair, pairTag, tail, tailTag, headTag⟩, heightImage⟩

variable (V : M.Models ZFC)

/-- 对每个相关原应用，把原对侧根图分解经过实际所属模型。通过共同锚点识别
    所属截取与局部认证族。完成索引的锚点像受一条源序数的像控制，再由该
    源序数选择足够高的候选。 -/
theoremₛ js_old_root_source_tail_archive_of_opposite_owner_leg_l
    {ω one β T Q G E Applied Degrees N L D terminal oppositeTip f w W R
      owners rows Cfamily archive sourceFamily window rootPredicate nativePredicate b height
      A₀ tipSeq tipFamily : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω one T Q G D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c)
    (rootEntry : Rd_entry_d one w Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w W R)
    (oppositeMap : It_map_d G one oppositeTip f)
    (rootSeqAtTip : Rd_entry_d A₀ tipSeq f) (rootFamilyAtTip : Rd_entry_d sourceFamily tipFamily f)
    (indexed : Steel_indexed_moves_d (ZFC.models_zf_l V) ω Q E owners rows)
    (ownerFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) owners)
    (rootOrdinal : M.IsOrdinal b) (rootLevel : Ja_value_d rootPredicate b W)
    (rootHeight : Ra_height_d height W)
    (indexedRoot : Je_seq_indexed_d rootPredicate) (indexedNative : Je_seq_indexed_d nativePredicate)
    (rootCut : Je_seq_passive_cut_d rootPredicate height A₀)
    (boundedAgreement : ∀ j κ F row, M.mem j height → Rd_triple_d row j κ F →
      (M.mem row nativePredicate ↔ M.mem row rootPredicate))
    (windowOrdinal : M.IsOrdinal window)
    (sourceCoverage : ∀ δ, M.mem δ window → ∃ code X η P top,
      M.mem code sourceFamily ∧ Rd_quad_d code X η P top ∧ M.mem δ X)
    (sourceNative : ∀ {code X η P top}, M.mem code sourceFamily → Rd_quad_d code X η P top →
      Ra_level_d nativePredicate X ∧ Ra_height_d η X ∧ Je_seq_passive_cut_d nativePredicate η P)
    (ownerBelow : ∀ {v i c A index}, Rd_entry_d v terminal T → M.SuccessorOf v i →
      M.mem one i → Rd_entry_d i c Q → Rd_entry_d i A owners →
      Steel_indexed_application_d ω Q E owners rows i index → Rd_entry_d i oppositeTip T)
    (ownerSeqAtTip : ∀ {i A index k}, Rd_entry_d i A owners →
      Steel_indexed_application_d ω Q E owners rows i index →
      It_map_d G i oppositeTip k → Rd_entry_d A tipSeq k)
    (registeredAtOwner : ∀ {i index k localFamily},
      Steel_indexed_application_d ω Q E owners rows i index →
      It_map_d G i oppositeTip k → Rd_entry_d localFamily tipFamily k →
      M.MemberSubset localFamily Cfamily)
    (indexCeilingAtTip : ∀ {i index k indexTip},
      Steel_indexed_application_d ω Q E owners rows i index →
      It_map_d G i oppositeTip k → Rd_entry_d index indexTip k →
      ∃ δ δTip, M.mem δ window ∧ Rd_entry_d δ δTip f ∧ M.mem indexTip δTip)
    (unionRead : ∀ row, M.mem row archive ↔ ∃ candidate X η P top,
      M.mem candidate Cfamily ∧ Rd_quad_d candidate X η P top ∧ M.mem row P) :
    Js_old_root_source_tail_archive_d V ω one T Q G E terminal archive := by
  have tw := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l V)) rootLevel
  have ordHeight := js_old_root_opposite_height_ordinal_l (ZFC.models_zf_l V) tw rootHeight
  have tipMem := (tree.order.bound one oppositeTip (tree.map_order one oppositeTip f oppositeMap)).2
  obtain_dep ⟨tipCode, tipEntry⟩ := (tree.model_domain oppositeTip).mp tipMem
  obtain_dep ⟨U, B, tip, _⟩ := literal oppositeTip tipCode tipEntry
  have toTip := maps.typed one oppositeTip f w W R tipCode U B
    oppositeMap rootEntry tipEntry root.1 tip.1
  refine js_old_root_source_tail_archive_of_other_root_prefixes_l V tree maps literal
    rootEntry root indexed ?_ unionRead
  intro v i c A index vt successor late ownerEntry ownerSeq application
  have iTip := ownerBelow vt successor late ownerEntry ownerSeq application
  obtain_dep ⟨g, k, leg, tail⟩ := js_old_root_opposite_owner_legs_l (ZFC.models_zf_l V) tree maps oppositeMap iTip late
  obtain_dep ⟨Y, S, owner, ty⟩ := literal i c ownerEntry
  have arrow := maps.typed one i g w W R c Y S leg rootEntry ownerEntry root.1 owner.1
  have ownerToTip := maps.typed i oppositeTip k c Y S tipCode U B
    tail ownerEntry tipEntry owner.1 tip.1
  have factor {x z : M.Domain} (xz : Rd_entry_d x z f) :
      ∃ y, Rd_entry_d x y g ∧ Rd_entry_d y z k := by
    obtain_dep ⟨y, yY, xy⟩ := arrow.1.1.2.2 x (toTip.1.1.input_mem_of_pairMember xz)
    obtain_dep ⟨z', _, yz⟩ := ownerToTip.1.1.2.2 y yY
    have same := toTip.1.1.1.2 x z' z
      (maps.commute one i oppositeTip g k f leg tail oppositeMap x y z' xy yz) xz
    exact ⟨y, xy, same ▸ yz⟩
  have seqTail := ownerSeqAtTip ownerSeq application tail
  obtain_dep ⟨A', seqImage, imageTail⟩ := factor rootSeqAtTip
  have sameSeq := ownerToTip.1.2 A' A tipSeq imageTail seqTail
  have ownerImage : Rd_entry_d A₀ A g := sameSeq ▸ seqImage
  obtain_dep ⟨localFamily, familyImage, familyTail⟩ := factor rootFamilyAtTip
  have registeredFamily := registeredAtOwner application tail familyTail
  have applicationData := application
  obtain_dep ⟨_, appSeq, row, _, _, _, _, _, _, appOwnerSeq, _, rowOwned, rowTag, _, _, _, _⟩ := applicationData
  have sameOwnerSeq := ownerFunction.2 i appSeq A appOwnerSeq ownerSeq
  have indexMem : M.mem index Y := by
    have aY := ownerToTip.1.1.input_mem_of_pairMember seqTail
    have rowY := ty A aY row (sameOwnerSeq ▸ rowOwned)
    obtain_dep ⟨_, _, outer⟩ := rowTag
    exact (outer.mem_l M ty rowY).1
  obtain_dep ⟨indexTip, _, indexTail⟩ := ownerToTip.1.1.2.2 index indexMem
  obtain_dep ⟨δ, δTip, δWindow, δAtTip, indexBelowTip⟩ := indexCeilingAtTip application tail indexTail
  obtain_dep ⟨δ', δImage, δTail⟩ := factor δAtTip
  have indexBelow := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) maps.omega owner tip ownerToTip indexTail δTail).mpr indexBelowTip
  obtain_dep ⟨code, X₀, η₀, P₀, top₀, codeMember, sourceTag, δCarrier⟩ := sourceCoverage δ δWindow
  obtain ⟨level, lowerHeight, nativeCut⟩ := sourceNative codeMember sourceTag
  obtain ⟨a, oa, nativeLevel⟩ := level
  have ordLower := js_old_root_opposite_height_ordinal_l (ZFC.models_zf_l V)
    (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l V)) nativeLevel) lowerHeight
  have δLower := (lowerHeight δ).mpr ⟨δCarrier, windowOrdinal.mem δWindow⟩
  have sourceFamilyMem := arrow.1.1.input_mem_of_pairMember familyImage
  have codeResident := tw sourceFamily sourceFamilyMem code codeMember
  have coordinates := sourceTag.mem_l tw codeResident
  have strictHeight := (rootHeight η₀).mpr ⟨coordinates.2.1, ordLower⟩
  obtain_dep ⟨P, _, passiveNative, passiveRoot, _, _, _, _, lowerLevel⟩ :=
    stacking_shared_passive_prefix_l (ZFC.models_zf_l V) oa nativeLevel lowerHeight
      (ordHeight.transitive η₀ strictHeight) indexedNative indexedRoot boundedAgreement
  have samePassive := (ZFC.models_zf_l V).1.eq_of_same_members P P₀ fun row => (passiveNative row).trans (nativeCut row).symm
  have lowerCut : Je_seq_passive_cut_d rootPredicate η₀ P₀ := samePassive ▸ passiveRoot
  have ab := ra_level_lt_l (ZF.models_kpi_l (ZFC.models_zf_l V)) rootOrdinal oa rootLevel lowerLevel coordinates.1
  obtain_dep ⟨candidate, X, η, P', top, codeImage, tag, heightImage⟩ :=
    js_old_root_opposite_candidate_image_l (ZFC.models_zf_l V) maps.omega tw ty root owner arrow codeResident sourceTag
  have registered := registeredFamily candidate
    ((Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) maps.omega root owner arrow codeImage familyImage).mp codeMember)
  have ordinalImage := arrow.ordinal_l (ZFC.models_zf_l V) maps.omega tw ty root owner heightImage ordLower
  have belowImage := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) maps.omega root owner arrow δImage heightImage).mp δLower
  have below := ordinalImage.transitive δ' belowImage index indexBelow
  refine ⟨g, leg, ?_⟩
  unfold Js_old_root_other_root_prefix_d
  exact ⟨candidate, X, η, P', top, code, X₀, η₀, P₀, top₀, rootPredicate, a, b, height, A₀,
    registered, tag, codeImage, sourceTag, ownerImage, ab, lowerLevel, rootLevel, lowerHeight,
    rootHeight, indexedRoot, lowerCut, rootCut, below⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
