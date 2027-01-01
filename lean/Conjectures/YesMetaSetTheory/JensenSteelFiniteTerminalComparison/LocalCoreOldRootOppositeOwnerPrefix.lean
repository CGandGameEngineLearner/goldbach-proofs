import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.LocalCoreOldRootOriginalActiveAvoidance
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed


/-! # 引理 6.1 的对侧根迭代与晚扩张子所属行

认证候选的原像可以是对侧根的严格初段。沿对侧根到实际所属节点的原图，
其被动截取仍能读取完成索引落在该候选高度以下的实际选用行。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal Stacking

universe u
variable {M : Structure.{u}}

private set_predicate Js_old_root_owner_row_index_d / js_old_root_owner_row_index_m (r i) in M :=
  ⟪∃ s ∈ r, ∃ t ∈ s, kpair0_sat_l(r, i, t)⟫

private theorem js_old_root_owner_row_index_delta_l {n : Nat} (r i : Term n) :
    (js_old_root_owner_row_index_m r i).IsDelta0 :=
  .existsMem _ (.existsMem _ (kpair0_delta_l ..))

private set_predicate Js_old_root_owner_cut_d / js_old_root_owner_cut_m (A η P) in M :=
  ⟪(∀ r ∈ P, r ∈ A ∧ ∃ i ∈ η, Js_old_root_owner_row_index_d(r, i)) ∧
    (∀ r ∈ A, (∃ i ∈ η, Js_old_root_owner_row_index_d(r, i)) → r ∈ P)⟫

private theorem js_old_root_owner_cut_delta_l {n : Nat} (A η P : Term n) :
    (js_old_root_owner_cut_m A η P).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.existsMem _ (js_old_root_owner_row_index_delta_l ..))))
    (.forallMem _ (.imp (.existsMem _ (js_old_root_owner_row_index_delta_l ..)) (.mem ..)))

private theorem js_old_root_owner_row_index_of_tag_l
    {row index critical full : M.Domain} (tag : Rd_triple_d row index critical full) :
    Js_old_root_owner_row_index_d row index := by
  obtain_dep ⟨pair, _, outer⟩ := tag
  obtain_dep ⟨component, member, pairMem⟩ := (kpair_union_l M outer pair).mpr (Or.inr rfl)
  exact ⟨component, member, pair, pairMem, outer⟩

private theorem js_old_root_owner_cut_of_passive_l {A η P : M.Domain}
    (indexed : Je_seq_indexed_d A) (cut : Je_seq_passive_cut_d A η P) :
    Js_old_root_owner_cut_d A η P := by
  constructor
  · intro row member
    obtain_dep ⟨owned, index, below, critical, full, tag⟩ := (cut row).mp member
    exact ⟨owned, index, below, js_old_root_owner_row_index_of_tag_l tag⟩
  · rintro row owned ⟨i, below, _, _, _, _, key⟩
    obtain_dep ⟨index, critical, full, _, tag⟩ := indexed row owned
    have same : i = index := by
      obtain_dep ⟨_, _, outer⟩ := tag
      exact (kpair_injective_l M key outer).1
    exact (cut row).mpr ⟨owned, index, same ▸ below, critical, full, tag⟩

variable (Z : M.Models ZF)

include Z in
private theoremₛ js_old_root_owner_cut_image_l
    {ω c d W R Y S g A₀ η₀ P₀ A η P : M.Domain}
    (hω : M.IsOmega ω) (tw : M.TransitiveSet W) (ty : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y g)
    (ownerImage : Rd_entry_d A₀ A g) (heightImage : Rd_entry_d η₀ η g)
    (passiveImage : Rd_entry_d P₀ P g) (cut : Js_old_root_owner_cut_d A₀ η₀ P₀) :
    Js_old_root_owner_cut_d A η P := by
  let env (A η P : M.Domain) : Env M 3 :=
    ⟨Fin.cases P (Fin.cases η (fun _ => A)), fun _ => A⟩
  let φ : Formula 1 3 := js_old_root_owner_cut_m (.bound 2) (.bound 1) .newest
  have read (A η P : M.Domain) :
      Formula.satisfies (env A η P) φ ↔ Js_old_root_owner_cut_d A η P :=
    js_old_root_owner_cut_sat_l Z.1 (env A η P) (.bound 2) (.bound 1) .newest
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tw ty root owner arrow φ
    (js_old_root_owner_cut_m_freeClosed _ _ _ rfl rfl rfl)
    (js_old_root_owner_cut_delta_l ..) (env A₀ η₀ P₀) (env A η P)
    (Fin.cases passiveImage (Fin.cases heightImage (fun _ => ownerImage)))
  exact (read A η P).mp (transfer.mp ((read A₀ η₀ P₀).mpr cut))

/-- 同一原图把对侧根的所属序列读成实际操作的所属表项，并把候选原像码送到
认证族里的一条原记录。根和原像由同一 Jensen 谓词的两层给出。 -/
def Js_old_root_other_root_prefix_d (W g A Cfamily index : M.Domain) : Prop :=
  ∃ candidate X η P top candidate₀ X₀ η₀ P₀ top₀
      predicate a b height A₀,
    M.mem candidate Cfamily ∧ Rd_quad_d candidate X η P top ∧
    Rd_entry_d candidate₀ candidate g ∧ Rd_quad_d candidate₀ X₀ η₀ P₀ top₀ ∧
    Rd_entry_d A₀ A g ∧ M.mem a b ∧
    Ja_value_d predicate a X₀ ∧ Ja_value_d predicate b W ∧
    Ra_height_d η₀ X₀ ∧ Ra_height_d height W ∧ Je_seq_indexed_d predicate ∧
    Je_seq_passive_cut_d predicate η₀ P₀ ∧ Je_seq_passive_cut_d predicate height A₀ ∧
    M.mem index η

include Z in
/-- 认证层可以严格低于对侧根的整个所属序列。原图搬运这个截取关系，再在目标
所属表中读取实际三元组。该三元组的完整索引必须落在认证层高度以下。 -/
theoremₛ js_old_root_selected_row_of_other_root_prefix_l
    {ω one T Q G D w W R i c g A Cfamily row index critical full : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (rootEntry : Rd_entry_d one w Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) w W R)
    (ownerEntry : Rd_entry_d i c Q) (leg : It_map_d G one i g)
    (rootPrefix : Js_old_root_other_root_prefix_d W g A Cfamily index)
    (owned : M.mem row A) (tag : Rd_triple_d row index critical full) :
    ∃ candidate X η P top,
      M.mem candidate Cfamily ∧ Rd_quad_d candidate X η P top ∧ M.mem row P := by
  obtain_dep ⟨candidate, X, η, P, top, candidate₀, X₀, η₀, P₀, top₀, predicate, a, b,
    height, A₀, registered, candidateTag, codeImage, candidateTag₀, ownerImage, ab,
    lower, upper, lowerHeight, upperHeight, indexed, lowerCut, upperCut, indexBelow⟩ := rootPrefix
  have tw := ja_value_trans_l (ZF.models_kpi_l Z) upper
  have lowerInRoot := ja_value_mem_l (ZF.models_kpi_l Z) ab lower upper
  have belowHeight : M.MemberSubset η₀ height := by
    intro x hx
    obtain ⟨xX, ox⟩ := (lowerHeight x).mp hx
    exact (upperHeight x).mpr ⟨tw X₀ lowerInRoot x xX, ox⟩
  have cut := js_stack_passive_cut_nested_l belowHeight lowerCut upperCut
  have indexedOwner : Je_seq_indexed_d A₀ :=
    fun r hr => indexed r ((upperCut r).mp hr).1
  obtain_dep ⟨Y, S, owner, ty⟩ := literal i c ownerEntry
  have arrow := maps.typed one i g w W R c Y S leg rootEntry ownerEntry root.1 owner.1
  have targetCode := candidateTag
  obtain_dep ⟨pair, pairTag, tail, tailTag, headTag⟩ := targetCode
  obtain_dep ⟨X₁, tail₁, _, _, headTag₁, _, tailImage⟩ :=
    arrow.kpair_preimage_l Z maps.omega tw ty root owner codeImage headTag
  obtain_dep ⟨η₁, pair₁, _, _, tailTag₁, heightImage, pairImage⟩ :=
    arrow.kpair_preimage_l Z maps.omega tw ty root owner tailImage tailTag
  obtain_dep ⟨P₁, top₁, _, _, pairTag₁, passiveImage, _⟩ :=
    arrow.kpair_preimage_l Z maps.omega tw ty root owner pairImage pairTag
  have sourceCode : Rd_quad_d candidate₀ X₁ η₁ P₁ top₁ :=
    ⟨pair₁, pairTag₁, tail₁, tailTag₁, headTag₁⟩
  obtain ⟨_, sameHeight, samePassive, _⟩ := sourceCode.unique_l candidateTag₀
  subst η₁ P₁
  have imageCut := js_old_root_owner_cut_image_l Z maps.omega tw ty root owner arrow
    ownerImage heightImage passiveImage (js_old_root_owner_cut_of_passive_l indexedOwner cut)
  have rowPassive := imageCut.2 row owned
    ⟨index, indexBelow, js_old_root_owner_row_index_of_tag_l tag⟩
  exact ⟨candidate, X, η, P, top, registered, candidateTag, rowPassive⟩

variable (V : M.Models ZFC)

/-- 旧根枝上的每个这类晚操作从同一原选用表读取完整行，再沿其实际所属节点的
对侧根图找到认证被动初段。限制载荷仍由原应用给出的同一完整行解释。 -/
theoremₛ js_old_root_source_tail_archive_of_other_root_prefixes_l
    {ω one β T Q G E Applied Degrees N L D terminal owners rows Cfamily archive w W R :
      M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω one T Q G D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c)
    (rootEntry : Rd_entry_d one w Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w W R)
    (indexed : Steel_indexed_moves_d (ZFC.models_zf_l V) ω Q E owners rows)
    (readPrefix : ∀ {v i c A index}, Rd_entry_d v terminal T → M.SuccessorOf v i →
      M.mem one i → Rd_entry_d i c Q → Rd_entry_d i A owners →
      Steel_indexed_application_d ω Q E owners rows i index →
      ∃ g, It_map_d G one i g ∧ Js_old_root_other_root_prefix_d W g A Cfamily index)
    (unionRead : ∀ row, M.mem row archive ↔ ∃ candidate X η P top,
      M.mem candidate Cfamily ∧ Rd_quad_d candidate X η P top ∧ M.mem row P) :
    Js_old_root_source_tail_archive_d V ω one T Q G E terminal archive := by
  intro v i k c d e j p κ len F vt successor pred oneK
    ownerEntry _parentEntry _targetEntry _arrow move _active payload
  have iβ := tree.order.ordinal.transitive v (tree.order.bound v terminal vt).1
    i successor.predecessor_mem
  have oneI : M.mem one i := by
    rcases (successor k).mp pred.1 with earlier | same
    · exact (tree.order.ordinal.mem iβ).transitive k earlier one oneK
    · exact ((ZFC.models_zf_l V).1.eq_of_same_members k i same) ▸ oneK
  obtain_dep ⟨index, application⟩ := indexed.total i p κ len F move payload
  have selected := application
  obtain_dep ⟨c', A, row, p', κ', len', F', full, ownerEntry', ownerSeq, _, owned,
    tag, move', payload', _, restriction⟩ := selected
  have sameOwner := tree.models.2 i c' c ownerEntry' ownerEntry
  have sameMove := tree.moves.2 i p' p move' move
  subst c' p'
  obtain ⟨sameCritical, sameSupport, sameExtender⟩ := payload'.unique_l payload
  subst κ' len' F'
  obtain_dep ⟨g, leg, rootPrefix⟩ := readPrefix vt successor oneI ownerEntry ownerSeq application
  have original := js_old_root_selected_row_of_other_root_prefix_l (ZFC.models_zf_l V) maps literal rootEntry
    root ownerEntry leg rootPrefix owned tag
  exact ⟨row, index, full, (unionRead row).mpr original, tag, restriction⟩

/-- 认证构造读回目标行的原活动阶段。其临界点禁用条件直接供旧根枝连续性使用。 -/
theoremₛ js_old_root_source_seed_continuity_of_other_root_prefixes_l
    {ω zero one β T Q G E Applied Degrees N L D α τ terminal f s i p e h rootCode W R a b
      w W' R' owners rows Cfamily archive cRoot cLength cTree cModels cMaps cMoves cOwners cRows :
      M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω one T Q G D)
    (steps : ∀ i v, Rd_entry_d v terminal T → M.mem v β → M.mem one v →
      M.SuccessorOf v i → It_step_d (ZFC.models_zf_l V) ω T Q G E i v)
    (limits : ∀ v, Rd_entry_d v terminal T → M.mem v β → M.mem one v →
      M.IsLimitOrdinal v → It_limit_d T Q G v)
    (sources : ∀ i c, Rd_entry_d i c Q → It_source_d (ZFC.models_zf_l V) ω c)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (ατ : α = τ ∨ M.mem α τ)
    (start : Js_cover_branch_start_d one β T G E zero terminal s i p e h)
    (terminalMap : It_map_d G zero terminal f)
    (rootRow : Rd_entry_d zero rootCode Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rootCode W R)
    (tw : M.TransitiveSet W)
    (otherRootRow : Rd_entry_d one w Q) (otherRoot : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w W' R')
    (indexed : Steel_indexed_moves_d (ZFC.models_zf_l V) ω Q E owners rows)
    (readPrefix : ∀ {v i c A index}, Rd_entry_d v terminal T → M.SuccessorOf v i →
      M.mem one i → Rd_entry_d i c Q → Rd_entry_d i A owners →
      Steel_indexed_application_d ω Q E owners rows i index →
      ∃ g, It_map_d G one i g ∧ Js_old_root_other_root_prefix_d W' g A Cfamily index)
    (unionRead : ∀ row, M.mem row archive ↔ ∃ candidate X η P top,
      M.mem candidate Cfamily ∧ Rd_quad_d candidate X η P top ∧ M.mem row P)
    (construction : It_tree_core_d (ZFC.models_zf_l V) ω cRoot cLength cTree cModels cMaps cMoves)
    (constructionMoves : Steel_indexed_moves_d (ZFC.models_zf_l V) ω cModels cMoves cOwners cRows)
    (readback : Js_stack_candidate_certified_cutpoint_readback_d (ZFC.models_zf_l V) ω cRoot cLength cTree
      cModels cMaps cMoves cOwners cRows Cfamily)
    (forbidden : ∀ {stage index row point full},
      Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω cLength cTree cModels cMaps cMoves
        cOwners cRows stage index row point full → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ point)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ a) (image : Rd_entry_d a b f) :
    ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z f ∧ M.mem y z := by
  have trace := js_old_root_source_tail_archive_of_other_root_prefixes_l V tree maps literal
    otherRootRow otherRoot indexed readPrefix unionRead
  have avoid {row index point full : M.Domain} (member : M.mem row archive)
      (tag : Rd_triple_d row index point full) : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ point := by
    obtain_dep ⟨candidate, X, η, P, top, registered, candidateTag, passive⟩ :=
      (unionRead row).mp member
    obtain_dep ⟨_, actual⟩ := js_stack_candidate_certified_cutpoint_active_rows_l (ZFC.models_zf_l V)
      construction constructionMoves readback registered candidateTag passive tag
    exact forbidden actual
  exact js_old_root_source_seed_continuity_from_branch_l V tree maps steps limits sources literal
    empty second first exchange ατ start terminalMap rootRow root tw
    (Or.inr ⟨archive, trace, fun {row index point full} member tag =>
      avoid (row := row) (index := index) (point := point) (full := full) member tag⟩) ambient image

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
