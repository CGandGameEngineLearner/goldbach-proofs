import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootContinuousLimitCrossing
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_PhalanxCoverAppendStability
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceInternalCofinality


/-! # Lemma 6.1：最小跨越的原根短共尾图

在原首腿的低段选最小跨越。若像严格越过极限候选点，则该源点也是极限。
用原根的弱源理论构造最短内部共尾图，再由同一首腿反映阶段内部长度的
严格界。所得像边沿原比较尾腿复合，交给终点 owner 的值域排除。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (zfc : M.Models ZFC)

/-- 只在原图 `e` 的 `τ` 以下读行，并在这些行的源序数上取最小元。 -/
private theoremₛ js_old_root_least_low_crossing_l
    {ω rootCode stageCode W R X P e τ κ : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode stageCode W X e)
    (τOrdinal : M.IsOrdinal τ) (κOrdinal : M.IsOrdinal κ)
    (lowAbove : ∃ a y, M.mem a τ ∧ Rd_entry_d a y e ∧ M.mem κ y) :
    ∃ b y, M.mem b τ ∧ Rd_entry_d b y e ∧ (κ = y ∨ M.mem κ y) ∧
      ∀ a a', M.mem a b → Rd_entry_d a a' e → M.mem a' κ := by
  obtainₛ C, crossing := ⟪x ∈ τ | ∃ y, Rd_entry_d(x, y, e) ∧ (κ = y ∨ κ ∈ y)⟫ via (ZFC.models_zf_l zfc)
  obtain_dep ⟨a, y, aτ, ay, κy⟩ := lowAbove
  have nonempty : ∃ x, M.mem x C := ⟨a, (crossing a).mpr ⟨aτ, y, ay, Or.inr κy⟩⟩
  obtain_dep ⟨b, bC, least⟩ := τOrdinal.least_eq_l (ZFC.models_zf_l zfc).1
    (fun x hx => ((crossing x).mp hx).1) nonempty
  obtain_dep ⟨bτ, b', bb', reaches⟩ := (crossing b).mp bC
  have earlier {x : M.Domain} (xb : M.mem x b) (xC : M.mem x C) : False := by
    rcases least x xC with same | bx
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) b (same.symm ▸ xb)
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) b ((τOrdinal.mem bτ).transitive x xb b bx)
  refine ⟨b, b', bτ, bb', reaches, ?_⟩
  intro x x' xb xx'
  have xτ := τOrdinal.transitive b bτ x xb
  have x'Ordinal := first.ordinal_l (ZFC.models_zf_l zfc) hω hW hX root stage xx' (τOrdinal.mem xτ)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l zfc)) x'Ordinal κOrdinal with same | x'κ | κx'
  · exact (earlier xb ((crossing x).mpr ⟨xτ, x', xx', Or.inl same.symm⟩)).elim
  · exact x'κ
  · exact (earlier xb ((crossing x).mpr ⟨xτ, x', xx', Or.inr κx'⟩)).elim

/-- 在严格跨越处，`κ` 内位于每个低像之上的点给出可反映的有界存在式。 -/
private theoremₛ js_old_root_limit_at_strict_crossing_l
    {ω rootCode stageCode W R X P e b y κ : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode stageCode W X e)
    (bOrdinal : M.IsOrdinal b) (κLimit : M.IsLimitOrdinal κ)
    (entry : Rd_entry_d b y e) (gap : M.mem κ y)
    (below : ∀ a a', M.mem a b → Rd_entry_d a a' e → M.mem a' κ) :
    M.IsLimitOrdinal b := by
  have bW := first.1.1.input_mem_of_pairMember entry
  have yOrdinal := first.ordinal_l (ZFC.models_zf_l zfc) hω hW hX root stage entry bOrdinal
  refine ⟨bOrdinal, ?_, ?_⟩
  · have moved := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) hω hW hX root stage first (n := 1)
      (Formula.existsMem .newest (.neg .falsum))
      (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
      (.existsMem _ (.neg .falsum)) ⟨fun _ => b, fun _ => b⟩
      ⟨fun _ => y, fun _ => y⟩ (fun _ => entry)
    simp only [Formula.satisfies_existsMem_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_falsum_iff, not_false_eq_true, and_true,
      Definitional.Term.eval_newest] at moved
    exact moved.mpr ⟨κ, gap⟩
  · intro a ab
    obtain_dep ⟨a', _, aa'⟩ := first.1.1.2.2 a (hW b bW a ab)
    obtain_dep ⟨z, zκ, a'z⟩ := κLimit.2.2 a' (below a a' ab aa')
    have moved := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) hω hW hX root stage first (n := 2)
      (Formula.existsMem .newest (.mem (.bound 2) .newest))
      (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
      (.existsMem _ (.mem ..)) ⟨Fin.cases b (fun _ => a), fun _ => a⟩
      ⟨Fin.cases y (fun _ => a'), fun _ => a'⟩ (Fin.cases entry (fun _ => aa'))
    simp only [Formula.satisfies_existsMem_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_two_push] at moved
    exact moved.mpr ⟨z, yOrdinal.transitive κ gap z zκ, a'z⟩

/-- 在原 `W` 中生成最短图。阶段内部共尾长度的界经同一首腿反映回 `W`。 -/
private theoremₛ js_old_root_short_cofinal_graph_of_stage_bound_l
    {ω rootCode stageCode W R X P e firstCrit firstCritImage b y : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode stageCode W X e)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e firstCrit firstCritImage)
    (rootTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W R)
    (entry : Rd_entry_d b y e) (bLimit : M.IsLimitOrdinal b)
    (stageBound : ∀ ν, Js_internal_cofinality_d X ν y → M.mem ν firstCritImage) :
    ∃ η s, M.mem s W ∧ Js_cofinal_map_d s η b ∧ M.mem η firstCrit := by
  have bW := first.1.1.input_mem_of_pairMember entry
  obtain_dep ⟨η, inside⟩ := js_source_internal_cofinality_l (ZFC.models_zf_l zfc) hω hW root rootTheory bW bLimit
  obtain_dep ⟨ν, _, ην⟩ := first.1.1.2.2 η inside.member
  have insideImage := js_phalanx_internal_cofinality_image_l (ZFC.models_zf_l zfc) hω hW hX root stage
    first ην entry inside
  have short := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) hω root stage first ην firstCritical.image).mpr
    (stageBound ν insideImage)
  obtain_dep ⟨s, sW, cofinal⟩ := inside.cofinal
  exact ⟨η, s, sW, cofinal, short⟩

/-- 在原低迹上选出最小源点，并用阶段内部共尾长度的界处理严格跨越。 -/
theoremₛ js_old_root_first_entry_of_short_cofinal_crossing_l
    {ω rootCode stageCode W R X P e τ κ firstCrit firstCritImage : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P)
    (first : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω rootCode stageCode W X e)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e firstCrit firstCritImage)
    (rootTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W R)
    (τOrdinal : M.IsOrdinal τ) (κLimit : M.IsLimitOrdinal κ)
    (lowAbove : ∃ a y, M.mem a τ ∧ Rd_entry_d a y e ∧ M.mem κ y)
    (stageBound : ∀ b y, M.mem b τ → M.IsLimitOrdinal b → Rd_entry_d b y e → M.mem κ y →
      (∀ a a', M.mem a b → Rd_entry_d a a' e → M.mem a' κ) →
      ∀ ν, Js_internal_cofinality_d X ν y → M.mem ν firstCritImage) :
    ∃ b, Rd_entry_d b κ e := by
  obtain_dep ⟨b, y, bτ, bImage, reaches, below⟩ := js_old_root_least_low_crossing_l zfc
    hω hW hX root stage first τOrdinal κLimit.1 lowAbove
  rcases reaches with equal | gap
  · exact ⟨b, equal.symm ▸ bImage⟩
  · have bLimit := js_old_root_limit_at_strict_crossing_l zfc hω hW hX root stage
      first (τOrdinal.mem bτ) κLimit bImage gap below
    obtain_dep ⟨η, s, sW, cofinal, short⟩ := js_old_root_short_cofinal_graph_of_stage_bound_l
      zfc hω hW hX root stage first firstCritical rootTheory bImage bLimit
      (stageBound b y bτ bLimit bImage gap below)
    have reachesAll (x : M.Domain) (bx : Rd_entry_d b x e) : κ = x ∨ M.mem κ x := by
      have same := first.1.1.1.2 b y x bImage bx
      exact same ▸ (Or.inr gap : κ = y ∨ M.mem κ y)
    exact ⟨b, js_old_root_entry_at_continuous_limit_crossing_l zfc hω hW hX root stage
      first firstCritical (first.1.1.input_mem_of_pairMember bImage) bLimit sW cofinal
      short below reachesAll⟩

/-- 原图表组合精确像边和固定尾腿，再应用原 owner 的终点值域排除。 -/
theoremₛ js_local_core_old_root_first_divergence_short_cofinal_crossing_l
    {ω zero one β treeTable modelTable mapTable extenderTable collapseTable terminalNode
      f rootCode W R tipCode Y S s i p e h stageCode X P τ κ firstCrit firstCritImage
      owner ownerImageSet cut imageCut : M.Domain}
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l zfc) ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R) (hW : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable) (tip : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) tipCode Y S)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stage : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) stageCode X P) (hX : M.TransitiveSet X)
    (firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) W e firstCrit firstCritImage)
    (rootTheory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω W R)
    (τOrdinal : M.IsOrdinal τ) (κLimit : M.IsLimitOrdinal κ)
    (lowAbove : ∃ a y, M.mem a τ ∧ Rd_entry_d a y e ∧ M.mem κ y)
    (stageBound : ∀ b y, M.mem b τ → M.IsLimitOrdinal b → Rd_entry_d b y e → M.mem κ y →
      (∀ a a', M.mem a b → Rd_entry_d a a' e → M.mem a' κ) →
      ∀ ν, Js_internal_cofinality_d X ν y → M.mem ν firstCritImage)
    (tailFixed : Rd_entry_d κ κ h)
    (ownerTransitive : M.TransitiveSet owner) (cutOwner : M.mem cut owner)
    (cutEdge : Rd_entry_d cut imageCut f) (κBelowImageCut : M.mem κ imageCut)
    (ownerImage : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) f owner ownerImageSet) (κNotImage : ¬ M.mem κ ownerImageSet) :
    False := by
  have first := maps.typed zero s e rootCode W R stageCode X P
    start.first_map rootRow stageRow root.1 stage.1
  have terminal := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow root.1 tip.1
  obtain_dep ⟨b, bκ⟩ := js_old_root_first_entry_of_short_cofinal_crossing_l zfc
    maps.omega hW hX root stage first firstCritical rootTheory τOrdinal κLimit lowAbove stageBound
  have terminalEdge := maps.commute zero s terminalNode e h f
    start.first_map start.tail_map terminalMap b κ κ bκ tailFixed
  have misses := js_old_root_owner_image_global_row_miss_of_bound_l (ZFC.models_zf_l zfc) maps.omega root tip
    terminal ownerTransitive cutOwner cutEdge κBelowImageCut ownerImage κNotImage
  exact misses ⟨b, terminalEdge⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
