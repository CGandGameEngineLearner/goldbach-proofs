import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootNativeCofinalLengthDischarge
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceAmbientCofinality


/-! # Lemma 6.1 原对侧枝上的厚种子连续性 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}} (zfc : M.Models ZFC)

/-- Background cofinality exclusion for the actual active payloads on the
    predecessor branch of the chosen terminal node. -/
noncomputable def Js_old_root_branch_payloads_avoid_d
    (ω T Q G E terminal τ : M.Domain) : Prop :=
  ∀ i s k c d e j p κ L F,
    Rd_entry_d s terminal T → M.SuccessorOf s i → It_pred_d T k s →
    Rd_entry_d i c Q → Rd_entry_d k d Q → Rd_entry_d s e Q →
    It_map_d G k s j → Rd_entry_d i p E → It_active_d (ZFC.models_zf_l zfc) ω c d e j p →
    It_payload_d p κ L F → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ κ

/-- Read the measure family and critical point of the same active arrow
    before applying the successor continuity theorem. -/
private theoremₛ js_old_root_active_seed_continuity_l
    {ω c d e j p κ L F O A X R Y S ownerAlphabet parentAlphabet a b τ : M.Domain}
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) c O A) (parentModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) d X R)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) e Y S) (targetTransitive : M.TransitiveSet Y)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ω ownerAlphabet O A)
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ω parentAlphabet X R)
    (active : It_active_d (ZFC.models_zf_l zfc) ω c d e j p) (payload : It_payload_d p κ L F)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a) (avoid : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ κ)
    (image : Rd_entry_d a b j) :
    ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z j ∧ M.mem y z := by
  obtain_dep ⟨loc, agree, ultra⟩ :=
    active.read_l (ZFC.models_zf_l zfc) owner parent ownerModel parentModel target targetTransitive payload
  have oκ := (loc.ordinals_l (ZF.modelsKP (ZFC.models_zf_l zfc)) owner.transitive owner.code).1
  obtain_dep ⟨_, κO, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_, ownerκ⟩ := owner.rebase_l κO (oκ.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l (ZFC.models_zf_l zfc) owner.omega owner.transitive ownerModel owner.theory κO oκ)
  obtain_dep ⟨_, source⟩ := agree.subset_l.alphabet_l (ZFC.models_zf_l zfc) ownerκ parent oκ
  have powers := js_phalanx_owner_finite_powers_l (ZFC.models_zf_l zfc) owner loc
  have family :=
    (loc.measures_l (ZFC.models_zf_l zfc) owner.omega (ownerκ.read_source_l (ZFC.models_zf_l zfc)) ownerκ.code ownerκ.theory powers).transfer_l agree
  have reverse : Ea_agree_d ω κ X O := fun n D B hn space sub => (agree n D B hn space sub).symm
  have arrow := ultra.elementary_l (ZFC.models_zf_l zfc) parentModel.1 target.1
  obtain_dep ⟨κ', _, κImage⟩ := arrow.1.1.2.2 κ source.cardinal_mem
  have critical := ultra.critical_l (ZFC.models_zf_l zfc) source family ownerκ reverse loc pre.1.2.2.2.2.1
    parentModel target κImage
  obtain_dep ⟨_, sequence⟩ := ambient.hasCofinalSequence
  exact js_source_ultrapower_continuous_of_ambient_cofinality_l (ZFC.models_zf_l zfc) source parentModel target
    family ultra critical (arrow.1.1.input_mem_of_pairMember image) sequence.isLimitOrdinal
    image ambient avoid

private set_predicate Js_old_root_branch_seed_continuity_d /
    js_old_root_branch_seed_continuity_m (zero T G terminal a s) in M :=
  ⟪Rd_entry_d(s, terminal, T) → ∀ f, It_map_d(G, zero, s, f) →
    ∀ b, Rd_entry_d(a, b, f) → ∀ y ∈ b,
      ∃ x z, x ∈ a ∧ Rd_entry_d(x, z, f) ∧ y ∈ z⟫

/-- At a point of background cofinality τ, continuity propagates on the
    original branch to the specified terminal arrow. The limit case uses
    a representative on that branch and the original commuting triangles. -/
theoremₛ js_old_root_original_branch_seed_continuity_l
    {ω rootCode γ T Q G E zero terminal f τ a b : M.Domain}
    (tree : It_tree_d (ZFC.models_zf_l zfc) ω rootCode γ T Q G E)
    (empty : ∀ x, ¬ M.mem x zero)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) c)
    (terminalMap : It_map_d G zero terminal f)
    (avoid : Js_old_root_branch_payloads_avoid_d zfc ω T Q G E terminal τ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a) (image : Rd_entry_d a b f) :
    ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z f ∧ M.mem y z := by
  let diagram := tree.diagram
  obtain_dep ⟨_, sequence⟩ := ambient.hasCofinalSequence
  let φ : UnarySchema 5 := {
    code := closedₛ js_old_root_branch_seed_continuity_m
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 5 :=
    (((((⟨Fin.elim0, fun _ => zero⟩ : Env M 0).push zero).push T).push G).push terminal).push a
  have sat s : φ.denote ρ s ↔ Js_old_root_branch_seed_continuity_d zero T G terminal a s := by
    simp only [φ, schema_eval, js_old_root_branch_seed_continuity_sat_l (ZFC.models_zf_l zfc).1]
    rfl
  suffices step : ∀ s, (∀ k, M.mem k s → φ.denote ρ k) → φ.denote ρ s by
    have onBranch := diagram.map_bound_l (ZFC.models_zf_l zfc) terminalMap
    have ht := (diagram.order.bound zero terminal onBranch).2
    exact (sat terminal).mp (ZF.mem_ind_l M (ZFC.models_zf_l zfc) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) φ ρ step terminal)
      (diagram.order.refl terminal ht) f terminalMap b image
  intro s ih
  apply (sat s).mpr
  intro along g zeroS bₛ abₛ y ybₛ
  have hs := (diagram.order.bound s terminal along).1
  have os := diagram.order.ordinal.mem hs
  have rootRow := tree.root zero empty
  obtain_dep ⟨W, R, root, tw⟩ := literal zero rootCode rootRow
  have previous {k p a' : M.Domain} (ks : M.mem k s) (kS : Rd_entry_d k s T)
      (zeroK : It_map_d G zero k p) (aa' : Rd_entry_d a a' p) :=
    (sat k).mp (ih k ks) (diagram.order.trans k s terminal kS along) p zeroK a' aa'
  rcases os.classify (ZFC.models_zf_l zfc).1 with noMember | ⟨i, _, successor⟩ | limit
  · have eq := (ZFC.models_zf_l zfc).1.eq_of_same_members s zero (fun x => iff_of_false (noMember x) (empty x))
    subst s
    have aEq := diagram.identity zero g zeroS a bₛ abₛ
    obtain_dep ⟨x, xa, yx⟩ := sequence.isLimitOrdinal.2.2 y (aEq.symm ▸ ybₛ)
    have arrow := diagram.elementary zero zero g rootCode W R rootCode W R
      zeroS rootRow rootRow root.1 root.1
    obtain_dep ⟨z, _, xz⟩ := arrow.1.1.2.2 x
      (tw a (arrow.1.1.input_mem_of_pairMember abₛ) x xa)
    exact ⟨x, z, xa, xz, (diagram.identity zero g zeroS x z xz) ▸ yx⟩
  · obtain_dep ⟨k, c, d, e, j, p, pred, ownerRow, parentRow, targetRow, edge, move, kind⟩ :=
      tree.steps i s hs successor
    have hk := diagram.order.ordinal.transitive s hs k pred.1
    have kS := diagram.map_bound_l (ZFC.models_zf_l zfc) edge
    obtain_dep ⟨h, zeroK⟩ := diagram.map_l (ZFC.models_zf_l zfc) (diagram.order.root_l (ZFC.models_zf_l zfc) empty k hk)
    obtain_dep ⟨X, P, _parentAlphabet, parentModel, parent⟩ :=
      (tree.sources k d parentRow).mem_l (ZFC.models_zf_l zfc) (literal k d parentRow)
    obtain_dep ⟨Y, S, target, ty⟩ := literal s e targetRow
    have toParent := diagram.elementary zero k h rootCode W R d X P
      zeroK rootRow parentRow root.1 parentModel.1
    have incoming := diagram.elementary k s j d X P e Y S
      edge parentRow targetRow parentModel.1 target.1
    have fromRoot := diagram.elementary zero s g rootCode W R e Y S
      zeroS rootRow targetRow root.1 target.1
    obtain_dep ⟨a', a'X, aa'⟩ := toParent.1.1.2.2 a (fromRoot.1.1.input_mem_of_pairMember abₛ)
    obtain_dep ⟨b', _, a'b'⟩ := incoming.1.1.2.2 a' a'X
    have eq := fromRoot.1.1.1.2 a b' bₛ
      (diagram.comp zero k s h j g zeroK edge zeroS a a' b' aa' a'b') abₛ
    have a'b : Rd_entry_d a' bₛ j := eq ▸ a'b'
    have cont := previous pred.1 kS zeroK aa'
    have stepCont : ∀ v, M.mem v bₛ → ∃ u z, M.mem u a' ∧ Rd_entry_d u z j ∧ M.mem v z := by
      rcases kind with ⟨_, _, _, identity⟩ | active
      · intro v vb
        have a'bEq := identity a' bₛ a'b
        have limitA' := (toParent.limit_l (ZFC.models_zf_l zfc) tree.omega tw parent.transitive root parentModel aa').mp
          sequence.isLimitOrdinal
        obtain_dep ⟨u, ua', vu⟩ := limitA'.2.2 v (a'bEq.symm ▸ vb)
        obtain_dep ⟨z, _, uz⟩ := incoming.1.1.2.2 u (parent.transitive a' a'X u ua')
        exact ⟨u, z, ua', uz, (identity u z uz) ▸ vu⟩
      · have operation := active
        obtain_dep ⟨κ, L, F, _, _, _, _, payload, _⟩ := operation
        obtain_dep ⟨O, A, _ownerAlphabet, ownerModel, owner⟩ :=
          (tree.sources i c ownerRow).mem_l (ZFC.models_zf_l zfc) (literal i c ownerRow)
        have ambientA' := (js_collapsing_iteration_ambient_cofinality_l (ZFC.models_zf_l zfc) tree.omega tw
          parent.transitive root parentModel toParent aa' ambient sequence cont).1
        exact js_old_root_active_seed_continuity_l zfc ownerModel parentModel target ty owner parent
          active payload ambientA' (avoid i s k c d e j p κ L F along successor pred
            ownerRow parentRow targetRow edge move active payload) a'b
    obtain_dep ⟨u, v, ua', uv, yv⟩ := stepCont y ybₛ
    obtain_dep ⟨x, z, xa, xz, uz⟩ := cont u ua'
    obtain_dep ⟨w, _, zw⟩ := incoming.1.1.2.2 z (toParent.1.1.output_mem_of_pairMember xz)
    have vw := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) tree.omega parentModel target incoming uv zw).mp uz
    have xw := diagram.comp zero k s h j g zeroK edge zeroS x z w xz zw
    have wbₛ := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) tree.omega root target fromRoot xw abₛ).mp xa
    have bₛOrd := fromRoot.ordinal_l (ZFC.models_zf_l zfc) tree.omega tw ty root target abₛ sequence.isLimitOrdinal.1
    exact ⟨x, w, xa, xw, (bₛOrd.mem wbₛ).transitive v vw y yv⟩
  · obtain_dep ⟨e, targetRow⟩ := (diagram.model_domain s).mp hs
    obtain_dep ⟨Y, S, target, ty⟩ := literal s e targetRow
    have fromRoot := diagram.elementary zero s g rootCode W R e Y S
      zeroS rootRow targetRow root.1 target.1
    obtain_dep ⟨k, ks, kS, j, edge, u, uy⟩ :=
      tree.limits s hs limit e Y S targetRow target.1.1 y
        (ty bₛ (fromRoot.1.1.output_mem_of_pairMember abₛ) y ybₛ)
    have hk := diagram.order.ordinal.transitive s hs k ks
    obtain_dep ⟨h, zeroK⟩ := diagram.map_l (ZFC.models_zf_l zfc) (diagram.order.root_l (ZFC.models_zf_l zfc) empty k hk)
    obtain_dep ⟨d, parentRow⟩ := (diagram.model_domain k).mp hk
    obtain_dep ⟨X, P, parentModel, _⟩ := literal k d parentRow
    have toParent := diagram.elementary zero k h rootCode W R d X P
      zeroK rootRow parentRow root.1 parentModel.1
    have incoming := diagram.elementary k s j d X P e Y S
      edge parentRow targetRow parentModel.1 target.1
    obtain_dep ⟨a', a'X, aa'⟩ := toParent.1.1.2.2 a (fromRoot.1.1.input_mem_of_pairMember abₛ)
    obtain_dep ⟨b', _, a'b'⟩ := incoming.1.1.2.2 a' a'X
    have eq := fromRoot.1.1.1.2 a b' bₛ
      (diagram.comp zero k s h j g zeroK edge zeroS a a' b' aa' a'b') abₛ
    have a'b : Rd_entry_d a' bₛ j := eq ▸ a'b'
    have ua' := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) tree.omega parentModel target incoming uy a'b).mpr ybₛ
    obtain_dep ⟨x, z, xa, xz, uz⟩ := previous ks kS zeroK aa' u ua'
    obtain_dep ⟨w, _, zw⟩ := incoming.1.1.2.2 z (toParent.1.1.output_mem_of_pairMember xz)
    exact ⟨x, w, xa, diagram.comp zero k s h j g zeroK edge zeroS x z w xz zw,
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) tree.omega parentModel target incoming uy zw).mp uz⟩

/-- Use the produced continuity on the original competing arrow in the
    Round 120 native restriction and terminal owner contradiction. -/
theoremₛ js_local_core_old_root_critical_crossing_of_native_seed_l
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
    (otherTree : It_tree_d (ZFC.models_zf_l zfc) ω rootCode otherLength otherTreeTable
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
    (otherLiteral : ∀ i c, Rd_entry_d i c otherModelTable → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) c)
    (otherAvoid : Js_old_root_branch_payloads_avoid_d zfc ω otherTreeTable
      otherModelTable otherMapTable otherExtenderTable otherTip τ)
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
  have continuousG (a b : M.Domain) (_ha : M.mem a seedG) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a)
      (ab : Rd_entry_d a b g) :
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z g ∧ M.mem y z :=
    js_old_root_original_branch_seed_continuity_l zfc otherTree otherEmpty otherLiteral
      otherTerminalMap otherAvoid cf ab
  exact js_local_core_old_root_critical_crossing_of_native_restrictions_l zfc
    tree maps empty second firstExchange exchange τOrdinal ατ start payload terminalMap
    rootRow root hW tipRow tip hY stageRow stage firstCritical height limit tipBound
    otherTree.toIt_tree_core_d otherEmpty otherTerminalMap otherTipRow otherCritical κBelowOtherCrit
    sourceSpec targetSpec sourceFilter targetFilter strongF strongG continuousF continuousG
    allowedF allowedG rootRule tipRule leftDefault rightDefault tipFunctional rootLow
    ownerTransitive cutOwner cutEdge κBelowImageCut ownerImage κNotImage

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
