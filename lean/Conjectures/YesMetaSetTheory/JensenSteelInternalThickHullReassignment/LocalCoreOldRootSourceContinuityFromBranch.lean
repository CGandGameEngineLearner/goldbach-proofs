import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.LocalCoreOldRootNativeThickSeedProduction
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability.LocalCoreRootStability


/-! # Lemma 6.1 的原旧根枝连续性 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}} (zfc : M.Models ZFC)

/-- Read the exact source and measure family of the first discontinuous
    successor. The same shortest internal domain determines its ambient cofinality. -/
private theoremₛ js_old_root_source_active_gap_l
    {ω c d e j p κ L F O A X R Y S ownerAlphabet parentAlphabet a b τ : M.Domain}
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) c O A) (parentModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) d X R)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) e Y S) (ty : M.TransitiveSet Y)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ω ownerAlphabet O A)
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) ω ω parentAlphabet X R)
    (active : It_active_d (ZFC.models_zf_l zfc) ω c d e j p) (payload : It_payload_d p κ L F)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a) (image : Rd_entry_d a b j)
    (gap : ¬ (∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z j ∧ M.mem y z)) :
    Js_internal_cofinality_d X κ a ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ κ := by
  obtain_dep ⟨loc, agree, ultra⟩ :=
    active.read_l (ZFC.models_zf_l zfc) owner parent ownerModel parentModel target ty payload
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
  have aX := arrow.1.1.input_mem_of_pairMember image
  have cf := js_source_ultrapower_discontinuity_internal_cf_l (ZFC.models_zf_l zfc) source parentModel target
    family ultra critical aX sequence.isLimitOrdinal image gap
  exact ⟨cf, js_source_shortest_domain_has_ambient_cofinality_l (ZFC.models_zf_l zfc) source.omega
    source.transitive parentModel source.theory aX cf ambient⟩

/-- The least discontinuous original stage on the defined old-root branch
    is an active successor with a nonroot predecessor. Its original payload
    critical point is the internal cofinality of the transported source point. -/
theoremₛ js_old_root_source_discontinuity_from_branch_l
    {ω zero one β T Q G E A K N L D α τ terminal f rootCode W R a b : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l zfc) one β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l zfc) ω one T Q G D)
    (steps : ∀ i v, Rd_entry_d v terminal T → M.mem v β → M.mem one v →
      M.SuccessorOf v i → It_step_d (ZFC.models_zf_l zfc) ω T Q G E i v)
    (limits : ∀ v, Rd_entry_d v terminal T → M.mem v β → M.mem one v →
      M.IsLimitOrdinal v → It_limit_d T Q G v)
    (sources : ∀ i c, Rd_entry_d i c Q → It_source_d (ZFC.models_zf_l zfc) ω c)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) c)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (ατ : α = τ ∨ M.mem α τ)
    (terminalMap : It_map_d G zero terminal f)
    (rootRow : Rd_entry_d zero rootCode Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R)
    (tw : M.TransitiveSet W)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a) (image : Rd_entry_d a b f)
    (gap : ¬ (∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z f ∧ M.mem y z)) :
    ∃ v i k c d e j p κ len F h X P a' b',
      Rd_entry_d v terminal T ∧ M.SuccessorOf v i ∧ It_pred_d T k v ∧ M.mem one k ∧
      Rd_entry_d i c Q ∧ Rd_entry_d k d Q ∧ Rd_entry_d v e Q ∧ It_map_d G k v j ∧
      Rd_entry_d i p E ∧ It_active_d (ZFC.models_zf_l zfc) ω c d e j p ∧ It_payload_d p κ len F ∧
      It_map_d G zero k h ∧ Rd_entry_d a a' h ∧ Rd_entry_d a' b' j ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) d X P ∧ Js_internal_cofinality_d X κ a' ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ κ := by
  let order := tree.order
  obtain_dep ⟨_, sequence⟩ := ambient.hasCofinalSequence
  have afterRoots {v g : M.Domain} (route : It_map_d G zero v g) (different : v ≠ zero) :
      M.mem one v := by
    have zv := tree.map_order zero v g route
    have hv := (order.bound zero v zv).2
    have lower (roots : M.mem v one ∨ v = one) : False :=
      different (tree.map_root zero v g v route roots zv (order.refl v hv)).symm
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l zfc)) (order.ordinal.mem hv) (order.ordinal.mem tree.last_root)
      with equal | before | after
    · exact (lower (Or.inr equal)).elim
    · exact (lower (Or.inl before)).elim
    · exact after
  have prefixMap {k v g : M.Domain} (route : It_map_d G zero v g) (kv : Rd_entry_d k v T) :
      ∃ h, It_map_d G zero k h := by
    apply maps.available zero k (order.root_l (ZFC.models_zf_l zfc) empty k (order.bound k v kv).1)
    intro q zq qk different blocked
    have qv := order.trans q k v qk kv
    rcases blocked with before | last | drop
    · exact different (tree.map_root zero v g q route (Or.inl before) zq qv).symm
    · exact different (tree.map_root zero v g q route (Or.inr last) zq qv).symm
    · exact different (tree.map_drop zero v g q route drop zq qv)
  obtainₛ B, read := ⟪v ∈ β | Rd_entry_d(v, terminal, T) ∧ ∃ g b',
    It_map_d(G, zero, v, g) ∧ Rd_entry_d(a, b', g) ∧
    ¬ (∀ y ∈ b', ∃ x z, x ∈ a ∧ Rd_entry_d(x, z, g) ∧ y ∈ z)⟫ via (ZFC.models_zf_l zfc)
  have ht := (order.bound zero terminal (tree.map_order zero terminal f terminalMap)).2
  have htB := (read terminal).mpr ⟨ht, order.refl terminal ht, f, b, terminalMap, image, gap⟩
  obtain_dep ⟨v, hvB, least⟩ := order.ordinal.wellOrder.least B
    (fun q hq => ((read q).mp hq).1) ⟨terminal, htB⟩
  obtain_dep ⟨hv, vt, g, b', zeroV, ab', gapV⟩ := (read v).mp hvB
  have ov := order.ordinal.mem hv
  have previous {k h a' : M.Domain} (kv : M.mem k v) (kV : Rd_entry_d k v T)
      (zeroK : It_map_d G zero k h) (aa' : Rd_entry_d a a' h) :
      ∀ y, M.mem y a' → ∃ x z, M.mem x a ∧ Rd_entry_d x z h ∧ M.mem y z := by
    apply Classical.byContradiction
    intro fail
    have hkB := (read k).mpr ⟨order.ordinal.transitive v hv k kv,
      order.trans k v terminal kV vt, h, a', zeroK, aa', fail⟩
    rcases least k hkB with same | vk
    · have eq := (ZFC.models_zf_l zfc).1.eq_of_same_members v k same
      exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) v (eq.symm ▸ kv)
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) v (ov.transitive k kv v vk)
  by_cases vRoot : v = zero
  · subst v
    have self := maps.typed zero zero g rootCode W R rootCode W R
      zeroV rootRow rootRow root.1 root.1
    have identity {x y : M.Domain} (xy : Rd_entry_d x y g) : x = y := by
      obtain_dep ⟨z, _, yz⟩ := self.1.1.2.2 y (self.1.1.output_mem_of_pairMember xy)
      have equal := self.1.1.1.2 x z y
        (maps.commute zero zero zero g g g zeroV zeroV zeroV x y z xy yz) xy
      exact self.1.2 x y y xy (equal ▸ yz)
    exfalso
    apply gapV
    intro y yb'
    obtain_dep ⟨x, xa, yx⟩ := sequence.isLimitOrdinal.2.2 y ((identity ab').symm ▸ yb')
    obtain_dep ⟨z, _, xz⟩ := self.1.1.2.2 x
      (tw a (self.1.1.input_mem_of_pairMember ab') x xa)
    exact ⟨x, z, xa, xz, (identity xz) ▸ yx⟩
  have oneV := afterRoots zeroV vRoot
  obtain_dep ⟨e, targetRow⟩ := (tree.model_domain v).mp hv
  obtain_dep ⟨Y, S, target, ty⟩ := literal v e targetRow
  have intoStage := maps.typed zero v g rootCode W R e Y S
    zeroV rootRow targetRow root.1 target.1
  have factor {k d j X P : M.Domain} (edge : It_map_d G k v j)
      (parentRow : Rd_entry_d k d Q) (parent : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) d X P) :
      ∃ h a', It_map_d G zero k h ∧ Rd_entry_d a a' h ∧ Rd_entry_d a' b' j := by
    have kV := tree.map_order k v j edge
    obtain_dep ⟨h, zeroK⟩ := prefixMap zeroV kV
    have intoParent := maps.typed zero k h rootCode W R d X P
      zeroK rootRow parentRow root.1 parent.1
    have incoming := maps.typed k v j d X P e Y S edge parentRow targetRow parent.1 target.1
    obtain_dep ⟨a', a'X, aa'⟩ := intoParent.1.1.2.2 a (intoStage.1.1.input_mem_of_pairMember ab')
    obtain_dep ⟨b₀, _, a'b₀⟩ := incoming.1.1.2.2 a' a'X
    have same := intoStage.1.1.1.2 a b₀ b'
      (maps.commute zero k v h j g zeroK edge zeroV a a' b₀ aa' a'b₀) ab'
    exact ⟨h, a', zeroK, aa', same ▸ a'b₀⟩
  have lift {k d j X P h a' u w : M.Domain}
      (kv : M.mem k v) (edge : It_map_d G k v j)
      (parentRow : Rd_entry_d k d Q) (parent : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) d X P)
      (zeroK : It_map_d G zero k h) (aa' : Rd_entry_d a a' h)
      (ua' : M.mem u a') (uw : Rd_entry_d u w j) :
      ∃ x z, M.mem x a ∧ Rd_entry_d x z g ∧ M.mem w z := by
    have kV := tree.map_order k v j edge
    have intoParent := maps.typed zero k h rootCode W R d X P
      zeroK rootRow parentRow root.1 parent.1
    have incoming := maps.typed k v j d X P e Y S edge parentRow targetRow parent.1 target.1
    obtain_dep ⟨x, z, xa, xz, uz⟩ := previous kv kV zeroK aa' u ua'
    obtain_dep ⟨q, _, zq⟩ := incoming.1.1.2.2 z (intoParent.1.1.output_mem_of_pairMember xz)
    exact ⟨x, q, xa, maps.commute zero k v h j g zeroK edge zeroV x z q xz zq,
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) maps.omega parent target incoming uw zq).mp uz⟩
  rcases ov.classify (ZFC.models_zf_l zfc).1 with noMember | ⟨i, _, successor⟩ | limit
  · exact (noMember one oneV).elim
  · obtain_dep ⟨k, c, d, e₀, j, p, pred, ownerRow, parentRow, targetRow₀, edge, move, kind⟩ :=
      steps i v vt hv oneV successor
    have same := tree.models.2 v e₀ e targetRow₀ targetRow
    subst e₀
    obtain_dep ⟨X, P, parentAlphabet, parent, parentSource⟩ :=
      (sources k d parentRow).mem_l (ZFC.models_zf_l zfc) (literal k d parentRow)
    obtain_dep ⟨h, a', zeroK, aa', a'b'⟩ := factor edge parentRow parent
    have fromParent := maps.typed k v j d X P e Y S edge parentRow targetRow parent.1 target.1
    have fromRoot := maps.typed zero k h rootCode W R d X P
      zeroK rootRow parentRow root.1 parent.1
    have limitA' := (fromRoot.limit_l (ZFC.models_zf_l zfc) maps.omega tw parentSource.transitive root parent aa').mp
      sequence.isLimitOrdinal
    have gapStep : ¬ (∀ y, M.mem y b' → ∃ u w, M.mem u a' ∧ Rd_entry_d u w j ∧ M.mem y w) := by
      intro continuous
      apply gapV
      intro y yb'
      obtain_dep ⟨u, w, ua', uw, yw⟩ := continuous y yb'
      obtain_dep ⟨x, z, xa, xz, wz⟩ := lift pred.1 edge parentRow parent zeroK aa' ua' uw
      have bOrd := intoStage.ordinal_l (ZFC.models_zf_l zfc) maps.omega tw ty root target ab' sequence.isLimitOrdinal.1
      have zb' := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) maps.omega root target intoStage xz ab').mp xa
      exact ⟨x, z, xa, xz, (bOrd.mem zb').transitive w wz y yw⟩
    rcases kind with ⟨_, _, _, identity⟩ | active
    · exfalso
      apply gapStep
      intro y yb'
      obtain_dep ⟨u, ua', yu⟩ := limitA'.2.2 y ((identity a' b' a'b').symm ▸ yb')
      obtain_dep ⟨w, _, uw⟩ := fromParent.1.1.2.2 u
        (parentSource.transitive a' (fromParent.1.1.input_mem_of_pairMember a'b') u ua')
      exact ⟨u, w, ua', uw, (identity u w uw) ▸ yu⟩
    · have operation := active
      obtain_dep ⟨κ, len, F, _, _, _, _, payload, _⟩ := operation
      obtain_dep ⟨O, R₀, ownerAlphabet, owner, ownerSource⟩ :=
        (sources i c ownerRow).mem_l (ZFC.models_zf_l zfc) (literal i c ownerRow)
      have cont := previous pred.1 (tree.map_order k v j edge) zeroK aa'
      have ambientA' := (js_collapsing_iteration_ambient_cofinality_l (ZFC.models_zf_l zfc) maps.omega tw
        parentSource.transitive root parent fromRoot aa' ambient sequence cont).1
      obtain ⟨internal, criticalAmbient⟩ := js_old_root_source_active_gap_l zfc
        owner parent target ty ownerSource parentSource active payload ambientA' a'b' gapStep
      have notRoot (eq : k = zero) : False := by
        have κα := (js_local_core_exchange_root_iff_l (ZFC.models_zf_l zfc) tree empty second first
          exchange successor pred move payload).mp eq
        have oτ := ambient.isCardinal.1
        have κτ : M.mem κ τ := ατ.elim (fun equal => equal ▸ κα)
          (fun inside => oτ.transitive α inside κ κα)
        rcases internal.ambient_lower_l (ZFC.models_zf_l zfc) ambientA' with equal | below
        · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) κ (equal ▸ κτ)
        · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) τ (oτ.transitive κ κτ τ below)
      exact ⟨v, i, k, c, d, e, j, p, κ, len, F, h, X, P, a', b',
        vt, successor, pred, afterRoots zeroK notRoot, ownerRow, parentRow, targetRow,
        edge, move, active, payload, zeroK, aa', a'b', parent, internal, criticalAmbient⟩
  · exfalso
    apply gapV
    intro y yb'
    obtain_dep ⟨k, kv, kV, j, edge, u, uy⟩ := limits v vt hv oneV limit e Y S
      targetRow target.1.1 y (ty b' (intoStage.1.1.output_mem_of_pairMember ab') y yb')
    obtain_dep ⟨d, parentRow⟩ := (tree.model_domain k).mp (order.bound k v kV).1
    obtain_dep ⟨X, P, parent, _⟩ := literal k d parentRow
    obtain_dep ⟨h, a', zeroK, aa', a'b'⟩ := factor edge parentRow parent
    have incoming := maps.typed k v j d X P e Y S edge parentRow targetRow parent.1 target.1
    have ua' := (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) (ZFC.models_zf_l zfc) maps.omega parent target incoming uy a'b').mpr yb'
    exact lift kv edge parentRow parent zeroK aa' ua' uy

/-- A payload after the first old-root step is read from the designated
    construction archive at its actual index and critical point. A restricted
    payload is compared pointwise with the original full extender. -/
def Js_old_root_source_tail_archive_d
    (ω one T Q G E terminal archive : M.Domain) : Prop :=
  ∀ v i k c d e j p κ len F,
    Rd_entry_d v terminal T → M.SuccessorOf v i → It_pred_d T k v → M.mem one k →
    Rd_entry_d i c Q → Rd_entry_d k d Q → Rd_entry_d v e Q → It_map_d G k v j →
    Rd_entry_d i p E → It_active_d (ZFC.models_zf_l zfc) ω c d e j p → It_payload_d p κ len F →
    ∃ row index full, M.mem row archive ∧ Rd_triple_d row index κ full ∧
      ((len = index ∧ F = full) ∨
        (M.mem len index ∧ ∀ arg value, Rd_entry_d arg value F ↔
          (∃ n, M.mem n ω ∧ Fn0_d n len arg) ∧ Rd_entry_d arg value full))

/-- The original first successor is continuous at the indicated cofinality.
    A longer defined branch has the same continuity when its later actual
    payloads can be read from the indicated forbidden-cofinality archive. -/
theoremₛ js_old_root_source_seed_continuity_from_branch_l
    {ω zero one β T Q G E A K N L D α τ terminal f s i p e h rootCode W R a b : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l zfc) one β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l zfc) ω one T Q G D)
    (steps : ∀ i v, Rd_entry_d v terminal T → M.mem v β → M.mem one v →
      M.SuccessorOf v i → It_step_d (ZFC.models_zf_l zfc) ω T Q G E i v)
    (limits : ∀ v, Rd_entry_d v terminal T → M.mem v β → M.mem one v →
      M.IsLimitOrdinal v → It_limit_d T Q G v)
    (sources : ∀ i c, Rd_entry_d i c Q → It_source_d (ZFC.models_zf_l zfc) ω c)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) c)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (ατ : α = τ ∨ M.mem α τ)
    (start : Js_cover_branch_start_d one β T G E zero terminal s i p e h)
    (terminalMap : It_map_d G zero terminal f)
    (rootRow : Rd_entry_d zero rootCode Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) rootCode W R)
    (tw : M.TransitiveSet W)
    (tail : terminal = s ∨ ∃ archive,
      Js_old_root_source_tail_archive_d zfc ω one T Q G E terminal archive ∧
      ∀ {row index κ full}, M.mem row archive → Rd_triple_d row index κ full →
        ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ κ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a) (image : Rd_entry_d a b f) :
    ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z f ∧ M.mem y z := by
  apply Classical.byContradiction
  intro gap
  obtain_dep ⟨v, j, k, c, d, q, g, p₀, κ, len, F, _, _, _, _, _, vt, successor,
    pred, oneK, ownerRow, parentRow, targetRow, edge, move, active, payload, _, _, _, _, _, cf⟩ :=
    js_old_root_source_discontinuity_from_branch_l zfc tree maps steps limits sources literal
      empty second first exchange ατ terminalMap rootRow root tw ambient image gap
  rcases tail with last | ⟨archive, readRow, forbidden⟩
  · have kV := tree.map_order k v g edge
    have kt := tree.order.trans k v terminal kV vt
    have os := tree.order.ordinal.mem start.node
    have ks : M.mem k s := (tree.order.forward v terminal vt).elim
      (fun same => (same.trans last) ▸ pred.1)
      (fun lower => os.transitive v (last ▸ lower) k pred.1)
    rcases start.least k oneK kt with equal | later
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) s (equal.symm ▸ ks)
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l zfc)) s (os.transitive k ks s later)
  · obtain_dep ⟨row, index, full, member, tag, _⟩ := readRow v j k c d q g p₀ κ len F
      vt successor pred oneK ownerRow parentRow targetRow edge move active payload
    exact forbidden member tag cf

/-- Supply the source continuity required by the original terminal owner
    exclusion. The original opposing leg is handled by the Round 121 theorem. -/
theoremₛ js_local_core_old_root_critical_crossing_of_source_branch_l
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
    (steps : ∀ i v, Rd_entry_d v terminalNode treeTable → M.mem v β → M.mem one v →
      M.SuccessorOf v i → It_step_d (ZFC.models_zf_l zfc) ω treeTable modelTable mapTable extenderTable i v)
    (limits : ∀ v, Rd_entry_d v terminalNode treeTable → M.mem v β → M.mem one v →
      M.IsLimitOrdinal v → It_limit_d treeTable modelTable mapTable v)
    (sources : ∀ i c, Rd_entry_d i c modelTable → It_source_d (ZFC.models_zf_l zfc) ω c)
    (literal : ∀ i c, Rd_entry_d i c modelTable → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) c)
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
    (sourceTail : terminalNode = s ∨ ∃ archive,
      Js_old_root_source_tail_archive_d zfc ω one treeTable modelTable mapTable extenderTable
        terminalNode archive ∧
      ∀ {row index point full}, M.mem row archive → Rd_triple_d row index point full →
        ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ point)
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
  have continuousF (a b : M.Domain) (_inSeed : M.mem a seedF)
      (cofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc))) τ a) (image : Rd_entry_d a b f) :
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ Rd_entry_d x z f ∧ M.mem y z :=
    js_old_root_source_seed_continuity_from_branch_l zfc tree maps steps limits sources literal
      empty second firstExchange exchange ατ start terminalMap rootRow root hW sourceTail
      cofinality image
  exact js_local_core_old_root_critical_crossing_of_native_seed_l zfc tree maps empty second
    firstExchange exchange τOrdinal ατ start payload terminalMap rootRow root hW tipRow tip hY
    stageRow stage firstCritical height limit tipBound otherTree otherEmpty otherTerminalMap
    otherTipRow otherCritical κBelowOtherCrit sourceSpec targetSpec sourceFilter targetFilter
    strongF strongG continuousF otherLiteral otherAvoid allowedF allowedG rootRule tipRule
    leftDefault rightDefault tipFunctional rootLow ownerTransitive cutOwner cutEdge
    κBelowImageCut ownerImage κNotImage

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
