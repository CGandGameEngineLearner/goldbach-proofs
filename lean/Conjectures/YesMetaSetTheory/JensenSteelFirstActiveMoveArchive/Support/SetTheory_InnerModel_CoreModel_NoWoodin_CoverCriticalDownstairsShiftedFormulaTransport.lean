import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsShiftedRepresentative

/-! # 同临界点活动复制保持共同成员的存在 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def js_downstairs_overlap_m : Formula 1 2 :=
  .existsMem (.bound 1) (.mem .newest (.bound 1))

private theoremₛ js_downstairs_overlap_read_l
    {c X R : M.Domain} (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (x y : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1).Domain) :
    Formula.satisfies (sr_pair_env_l x y) js_downstairs_overlap_m ↔
      ∃ z, Rd_entry_d z x.val R ∧ Rd_entry_d z y.val R := by
  simp only [js_downstairs_overlap_m, Formula.satisfies_existsMem_iff, Formula.satisfies_mem_iff]
  change (∃ z : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1).Domain,
    Rd_entry_d z.val x.val R ∧ Rd_entry_d z.val y.val R) ↔ _
  exact ⟨fun ⟨z, zx, zy⟩ => ⟨z.val, zx, zy⟩,
    fun ⟨z, zx, zy⟩ => ⟨⟨z, (model.2.2.2 z x.val zx).1⟩, zx, zy⟩⟩

private theoremₛ js_downstairs_native_overlap_l
    {c X R : M.Domain} (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (trans : M.TransitiveSet X)
    (x y : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain) :
    Formula.satisfies (sr_pair_env_l x y) js_downstairs_overlap_m ↔
      ∃ z, M.mem z x.val ∧ M.mem z y.val := by
  refine (js_downstairs_overlap_read_l Z model.1 x y).trans ?_
  exact exists_congr fun z => and_congr
    ⟨fun h => ((model.2 z x.val).mp h).2.2,
      fun h => (model.2 z x.val).mpr ⟨trans x.val x.property z h, x.property, h⟩⟩
    ⟨fun h => ((model.2 z y.val).mp h).2.2,
      fun h => (model.2 z y.val).mpr ⟨trans y.val y.property z h, y.property, h⟩⟩

private def Js_downstairs_overlap_point_d (X f g s : M.Domain) : Prop :=
  ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ Rd_entry_d s x f ∧ Rd_entry_d s y g ∧
    ∃ z, M.mem z x ∧ M.mem z y

private theoremₛ js_downstairs_overlap_set_l
    {ω κ K X R c D f g : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dX : M.mem D X)
    (fX : M.mem f X) (gX : M.mem g X) (ff : Fn0_d D X f) (gg : Fn0_d D X g) :
    ∃ A, M.mem A X ∧ ∀ s, M.mem s A ↔ M.mem s D ∧ Js_downstairs_overlap_point_d X f g s := by
  obtain_dep ⟨B, bX, bf⟩ := (source.algebra_l (ZF.modelsKP Z)).envelope_l fX
  obtain_dep ⟨C, cX, cg⟩ := (source.algebra_l (ZF.modelsKP Z)).envelope_l gX
  let env : Env M 4 := ⟨Fin.cases f (Fin.cases g (Fin.cases B (fun _ => C))), fun _ => D⟩
  let body : Formula 1 7 := .existsMem (.bound 1) (.mem .newest (.bound 1))
  have bodyDelta : body.IsDelta0 := .existsMem _ (.mem ..)
  let psi : Delta0UnarySchema 4 := {
    code := closedₛ[by simp -implicitDefEqProofs [body, Definitional.Formula.FreeClosed]]
      Formula.existsMem (.bound 3) (Formula.existsMem (.bound 5)
        (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 3))
          (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) body)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) bodyDelta))) }
  have read s : psi.toUnarySchema.denote env s ↔
      ∃ x, M.mem x B ∧ ∃ y, M.mem y C ∧ Rd_entry_d s x f ∧ Rd_entry_d s y g ∧
        ∃ z, M.mem z x ∧ M.mem z y := by
    simp only [schema_eval, psi, body, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1] <;> rfl
  obtain_dep ⟨A, aX, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive mx source.theory
    psi.toUnarySchema psi.delta0 env (Fin.cases fX (Fin.cases gX (Fin.cases bX (fun _ => cX)))) dX
  refine ⟨A, aX, fun s => (spec s).trans (and_congr_right fun _ => (read s).trans ⟨?_, ?_⟩)⟩
  · rintro ⟨x, _, y, _, fx, gy, h⟩
    exact ⟨x, (ff.bound_l fx).2, y, (gg.bound_l gy).2, fx, gy, h⟩
  · rintro ⟨x, _, y, _, fx, gy, h⟩
    exact ⟨x, (bf s x fx).2, y, (cg s y gy).2, fx, gy, h⟩

private theoremₛ js_downstairs_overlap_filter_l
    {D X U A f g : M.Domain} (ultra : Sf_ultra_d X D U) (aX : M.mem A X)
    (test : ∀ s, M.mem s A ↔ M.mem s D ∧ Js_downstairs_overlap_point_d X f g s) :
    M.mem A U ↔ ∃ B, M.mem B U ∧ ∀ s, M.mem s B → Js_downstairs_overlap_point_d X f g s := by
  refine ⟨fun h => ⟨A, h, fun s hs => ((test s).mp hs).2⟩, ?_⟩
  rintro ⟨B, hB, property⟩
  exact ultra.upward B A hB aX (fun s hs => ((test s).mp hs).1)
    (fun s hs => (test s).mpr ⟨ultra.base.bounds B hB s hs, property s hs⟩)

/-- 在原有限支撑商上读取有界公式。改用公式关系时，带标签的节点、
    商投影及代表元保持原值。 -/
private theoremₛ js_downstairs_overlap_quotient_l
    {ω κ K L X R c F J O B A p H V q C W e a U f g E P : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O B A p H V) (limit : Di_limit_d A p H V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W)
    (aU : Rd_entry_d a U F) (fE : Ep_repr_d q a f E) (gP : Ep_repr_d q a g P) :
    (∃ x, Rd_entry_d x E W ∧ Rd_entry_d x P W) ↔
      ∃ D, M.mem D U ∧ ∀ s, M.mem s D → Js_downstairs_overlap_point_d X f g s := by
  obtain_dep ⟨id, ident, pairs⟩ :=
    smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (X := C) (c := e) source.omega
  have elementary := system.toEp_graph_d.elementary_l Z source family coherent
  obtain_dep ⟨Q, T, B', V', e', W', _, _, point, truth, changed, changedLimit, _, relate⟩ :=
    ep_formula_system_l Z source mx family system limit model elementary model ident
      js_downstairs_overlap_m (by simp -implicitDefEqProofs [js_downstairs_overlap_m, Definitional.Formula.FreeClosed])
  have hE : M.mem E C := by
    obtain_dep ⟨u, _, _, _, uE⟩ := fE
    exact (limit.projection.bound_l uE).2
  have hP : M.mem P C := by
    obtain_dep ⟨u, _, _, _, uP⟩ := gP
    exact (limit.projection.bound_l uP).2
  have qp := (ep_repr_atoms_l Z family changed changedLimit aU fE gP).2
  have identity := relate E P E P ((pairs E E).mpr ⟨hE, rfl⟩) ((pairs P P).mpr ⟨hP, rfl⟩)
  have quotient := js_downstairs_overlap_read_l Z model ⟨E, hE⟩ ⟨P, hP⟩
  refine quotient.symm.trans ((truth ⟨E, hE⟩ ⟨P, hP⟩).symm.trans (identity.symm.trans (qp.trans ?_)))
  refine exists_congr fun D => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, hx, y, hy, fx, gy, xy⟩
    exact ⟨x, hx, y, hy, fx, gy, (js_downstairs_native_overlap_l Z mx source.transitive ⟨x, hx⟩ ⟨y, hy⟩).mp
      ((point ⟨x, hx⟩ ⟨y, hy⟩).mp xy)⟩
  · rintro ⟨x, hx, y, hy, fx, gy, xy⟩
    exact ⟨x, hx, y, hy, fx, gy, (point ⟨x, hx⟩ ⟨y, hy⟩).mpr
      ((js_downstairs_native_overlap_l Z mx source.transitive ⟨x, hx⟩ ⟨y, hy⟩).mpr xy)⟩

private theoremₛ js_downstairs_overlap_point_copy_l
    {ω κ κ' K K' X R Y S c d π n D f g f' g' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ') (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (ff : Fn0_d D X f) (gg : Fn0_d D X g)
    (fcopy : Js_early_root_rep_d π D Y f f') (gcopy : Js_early_root_rep_d π D Y g g') :
    ∀ s, M.mem s D → (Js_downstairs_overlap_point_d X f g s ↔ Js_downstairs_overlap_point_d Y f' g' s) := by
  have fv := fcopy.value_l Z source target mx my map crit hn space
  have gv := gcopy.value_l Z source target mx my map crit hn space
  have ff' := (fcopy.read_l Z target.transitive).2.1
  have gg' := (gcopy.read_l Z target.transitive).2.1
  intro s hs
  obtain_dep ⟨x, xX, sx⟩ := ff.2.1 s hs
  obtain_dep ⟨y, yX, sy⟩ := gg.2.1 s hs
  obtain_dep ⟨x', xY, xx⟩ := map.1.1.2.2 x xX
  obtain_dep ⟨y', yY, yy⟩ := map.1.1.2.2 y yX
  have sx' := (fv s x x' hs xx).mp sx
  have sy' := (gv s y y' hs yy).mp sy
  have elem := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mx.1 my.1 map js_downstairs_overlap_m
    (by simp -implicitDefEqProofs [js_downstairs_overlap_m, Definitional.Formula.FreeClosed])
    (sr_pair_env_l ⟨x, xX⟩ ⟨y, yX⟩) (sr_pair_env_l ⟨x', xY⟩ ⟨y', yY⟩)
    (Fin.cases yy (fun _ => xx))
  have overlap := (js_downstairs_native_overlap_l Z mx source.transitive ⟨x, xX⟩ ⟨y, yX⟩).symm.trans
    (elem.trans (js_downstairs_native_overlap_l Z my target.transitive ⟨x', xY⟩ ⟨y', yY⟩))
  constructor
  · rintro ⟨a, aX, b, bX, sa, sb, witness⟩
    have ea := ff.2.2 s hs a aX x xX sa sx
    have eb := gg.2.2 s hs b bX y yX sb sy
    exact ⟨x', xY, y', yY, sx', sy', overlap.mp (ea ▸ eb ▸ witness)⟩
  · rintro ⟨a, aY, b, bY, sa, sb, witness⟩
    have ea := ff'.2.2 s hs a aY x' xY sa sx'
    have eb := gg'.2.2 s hs b bY y' yY sb sy'
    exact ⟨x, xX, y, yX, sx, sy, overlap.mpr (ea ▸ eb ▸ witness)⟩

/-- 第 116 轮的实际活动后继复制图保持并反映 `∃ z ∈ E, z ∈ P`。
    上方有共同成员时，可取得下方共同成员以及它在同一复制图上的像。 -/
theoremₛ js_cover_downstairs_shifted_active_overlap_l
    {ω κ κ' KX KY KN KN' X R Y S N T N' T' c d b b' π σ
      L L' F F' p₀ p₁ e e' j j' : M.Domain}
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KX X R) (parent' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω KN' N' T')
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (payload : It_payload_d p₀ κ L F) (payload' : It_payload_d p₁ κ L' F')
    (active : It_active_d Z ω b c e j p₀) (active' : It_active_d Z ω b' d e' j' p₁) :
    ∃ C W C' W' k,
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' C' W' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X C j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y C' j' ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C C' ∧
      (∀ E P E' P', Rd_entry_d E E' k → Rd_entry_d P P' k →
        (Rd_entry_d E P W ↔ Rd_entry_d E' P' W')) ∧
      (∀ x x' E E', Rd_entry_d x x' π → Rd_entry_d x E j → Rd_entry_d x' E' j' →
        Rd_entry_d E E' k) ∧
      (∀ E P E' P', Rd_entry_d E E' k → Rd_entry_d P P' k →
        ((∃ z, Rd_entry_d z E W ∧ Rd_entry_d z P W) ↔
          (∃ z', Rd_entry_d z' E' W' ∧ Rd_entry_d z' P' W'))) ∧
      (∀ E P E' P', Rd_entry_d E E' k → Rd_entry_d P P' k →
        (∃ z', Rd_entry_d z' E' W' ∧ Rd_entry_d z' P' W') →
        ∃ z z', Rd_entry_d z E W ∧ Rd_entry_d z P W ∧ Rd_entry_d z z' k ∧
          Rd_entry_d z' E' W' ∧ Rd_entry_d z' P' W') ∧
      (Wf_rel_d C' W' → Wf_rel_d C W) := by
  obtain_dep ⟨J, O, B, A, p, V, H, q, C, W, J', O', B', A', p', V', H', q', C', W', k,
    system, limit, system', limit', model, model', arrow, arrow', injection, relation, _, lifted, square, wf⟩ :=
    js_cover_downstairs_shifted_active_successor_l Z parent parent' owner owner' mx my mn mn'
      root critical map κfixed low length extender payload payload' active active'
  obtain_dep ⟨loc, agree, _, _, _, _, _, _, _, _, _, _, _, source, _⟩ :=
    active.system_l Z owner parent mn mx payload
  obtain_dep ⟨loc', agree', _, _, _, _, _, _, _, _, _, _, _, target, _⟩ :=
    active'.system_l Z owner' parent' mn' my payload'
  have native := loc.measures_l Z owner.omega (owner.read_source_l Z) owner.code owner.theory
    (js_phalanx_owner_finite_powers_l Z owner loc)
  have native' := loc'.measures_l Z owner'.omega (owner'.read_source_l Z) owner'.code owner'.theory
    (js_phalanx_owner_finite_powers_l Z owner' loc')
  have family := native.transfer_l agree
  have family' := native'.transfer_l agree'
  have coherent := (loc.coherent_l Z (owner.read_source_l Z) owner.code).transfer_l Z agree
  have coherent' := (loc'.coherent_l Z (owner'.read_source_l Z) owner'.code).transfer_l Z agree'
  have hκ := map.1.1.input_mem_of_pairMember κfixed
  have hκ' := map.1.1.output_mem_of_pairMember κfixed
  have ord := (loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code).1
  have ord' := (loc'.ordinals_l (ZF.modelsKP Z) owner'.transitive owner'.code).1
  obtain_dep ⟨_, sourceOwner⟩ := owner.rebase_l hκ source.below
    (sc_ordinal_small_l Z owner.omega owner.transitive mn owner.theory hκ ord)
  obtain_dep ⟨_, targetOwner⟩ := owner'.rebase_l hκ' target.below
    (sc_ordinal_small_l Z owner'.omega owner'.transitive mn' owner'.theory hκ' ord')
  have atSupport {n D a a' f g f' g' E P E' P' : M.Domain}
      (hn : M.mem n ω) (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
      (aσ : Rd_entry_d a a' σ) (hf : M.mem f X) (hg : M.mem g X)
      (ff : Fn0_d D X f) (gg : Fn0_d D X g)
      (fc : Js_early_root_rep_d π D Y f f') (gc : Js_early_root_rep_d π D Y g g')
      (fE : Ep_repr_d q a f E) (gP : Ep_repr_d q a g P)
      (fE' : Ep_repr_d q' a' f' E') (gP' : Ep_repr_d q' a' g' P') :
      (∃ z, Rd_entry_d z E W ∧ Rd_entry_d z P W) ↔
        (∃ z', Rd_entry_d z' E' W' ∧ Rd_entry_d z' P' W') := by
    obtain_dep ⟨U, aU⟩ := family.total n a hn ha
    have uN := (rd_entry_transitive_l owner.transitive (map.1.1.input_mem_of_pairMember extender) aU).2
    obtain_dep ⟨U', _, uImage⟩ := map.1.1.2.2 U uN
    have aU' := (map.entry_l Z owner.omega owner.transitive owner'.transitive mn mn' aσ uImage extender).mp aU
    have ha' := (map.function_l Z owner.omega owner.transitive owner'.transitive mn mn'
      (map.natural_l Z owner.omega owner.transitive owner'.transitive mn mn' owner.omega_mem n hn)
      length aσ).mp ha
    obtain_dep ⟨D₀, dX, read⟩ := js_downstairs_overlap_set_l Z source mx
      (source.space_mem_l Z hn space) hf hg ff gg
    have sub : M.MemberSubset D₀ D := fun s hs => ((read s).mp hs).1
    have dN := (agree n D D₀ hn space sub).mpr dX
    obtain_dep ⟨fixed, measure⟩ := js_cover_early_root_measure_l Z sourceOwner targetOwner
      mn mn' map κfixed low hn space extender aσ native' aU aU' dN sub
    have dY := (agree' n D D₀ hn space sub).mp (map.1.1.output_mem_of_pairMember fixed)
    have point := js_downstairs_overlap_point_copy_l Z source target mx my root critical hn space ff gg fc gc
    have read' s := (read s).trans (and_congr_right fun hs => point s hs)
    have old := js_downstairs_overlap_quotient_l Z source mx family coherent system limit model aU fE gP
    have new := js_downstairs_overlap_quotient_l Z target my family' coherent' system' limit' model' aU' fE' gP'
    have oldFilter := js_downstairs_overlap_filter_l (family.at_l Z.1 aU ha space) dX read
    have newFilter := js_downstairs_overlap_filter_l (family'.at_l Z.1 aU' ha' space) dY read'
    exact old.trans (oldFilter.symm.trans (measure.trans (newFilter.trans new.symm)))
  have common {E a m D f s n Q : M.Domain}
      (hm : M.mem m ω) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
      (hf : M.mem f X) (ff : Fn0_d D X f) (fE : Ep_repr_d q a f E)
      (hn : M.mem n ω) (hs : Fn0_d n L s) (space' : Ep_space_d κ n Q)
      (hsJ : M.mem s J) (edge : Rd_entry_d a s O) :
      ∃ g, M.mem g X ∧ Fn0_d Q X g ∧ Ep_repr_d q s g E := by
    obtain_dep ⟨_, _, r, m', n', _, _, hr, hs', comp⟩ := (system.order_spec a s).mp edge
    have em := comp.1.domain_eq_l Z.1 ha
    have en := hs'.domain_eq_l Z.1 hs
    subst m' n'
    obtain_dep ⟨g, hg, gg, _, gE⟩ := ep_repr_reindex_l Z source family system limit
      hm hn hr hsJ hs comp space space' hf ff fE
    exact ⟨g, hg, gg, gE⟩
  have overlap E P E' P' (edgeE : Rd_entry_d E E' k) (edgeP : Rd_entry_d P P' k) :
      (∃ z, Rd_entry_d z E W ∧ Rd_entry_d z P W) ↔
        (∃ z', Rd_entry_d z' E' W' ∧ Rd_entry_d z' P' W') := by
    obtain_dep ⟨m, a, D, f, hm, haJ, ha, space, hf, ff, fE⟩ :=
      ep_repr_surjective_l Z family system limit (injection.1.input_mem_of_pairMember edgeE)
    obtain_dep ⟨n, t, Q, g, hn, htJ, ht, space', hg, gg, gP⟩ :=
      ep_repr_surjective_l Z family system limit (injection.1.input_mem_of_pairMember edgeP)
    obtain_dep ⟨s, hsJ, aEdge, tEdge⟩ := system.order.directed a t haJ htJ
    obtain_dep ⟨l, hl, hs, _⟩ := (system.indices s).mp hsJ
    obtain_dep ⟨D₁, _, shared⟩ := source.space_l Z hl
    obtain_dep ⟨u, hu, uu, uE⟩ := common hm ha space hf ff fE hl hs shared hsJ aEdge
    obtain_dep ⟨v, hv, vv, vP⟩ := common hn ht space' hg gg gP hl hs shared hsJ tEdge
    obtain_dep ⟨s', u', E₀, ss', uc, uE', eEdge⟩ := lifted l D₁ s u E hl hs shared uu uE
    obtain_dep ⟨t', v', P₀, st', vc, vP', pEdge⟩ := lifted l D₁ s v P hl hs shared vv vP
    have sameSupport := map.1.1.1.2 s s' t' ss' st'
    have sameE := injection.1.1.2 E E₀ E' eEdge edgeE
    have sameP := injection.1.1.2 P P₀ P' pEdge edgeP
    subst t' E₀ P₀
    exact atSupport hl hs shared ss' hu hv uu vv uc vc uE vP uE' vP'
  have witness E P E' P' (edgeE : Rd_entry_d E E' k) (edgeP : Rd_entry_d P P' k)
      (upper : ∃ z', Rd_entry_d z' E' W' ∧ Rd_entry_d z' P' W') :
      ∃ z z', Rd_entry_d z E W ∧ Rd_entry_d z P W ∧ Rd_entry_d z z' k ∧
        Rd_entry_d z' E' W' ∧ Rd_entry_d z' P' W' := by
    obtain_dep ⟨z, zE, zP⟩ := (overlap E P E' P' edgeE edgeP).mpr upper
    obtain_dep ⟨z', _, zz'⟩ := injection.1.2.2 z (limit.bounded z E zE).1
    exact ⟨z, z', zE, zP, zz', (relation z E z' E' zz' edgeE).mp zE,
      (relation z P z' P' zz' edgeP).mp zP⟩
  exact ⟨C, W, C', W', k, model, model', arrow, arrow', injection, relation, square, overlap, witness, wf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
