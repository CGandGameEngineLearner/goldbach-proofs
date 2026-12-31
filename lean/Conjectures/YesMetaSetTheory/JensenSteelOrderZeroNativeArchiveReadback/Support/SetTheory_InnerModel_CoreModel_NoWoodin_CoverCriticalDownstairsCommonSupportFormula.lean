import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsShiftedRepresentative
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.Model.SetTheory.ReducedPower.DeltaImage

/-! # 同临界点活动后继的有限参数公式复制 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def Js_downstairs_formula_point_d {X R : M.Domain}
    (nonempty : ∃ x, M.mem x X)
    {m : Nat} (φ : Formula 1 m) (f : Fin m → M.Domain) (s : M.Domain) : Prop :=
  ∀ ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) nonempty) m,
    (∀ i, Rd_entry_d s (ρ.bound i).val (f i)) → Formula.satisfies ρ φ

private noncomputable def js_downstairs_formula_entry_m {m : Nat} (i : Fin m) :
    Formula 1 (m + (m + 1)) :=
  rd_entry0_m (.bound (Fin.natAdd m (0 : Fin (m + 1)))) (.bound (Fin.castAdd (m + 1) i))
    (.bound (Fin.natAdd m i.succ))

private noncomputable def js_downstairs_formula_test_m {m : Nat} (φ : Formula 1 m) :
    Formula 1 (m + 1) :=
  rb_forall_m (n := m) (.imp (rb_conj_m (n := m) js_downstairs_formula_entry_m)
    (φ.rename (Fin.castAdd (m + 1))))

private theorem js_downstairs_formula_test_closed_l {m : Nat} (φ : Formula 1 m)
    (hφ : φ.FreeClosed) : (js_downstairs_formula_test_m φ).FreeClosed := by
  unfold js_downstairs_formula_test_m
  refine (rb_forall_closed_l _).mpr
    ⟨(rb_conj_closed_l _).mpr ?_, (Definitional.Formula.freeClosed_rename _ _).mpr hφ⟩
  intro i
  unfold js_downstairs_formula_entry_m
  exact rd_entry0_m_freeClosed _ _ _ rfl rfl rfl

/-- 在施加源内分离公式的完整逐点真值集。函数与各坐标参数都是源内对象。 -/
private theoremₛ js_downstairs_formula_set_l {ω κ K X R c D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dX : M.mem D X)
    {m : Nat} (φ : Formula 1 m) (hφ : φ.FreeClosed)
    (f : Fin m → M.Domain) (hf : ∀ i, M.mem (f i) X) :
    ∃ A, M.mem A X ∧
      ∀ s, M.mem s A ↔ M.mem s D ∧ Js_downstairs_formula_point_d Z (R := R) mx.1.2.1 φ f s := by
  let ne : Nonempty {x : M.Domain // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
  let N := rt_model_l X ne
  let ρ : Env N m := ⟨fun i => ⟨f i, hf i⟩, fun _ => ⟨ω, source.omega_mem⟩⟩
  let test : UnarySchema m := {
    code := closedₛ[js_downstairs_formula_test_closed_l φ hφ] (js_downstairs_formula_test_m φ) }
  have read (s : N.Domain) :
      test.denote ρ s ↔ Js_downstairs_formula_point_d Z (R := R) mx.1.2.1 φ f s.val := by
    simp only [schema_read, test]
    rw [js_downstairs_formula_test_m, rb_forall_sat_l]
    have body (v : Fin m → N.Domain) :
        Formula.satisfies (⟨Fin.addCases v (ρ.push s).bound, ρ.free⟩ : Env N (m + (m + 1)))
          (.imp (rb_conj_m (n := m) js_downstairs_formula_entry_m) (φ.rename (Fin.castAdd (m + 1)))) ↔
          ((∀ i, Rd_entry_d s.val (v i).val (f i)) → Formula.satisfies (⟨v, ρ.free⟩ : Env N m) φ) := by
      let θ : Env N (m + (m + 1)) := ⟨Fin.addCases v (ρ.push s).bound, ρ.free⟩
      have entry (i : Fin m) : Formula.satisfies θ (js_downstairs_formula_entry_m i) ↔
          Rd_entry_d s.val (v i).val (f i) := by
        rw [js_downstairs_formula_entry_m]
        refine (rt_model_delta_l source.transitive ne (rd_entry0_delta_l ..) θ).trans ?_
        rw [rd_entry0_sat_l Z.1]
        change Rd_entry_d
          (θ.bound (Fin.natAdd m (0 : Fin (m + 1)))).val
          (θ.bound (Fin.castAdd (m + 1) i)).val
          (θ.bound (Fin.natAdd m i.succ)).val ↔ _
        simp only [θ, Fin.addCases_left, Fin.addCases_right]
        rfl
      have matrix : Formula.satisfies θ (rb_conj_m (n := m) js_downstairs_formula_entry_m) ↔
          ∀ i, Rd_entry_d s.val (v i).val (f i) :=
        (rb_conj_sat_l θ _).trans (forall_congr' entry)
      have truth : Formula.satisfies θ (φ.rename (Fin.castAdd (m + 1))) ↔
          Formula.satisfies (⟨v, ρ.free⟩ : Env N m) φ :=
        (Formula.satisfies_rename θ _ φ).trans (Formula.closed_env_l φ hφ (by
          funext i
          change Fin.addCases v (ρ.push s).bound (Fin.castAdd (m + 1) i) = v i
          exact Fin.addCases_left i))
      exact (Formula.satisfies_imp_iff θ _ _).trans (imp_congr matrix truth)
    refine (forall_congr' body).trans ⟨?_, ?_⟩
    · intro h η entries
      let ζ : Env N m := ⟨η.bound, η.free⟩
      have same : (⟨η.bound, ρ.free⟩ : Env N m).bound = ζ.bound := rfl
      exact (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) mx ne φ ζ).mp
        ((Formula.closed_env_l φ hφ same).mp (h η.bound entries))
    · intro h v entries
      exact (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) mx ne φ ⟨v, ρ.free⟩).mpr (h ⟨v, ρ.free⟩ entries)
  obtain_dep ⟨A, aX, sub, spec⟩ := sc_separate_relative_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive
    mx source.theory ne test ρ dX
  refine ⟨A, aX, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    let t : N.Domain := ⟨s, source.transitive A aX s hs⟩
    exact ⟨sub s hs, (read t).mp ((spec t).mp hs).2⟩
  · rintro ⟨hs, holds⟩
    let t : N.Domain := ⟨s, source.transitive D dX s hs⟩
    exact (spec t).mpr ⟨hs, (read t).mpr holds⟩

private theoremₛ js_downstairs_formula_measured_l {X D U A : M.Domain}
    (ultra : Sf_ultra_d X D U) (aX : M.mem A X) {point : M.Domain → Prop}
    (read : ∀ s, M.mem s A ↔ M.mem s D ∧ point s) :
    (∃ B, M.mem B X ∧ M.mem B U ∧ M.MemberSubset B D ∧ ∀ s, M.mem s B → point s) ↔
      M.mem A U := by
  refine ⟨?_, fun h => ⟨A, aX, h, fun s hs => ((read s).mp hs).1,
    fun s hs => ((read s).mp hs).2⟩⟩
  rintro ⟨B, _, hBU, sub, holds⟩
  exact ultra.upward B A hBU aX (fun s hs => ((read s).mp hs).1)
    (fun s hs => (read s).mpr ⟨sub s hs, holds s hs⟩)

/-- 由标签和原商投影读取任意有限元公式。 -/
private theoremₛ js_downstairs_formula_quotient_l
    {ω κ K L X R c F J O B A p H V q C W e n D a U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O B A p H V) (limit : Di_limit_d A p H V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W) (haJ : M.mem a J) (ha : Fn0_d n L a)
    (space : Ep_space_d κ n D) (row : Rd_entry_d a U F)
    {m : Nat} (φ : Formula 1 m) (hφ : φ.FreeClosed) (f : Fin m → M.Domain)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) model.2.1) m)
    (values : ∀ i, Ep_repr_d q a (f i) (ρ.bound i).val) :
    Formula.satisfies ρ φ ↔
      ∃ E, M.mem E X ∧ M.mem E U ∧ M.MemberSubset E D ∧
        ∀ s, M.mem s E → Js_downstairs_formula_point_d Z (R := R) mx.1.2.1 φ f s := by
  obtain_dep ⟨_, codes⟩ := system.codes
  have components := system.components
  obtain_dep ⟨o, _, ao⟩ := codes.2.1 a haJ
  obtain_dep ⟨n₀, D₀, U₀, G, r, H₀, V₀, hn, ha₀, space₀, row₀, hG, md⟩ := components a o ao
  have sameN := ha₀.domain_eq_l Z.1 ha
  subst n₀
  have sameD := Z.1.eq_of_same_members D₀ D (fun s => (space₀ s).trans (space s).symm)
  subst D₀
  have sameU := family.function a U₀ U row₀ row
  subst U₀
  have ultra := family.at_l Z.1 row ha space
  obtain_dep ⟨t, ht, stage⟩ := ep_stage_embedding_l Z source.omega system.toEg_graph_d
    system.diagram limit (system.toEp_graph_d.elementary_l Z source family coherent) model ao md.code
  have repr (i : Fin m) : ∃ E, Rd_entry_d (f i) E r ∧ Rd_entry_d E (ρ.bound i).val t := by
    obtain_dep ⟨u, E, hu, hfE, value⟩ := values i
    have eH := (ep_at_read_l codes ao md.code.1).mp
      (system.toEp_graph_d.at_l (limit.projection.bound_l value).1 hu)
    exact ⟨E, md.map.member_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ultra.base eH hfE,
      (stage E (ρ.bound i).val).mpr ⟨eH, u, hu, value⟩⟩
  exact rs_formula_image_l Z source.omega source.transitive mx source.theory
    (source.uniform_l Z hn space) (source.space_mem_l Z hn space) ultra hG md model ht φ hφ f
    (fun i => (repr i).elim fun _ h => md.map.projection.input_mem_of_pairMember h.1) ρ repr

private theoremₛ js_downstairs_formula_env_l {X R D s : M.Domain}
    (nonempty : ∃ x, M.mem x X) (hs : M.mem s D)
    {m : Nat} (f : Fin m → M.Domain) (fn : ∀ i, Fn0_d D X (f i)) :
    ∃ ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) nonempty) m, ∀ i, Rd_entry_d s (ρ.bound i).val (f i) := by
  have value (i : Fin m) : ∃ x, M.mem x X ∧ Rd_entry_d s x (f i) := (fn i).2.1 s hs
  exact ⟨⟨fun i => ⟨Classical.choose (value i), (Classical.choose_spec (value i)).1⟩,
    fun _ => ⟨Classical.choose nonempty, Classical.choose_spec nonempty⟩⟩,
    fun i => (Classical.choose_spec (value i)).2⟩

private theoremₛ js_downstairs_formula_point_copy_l
    {ω κ κ' K K' X R Y S c d π n D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ') (hn : M.mem n ω) (space : Ep_space_d κ n D)
    {m : Nat} (φ : Formula 1 m) (hφ : φ.FreeClosed) (f g : Fin m → M.Domain)
    (ff : ∀ i, Fn0_d D X (f i)) (cut : ∀ i, Js_early_root_rep_d π D Y (f i) (g i)) :
    ∀ s, M.mem s D →
      (Js_downstairs_formula_point_d Z (R := R) mx.1.2.1 φ f s ↔
        Js_downstairs_formula_point_d Z (R := S) my.1.2.1 φ g s) := by
  have gg (i : Fin m) := ((cut i).read_l Z target.transitive).2.1
  intro s hs
  have compare (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1) m)
      (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) my.1.2.1) m)
      (hr : ∀ i, Rd_entry_d s (ρ.bound i).val (f i))
      (he : ∀ i, Rd_entry_d s (η.bound i).val (g i)) :
      Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
    refine smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mx.1 my.1 root φ hφ ρ η ?_
    intro i
    obtain_dep ⟨y, _, xy⟩ := root.1.1.2.2 (ρ.bound i).val (ρ.bound i).property
    have sy := ((cut i).value_l Z source target mx my root critical hn space
      s (ρ.bound i).val y hs xy).mp (hr i)
    have eq := (fn0_function_l (ZF.modelsKP Z) (gg i)).1.2 s y (η.bound i).val sy (he i)
    exact eq ▸ xy
  constructor
  · intro holds η entries
    obtain_dep ⟨ρ, reads⟩ := js_downstairs_formula_env_l Z (R := R) mx.1.2.1 hs f ff
    exact (compare ρ η reads entries).mp (holds ρ reads)
  · intro holds ρ entries
    obtain_dep ⟨η, reads⟩ := js_downstairs_formula_env_l Z (R := S) my.1.2.1 hs g gg
    exact (compare ρ η entries reads).mpr (holds η reads)

private theoremₛ js_downstairs_formula_directed_l {J O : M.Domain}
    (order : Di_order_d J O) (nonempty : ∃ a, M.mem a J)
    {m : Nat} (a : Fin m → M.Domain) (ha : ∀ i, M.mem (a i) J) :
    ∃ t, M.mem t J ∧ ∀ i, Rd_entry_d (a i) t O := by
  induction m with
  | zero =>
    obtain_dep ⟨t, ht⟩ := nonempty
    exact ⟨t, ht, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain_dep ⟨t, ht, tail⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
    obtain_dep ⟨s, hs, head, step⟩ := order.directed (a 0) t (ha 0) ht
    exact ⟨s, hs, Fin.cases head (fun i => order.trans (a i.succ) t s (tail i) step)⟩

/-- 同一实际活动后继图保持并反映有限参数公式。对于上方真的有界存在式，
    得到一个下方见证以及复制图送出的上方见证，并保留正文真值。 -/
theoremₛ js_cover_downstairs_shifted_active_formula_l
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
    ∃ C W C' W' k, ∃ model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W, ∃ model' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' C' W',
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X C j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e' Y C' j' ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C C' ∧
      (∀ E P E' P', Rd_entry_d E E' k → Rd_entry_d P P' k →
        (Rd_entry_d E P W ↔ Rd_entry_d E' P' W')) ∧
      (∀ x x' E E', Rd_entry_d x x' π → Rd_entry_d x E j → Rd_entry_d x' E' j' →
        Rd_entry_d E E' k) ∧
      (∀ {m : Nat} (φ : Formula 1 m), φ.FreeClosed →
        ∀ (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) model.2.1) m)
          (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W') model'.2.1) m),
          (∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val k) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)) ∧
      (∀ {m : Nat} (ψ : Formula 1 (m + 1)), ψ.FreeClosed → ∀ (h : Fin m)
        (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) model.2.1) m)
        (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W') model'.2.1) m),
        (∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val k) →
        Formula.satisfies η (Formula.existsMem (.bound h) ψ) →
        ∃ (z : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) model.2.1).Domain)
          (z' : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W') model'.2.1).Domain),
          Rd_entry_d z.val (ρ.bound h).val W ∧ Formula.satisfies (ρ.push z) ψ ∧
          Rd_entry_d z.val z'.val k ∧
          Rd_entry_d z'.val (η.bound h).val W' ∧ Formula.satisfies (η.push z') ψ) ∧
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
  have nonempty : ∃ a, M.mem a J := by
    obtain_dep ⟨E, hE⟩ := model.2.1
    obtain_dep ⟨_, a, _, _, _, ha, _⟩ := ep_repr_surjective_l Z family system limit hE
    exact ⟨a, ha⟩
  have transport {m : Nat} (φ : Formula 1 m) (hφ : φ.FreeClosed)
      (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W) model.2.1) m)
      (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W') model'.2.1) m)
      (edge : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val k) :
      Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
    have lower (i : Fin m) : ∃ a, M.mem a J ∧ ∃ n D f, M.mem n ω ∧
        Fn0_d n L a ∧ Ep_space_d κ n D ∧ M.mem f X ∧ Fn0_d D X f ∧
        Ep_repr_d q a f (ρ.bound i).val := by
      obtain_dep ⟨n, a, D, f, hn, haJ, ha, space, hf, ff, value⟩ :=
        ep_repr_surjective_l Z family system limit (ρ.bound i).property
      exact ⟨a, haJ, n, D, f, hn, ha, space, hf, ff, value⟩
    let support (i : Fin m) := Classical.choose (lower i)
    have lowerSpec (i : Fin m) := Classical.choose_spec (lower i)
    obtain_dep ⟨s, hsJ, order⟩ := js_downstairs_formula_directed_l system.order nonempty support
      (fun i => (lowerSpec i).1)
    obtain_dep ⟨n, hn, hs, _⟩ := (system.indices s).mp hsJ
    obtain_dep ⟨D, dX, space⟩ := source.space_l Z hn
    obtain_dep ⟨U, row⟩ := family.total n s hn hs
    have sU := rd_entry_transitive_l owner.transitive (map.1.1.input_mem_of_pairMember extender) row
    obtain_dep ⟨s', _, ss'⟩ := map.1.1.2.2 s sU.1
    obtain_dep ⟨U', _, uImage⟩ := map.1.1.2.2 U sU.2
    have row' := (map.entry_l Z owner.omega owner.transitive owner'.transitive mn mn' ss' uImage extender).mp row
    have nat := map.natural_l Z owner.omega owner.transitive owner'.transitive mn mn' owner.omega_mem n hn
    have hs' := (map.function_l Z owner.omega owner.transitive owner'.transitive mn mn' nat length ss').mp hs
    have hs'J := (system'.indices s').mpr (ec_support_image_l Z owner.omega owner.transitive
      owner'.transitive mn mn' map owner.omega_mem length ss' ((system.indices s).mp hsJ))
    have paired (i : Fin m) : ∃ fg : M.Domain × M.Domain,
        M.mem fg.1 X ∧ Fn0_d D X fg.1 ∧ Js_early_root_rep_d π D Y fg.1 fg.2 ∧
        Ep_repr_d q s fg.1 (ρ.bound i).val ∧ Ep_repr_d q' s' fg.2 (η.bound i).val := by
      obtain_dep ⟨l, D₀, f₀, hl, ha, space₀, hf, ff, repr⟩ := (lowerSpec i).2
      obtain_dep ⟨_, _, r, l₀, n₀, _, _, hr, hs₀, comp⟩ := (system.order_spec (support i) s).mp (order i)
      have el := comp.1.domain_eq_l Z.1 ha
      have en := hs₀.domain_eq_l Z.1 hs
      subst l₀ n₀
      obtain_dep ⟨f, hfX, fn, _, value⟩ := ep_repr_reindex_l Z source family system limit
        hl hn hr hsJ hs comp space₀ space hf ff repr
      obtain_dep ⟨t, g, E, st, cut, value', edge'⟩ := lifted n D s f (ρ.bound i).val hn hs space fn value
      have sameSupport := map.1.1.1.2 s t s' st ss'
      have sameValue := injection.1.1.2 (ρ.bound i).val E (η.bound i).val edge' (edge i)
      subst t E
      exact ⟨(f, g), hfX, fn, cut, value, value'⟩
    let f (i : Fin m) := (Classical.choose (paired i)).1
    let g (i : Fin m) := (Classical.choose (paired i)).2
    have specs (i : Fin m) := Classical.choose_spec (paired i)
    obtain_dep ⟨E, eX, read⟩ :=
      js_downstairs_formula_set_l Z source mx dX φ hφ f (fun i => (specs i).1)
    have sub : M.MemberSubset E D := fun s₀ hs₀ => ((read s₀).mp hs₀).1
    have eN := (agree n D E hn space sub).mpr eX
    obtain_dep ⟨fixed, measure⟩ := js_cover_early_root_measure_l Z sourceOwner targetOwner
      mn mn' map κfixed low hn space extender ss' native' row row' eN sub
    have eY := (agree' n D E hn space sub).mp (map.1.1.output_mem_of_pairMember fixed)
    have point := js_downstairs_formula_point_copy_l Z source target mx my root critical hn space
      φ hφ f g (fun i => (specs i).2.1) (fun i => (specs i).2.2.1)
    have read' s₀ := (read s₀).trans (and_congr_right fun hs₀ => point s₀ hs₀)
    have left := js_downstairs_formula_quotient_l Z source mx family coherent system limit model hsJ hs space row
      φ hφ f ρ (fun i => (specs i).2.2.2.1)
    have right := js_downstairs_formula_quotient_l Z target my family' coherent' system' limit' model'
      hs'J hs' space row' φ hφ g η (fun i => (specs i).2.2.2.2)
    have old := js_downstairs_formula_measured_l (family.at_l Z.1 row hs space) eX read
    have new := js_downstairs_formula_measured_l (family'.at_l Z.1 row' hs' space) eY read'
    exact left.trans (old.trans (measure.trans (new.symm.trans right.symm)))
  refine ⟨C, W, C', W', k, model, model', arrow, arrow', injection, relation, square, @transport, ?_, wf⟩
  intro m ψ hψ h ρ η edge upper
  let φ : Formula 1 m := Formula.existsMem (.bound h) ψ
  have closed : φ.FreeClosed := (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, hψ⟩
  have lower := (transport φ closed ρ η edge).mpr upper
  obtain_dep ⟨z, hz, body⟩ := (Formula.satisfies_existsMem_iff ρ (.bound h) ψ).mp lower
  obtain_dep ⟨y, hy, zy⟩ := injection.1.2.2 z.val z.property
  let z' : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := W') model'.2.1).Domain := ⟨y, hy⟩
  have edges : ∀ i, Rd_entry_d ((ρ.push z).bound i).val ((η.push z').bound i).val k :=
    Fin.cases zy edge
  exact ⟨z, z', hz, body, zy, (relation z.val (ρ.bound h).val y (η.bound h).val zy (edge h)).mp hz,
    (transport ψ hψ (ρ.push z) (η.push z') edges).mp body⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

