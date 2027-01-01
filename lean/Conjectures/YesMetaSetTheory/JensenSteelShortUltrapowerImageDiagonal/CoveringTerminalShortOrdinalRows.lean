import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortQueryClose

/-! # 由原短扩张子码在拥有者中构造序数行

有界代表间的隶属关系由原码判定。拥有者的小关系坍塌闭包恢复同一个短超幂的
有界求值图，再逆向统一化得到覆盖段到原代表池的函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (AM : M.Models ZFC)

private theoremₛ js_cover_short_bounded_nodes_l
    {ω ν K X R κO KO O RO B J A G T powerν : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (productA : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) A J G) (tests : Source_d X K T)
    (hνO : M.mem ν O) (hKO : M.mem K O) (hBO : M.mem B O)
    (hJO : M.mem J O) (hAO : M.mem A O) (hGO : M.mem G O) (hTO : M.mem T O)
    (hpowerO : M.mem powerν O) :
    ∃ A₁, M.mem A₁ O ∧ M.MemberSubset A₁ A ∧
      ∀ u, M.mem u A₁ ↔ ∃ a f n E, M.mem a J ∧ M.mem f G ∧ KPair_d M u a f ∧
        M.mem n ω ∧ Fn0_d n B a ∧ Ep_space_d ν n E ∧ Fn0_d E powerν f := by
  obtain_dep ⟨_, ownerModel⟩ := owner.code
  let ρ : Env M 8 := ⟨Fin.cases T (Fin.cases G (Fin.cases J (Fin.cases powerν
    (Fin.cases K (Fin.cases B (Fin.cases ν (fun _ => ω))))))), fun _ => ω⟩
  let φ : UnarySchema 8 := {
    code := closedₛ eb_node_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨A₁, hA₁O, separated⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) (ZFC.models_zf_l AM) owner.omega owner.transitive
    ownerModel owner.theory φ (by
      simp only [schema_read, φ]
      exact eb_node_delta_l ..)
    ρ (Fin.cases hTO (Fin.cases hGO (Fin.cases hJO (Fin.cases hpowerO
      (Fin.cases hKO (Fin.cases hBO (Fin.cases hνO (fun _ => owner.omega_mem)))))))) hAO
  refine ⟨A₁, hA₁O, fun u hu => ((separated u).mp hu).1, fun u => ?_⟩
  have sat : φ.denote ρ u ↔ Eb_node_d ω ν B K powerν J G T u := readₛ eb_node_sat_l (ZFC.models_zf_l AM).1 ..
  rw [separated u, sat]
  constructor
  · rintro ⟨_, a, haJ, f, hfG, pair, n, hn, E, _, ha, space, fn⟩
    exact ⟨a, f, n, E, haJ, hfG, pair, hn, ha,
      (eb_space_iff_l (ZF.modelsKP (ZFC.models_zf_l AM)) (root.finite_l (ZF.modelsKP (ZFC.models_zf_l AM))) hn).mp space, fn⟩
  · rintro ⟨a, f, n, E, haJ, hfG, pair, hn, ha, space, fn⟩
    have bounded := (eb_space_iff_l (ZF.modelsKP (ZFC.models_zf_l AM)) (root.finite_l (ZF.modelsKP (ZFC.models_zf_l AM))) hn).mpr space
    exact ⟨(productA u).mpr ⟨a, haJ, f, hfG, pair⟩, a, haJ, f, hfG, pair, n, hn, E,
      (tests E).mpr ⟨root.space_mem_l (ZFC.models_zf_l AM) hn space, bounded.1⟩, ha, bounded, fn⟩

private theoremₛ js_cover_short_value_subset_l
    {ω ν K X R B F₀ J O₀ U₀ A₀ p t V q P₀ Q₀ c d N S e i₀ j₀ ν' powerν n E a f y : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R)
    (family : Em_source_d ω ν B X F₀) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p t V) (limit : Di_limit_d A₀ p t V q P₀ Q₀)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c P₀ Q₀) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω c d P₀ N e) (trans : M.TransitiveSet N)
    (constants : Ep_constants_d X q i₀) (comp : It_comp_d i₀ e j₀)
    (image : Rd_entry_d ν ν' j₀) (power : Source_d X ν powerν)
    (haJ : M.mem a J) (hn : M.mem n ω) (ha : Fn0_d n B a) (space : Ep_space_d ν n E)
    (fn : Fn0_d E powerν f) (value : Ep_value_d q e a f y) : M.MemberSubset y ν' := by
  obtain_dep ⟨k, _, kFn, constant, kValue⟩ :=
    ep_value_constant_l (ZFC.models_zf_l AM) root family system limit constants comp hn haJ ha space root.cardinal_mem image
  obtain_dep ⟨U, haU⟩ := family.total n a hn ha
  let φ : Formula 1 2 := Formula.subset .newest (.bound 1)
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]
  let functions : Fin 2 → M.Domain := Fin.cases f (fun _ => k)
  let ρ : Env M 2 := ⟨Fin.cases y (fun _ => ν'), fun _ => ν'⟩
  have values i : Ep_value_d q e a (functions i) (ρ.bound i) := Fin.cases value (fun _ => kValue) i
  have los := ep_delta_value_l AM root family coherent system limit model trans target collapse
    haJ ha space haU φ closed (show φ.IsDelta0 from .atom ..) functions ρ values
  have sat (η : Env M 2) : Formula.satisfies η φ ↔ M.MemberSubset (η.bound 0) (η.bound 1) :=
    Formula.satisfies_subset_iff η .newest (.bound 1)
  apply (sat ρ).mp
  apply los.mpr
  refine ⟨E, root.space_mem_l (ZFC.models_zf_l AM) hn space, (family.at_l (ZFC.models_zf_l AM).1 haU ha space).base.top, fun _ h => h, ?_⟩
  intro s hs η entries
  have eq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) kFn).1.2 s ν (η.bound 1) (constant s hs) (entries 1)
  have sub := ((power (η.bound 0)).mp (fn.bound_l (entries 0)).2).2
  exact (sat η).mpr (eq ▸ sub)

private set_predicate Js_short_bounded_value_d / js_short_bounded_value_m (q e N u y) in M :=
  ⟪y ∈ N ∧ ∃ a f, kpair0_sat_l(u, a, f) ∧ Ep_value_d(q, e, a, f, y)⟫

private theoremₛ js_cover_short_bounded_evaluation_l
    {ω ν K X R B F₀ J O₀ U₀ A₀ p t V q P₀ Q₀ c d N S e i₀ j₀ ν' powerν G A₁ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R)
    (family : Em_source_d ω ν B X F₀) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p t V) (limit : Di_limit_d A₀ p t V q P₀ Q₀)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c P₀ Q₀) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω c d P₀ N e) (trans : M.TransitiveSet N) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) e P₀ N)
    (constants : Ep_constants_d X q i₀) (comp : It_comp_d i₀ e j₀)
    (image : Rd_entry_d ν ν' j₀) (oν' : M.IsOrdinal ν') (hν'N : M.mem ν' N)
    (hpower : M.mem powerν X) (power : Source_d X ν powerν) (hGX : M.mem G X)
    (boundedPool : ∀ n E f, M.mem n ω → Ep_space_d ν n E → M.mem f X → Fn0_d E powerν f → M.mem f G)
    (nodes : ∀ u, M.mem u A₁ ↔ ∃ a f n E, M.mem a J ∧ M.mem f G ∧ KPair_d M u a f ∧
      M.mem n ω ∧ Fn0_d n B a ∧ Ep_space_d ν n E ∧ Fn0_d E powerν f) :
    ∃ V₁ eval, M.TransitiveSet V₁ ∧ M.MemberSubset ν' V₁ ∧ Fn0_d A₁ V₁ eval ∧
      (∀ y, M.mem y V₁ → ∃ u, M.mem u A₁ ∧ Rd_entry_d u y eval) ∧
      ∀ u y, Rd_entry_d u y eval ↔ M.mem u A₁ ∧ ∃ a f, KPair_d M u a f ∧ Ep_value_d q e a f y := by
  obtainₛ eval, evalFn, entries := ⟪u ∈ A₁ ↦ y ∈ N | Js_short_bounded_value_d(q, e, N, u, y)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM)))
  case total =>
    intro u hu
    obtain_dep ⟨a, f, n, E, haJ, hfG, pair, _, ha, space, fn⟩ := (nodes u).mp hu
    obtain_dep ⟨v, hv, repr⟩ := ep_repr_exists_l (ZFC.models_zf_l AM) family system limit haJ ha space
      (root.transitive G hGX f hfG) (fn.mono_target_l (root.transitive powerν hpower))
    obtain_dep ⟨y, hy, hvy⟩ := collapse.1.1.2.2 v hv
    exact ⟨y, hy, a, f, pair, v, repr, hvy⟩
  case unique =>
    rintro u _ y z ⟨_, a, f, pair, hy⟩ ⟨_, b, g, pair', hz⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
    exact Ep_value_d.unique_l (ZFC.models_zf_l AM) family system limit (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) bij.1.1) hy hz
  case bound => exact fun _ _ _ h => h.1
  have evaluated u y : Rd_entry_d u y eval ↔ M.mem u A₁ ∧ ∃ a f, KPair_d M u a f ∧ Ep_value_d q e a f y :=
    (entries u y).trans ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hu, a, f, pair, v, repr, hvy⟩ =>
      ⟨hu, collapse.1.1.output_mem_of_pairMember hvy, a, f, pair, v, repr, hvy⟩⟩
  obtainₛ V₁, range := ⟪ranₛ(eval)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) via evalFn
  have fn : Fn0_d A₁ V₁ eval := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l AM)) evalFn).retarget_l
    (fun u y huy => (range y).mpr ⟨u, huy⟩)
  have onto y (hy : M.mem y V₁) : ∃ u, M.mem u A₁ ∧ Rd_entry_d u y eval :=
    ((range y).mp hy).imp fun u h => ⟨(fn.bound_l h).1, h⟩
  have ordinalRange x (hx : M.mem x ν') : M.mem x V₁ := by
    obtain_dep ⟨n, a, E, f, hn, haJ, ha, space, hfX, ff, value⟩ :=
      js_cover_short_actual_bounded_repr_l AM root family coherent system limit model target collapse
        trans bij constants comp image (show M.MemberSubset ν' ν' from fun _ h => h)
        hpower power (trans ν' hν'N x hx) (oν'.transitive x hx)
    obtain_dep ⟨u, pair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))).total a f
    have hu := (nodes u).mpr ⟨a, f, n, E, haJ, boundedPool n E f hn space hfX ff, pair, hn, ha, space, ff⟩
    exact (range x).mpr ⟨u, (evaluated u x).mpr ⟨hu, a, f, pair, value⟩⟩
  refine ⟨V₁, eval, ?_, ordinalRange, fn, onto, evaluated⟩
  intro y hy x hx
  obtain_dep ⟨u, hu, huy⟩ := onto y hy
  obtain_dep ⟨_, a, f, pair, value⟩ := (evaluated u y).mp huy
  obtain_dep ⟨b, g, n, E, hbJ, _, pair', hn, hb, space, ff⟩ := (nodes u).mp hu
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
  exact ordinalRange x (js_cover_short_value_subset_l AM root family coherent system limit model
    target collapse trans constants comp image power hbJ hn hb space ff value x hx)

private theoremₛ js_cover_short_bounded_edges_l
    {ω ν K X R κO KO O RO B F F₀ J O₀ U₀ A₀ p t V q P₀ Q₀ c d N S e
      μ H T D number C powerν G A₁ eval : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (family : Em_source_d ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p t V) (limit : Di_limit_d A₀ p t V q P₀ Q₀)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c P₀ Q₀) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S) (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω c d P₀ N e)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F₀ F H) (tests : Source_d X K T)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D H T) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) number D μ)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ z row s U, M.mem z D ∧ KPair_d M z row s ∧ M.mem row H ∧ M.mem s T ∧
        Rd_entry_d row U F ∧ M.mem s U ∧ Rd_entry_d z i number)
    (hνO : M.mem ν O) (hKO : M.mem K O) (hBO : M.mem B O) (hJO : M.mem J O) (hGO : M.mem G O)
    (hTO : M.mem T O) (hDO : M.mem D O) (hnumberO : M.mem number O) (hCO : M.mem C O)
    (hpowerO : M.mem powerν O) (hA₁O : M.mem A₁ O)
    (nodes : ∀ u, M.mem u A₁ ↔ ∃ a f n E, M.mem a J ∧ M.mem f G ∧ KPair_d M u a f ∧
      M.mem n ω ∧ Fn0_d n B a ∧ Ep_space_d ν n E ∧ Fn0_d E powerν f)
    (evaluated : ∀ u y, Rd_entry_d u y eval ↔ M.mem u A₁ ∧ ∃ a f, KPair_d M u a f ∧ Ep_value_d q e a f y) :
    ∃ R₁, M.mem R₁ O ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) R₁ A₁ ∧
      ∀ u v x y, Rd_entry_d u x eval → Rd_entry_d v y eval → (Rd_entry_d u v R₁ ↔ M.mem x y) := by
  obtain_dep ⟨_, ownerModel⟩ := owner.code
  let membership : BinarySchema 0 := { code := .mem 1 0 }
  obtain_dep ⟨R₀, hR₀O, _, reads⟩ := sc_relation_source_l (ZFC.models_zf_l AM) owner.omega owner.transitive ownerModel
    owner.theory membership (.mem ..) ⟨Fin.elim0, fun _ => powerν⟩ (fun i => Fin.elim0 i) hpowerO hpowerO
  have memberGraph x y : Rd_entry_d x y R₀ ↔ M.mem x powerν ∧ M.mem y powerν ∧ M.mem x y :=
    (reads x y).trans (and_congr_right fun _ => and_congr_right fun _ => Iff.rfl)
  let ρ : Env M 12 := ⟨Fin.cases J (Fin.cases G (Fin.cases C (Fin.cases ω (Fin.cases ν
    (Fin.cases B (Fin.cases K (Fin.cases powerν (Fin.cases R₀ (Fin.cases T
      (Fin.cases D (fun _ => number))))))))))), fun _ => ω⟩
  let φ : BinarySchema 12 := { code := closedₛ (Formula.existsMem (.bound 2)
    (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 6)
      (.conj (kpair0_m (.bound 5) (.bound 3) (.bound 2)) (.conj (kpair0_m (.bound 4) (.bound 1) .newest)
        (Formula.existsMem (.bound 8) (js_short_candidate_m (.bound 10) (.bound 11) (.bound 12)
          (.bound 13) (.bound 14) (.bound 15) (.bound 7) (.bound 16) (.bound 17) (.bound 18)
          (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)))))))) }
  have sat u v : φ.denote ρ u v ↔ ∃ a, M.mem a J ∧ ∃ f, M.mem f G ∧ ∃ b, M.mem b J ∧ ∃ g, M.mem g G ∧
      KPair_d M u a f ∧ KPair_d M v b g ∧
        ∃ i, M.mem i C ∧ Js_short_candidate_d ω ν B K powerν R₀ J T D number a f b g i := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l (ZFC.models_zf_l AM).1, js_short_candidate_sat_l (ZFC.models_zf_l AM).1]
    rfl
  obtain_dep ⟨R₁, hR₁O, shape, relation⟩ := sc_relation_source_l (ZFC.models_zf_l AM) owner.omega owner.transitive ownerModel
    owner.theory φ (by
      simp only [schema_read, φ]
      repeat apply Formula.IsDelta0.existsMem
      apply Formula.IsDelta0.conj (kpair0_delta_l ..)
      apply Formula.IsDelta0.conj (kpair0_delta_l ..)
      exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (eb_constraint_delta_l ..)))))))
    ρ (Fin.cases hJO (Fin.cases hGO (Fin.cases hCO (Fin.cases owner.omega_mem (Fin.cases hνO
      (Fin.cases hBO (Fin.cases hKO (Fin.cases hpowerO (Fin.cases hR₀O (Fin.cases hTO
        (Fin.cases hDO (fun _ => hnumberO)))))))))))) hA₁O hA₁O
  refine ⟨R₁, hR₁O, ⟨shape, fun u v h => ⟨((relation u v).mp h).1, ((relation u v).mp h).2.1⟩⟩, ?_⟩
  intro u v x y hux hvy
  obtain_dep ⟨hu, a, f, pairU, valueX⟩ := (evaluated u x).mp hux
  obtain_dep ⟨hv, b, g, pairV, valueY⟩ := (evaluated v y).mp hvy
  obtain_dep ⟨a', f', _, _, haJ, hfG, pairU', _, _, _, fnF⟩ := (nodes u).mp hu
  obtain_dep ⟨b', g', _, _, hbJ, hgG, pairV', _, _, _, fnG⟩ := (nodes v).mp hv
  obtain ⟨ha, hf⟩ := kpair_injective_l M pairU' pairU
  obtain ⟨hb, hg⟩ := kpair_injective_l M pairV' pairV
  subst a' f' b' g'
  have read := js_cover_short_candidate_read_l (ZFC.models_zf_l AM) root family system limit model target collapse
    supports restriction tests product index decode (fun _ _ h => (fnF.bound_l h).2)
    (fun _ _ h => (fnG.bound_l h).2) memberGraph valueX valueY
  constructor
  · intro huv
    obtain_dep ⟨a', _, f', _, b', _, g', _, pairU', pairV', hit⟩ := (sat u v).mp ((relation u v).mp huv).2.2
    obtain ⟨ha, hf⟩ := kpair_injective_l M pairU' pairU
    obtain ⟨hb, hg⟩ := kpair_injective_l M pairV' pairV
    subst a' f' b' g'
    exact read.mpr hit
  · intro hxy
    exact (relation u v).mpr ⟨hu, hv, (sat u v).mpr ⟨a, haJ, f, hfG, b, hbJ, g, hgG, pairU, pairV, read.mp hxy⟩⟩

/-- 用原关系的传递像及实际求值图在拥有者中选择覆盖段的序数行。 -/
theoremₛ js_cover_short_ordinal_rows_l
    {ω ν K X R μ κO KO O RO B F F₀ J O₀ U₀ A₀ p t V q P₀ Q₀ c d N S e
      i₀ j₀ ν' H A G T D number C repIndex powerν : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (family : Em_source_d ω ν B X F₀) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X F₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X R F₀ J O₀ U₀ A₀ p t V) (limit : Di_limit_d A₀ p t V q P₀ Q₀)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c P₀ Q₀) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω c d P₀ N e) (trans : M.TransitiveSet N) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) e P₀ N)
    (constants : Ep_constants_d X q i₀) (comp : It_comp_d i₀ e j₀)
    (image : Rd_entry_d ν ν' j₀) (bound : M.MemberSubset μ ν')
    (oμ : M.IsOrdinal μ) (oν' : M.IsOrdinal ν') (hν'N : M.mem ν' N)
    (hpower : M.mem powerν X) (power : Source_d X ν powerν) (hGX : M.mem G X)
    (boundedPool : ∀ n E f, M.mem n ω → Ep_space_d ν n E → M.mem f X → Fn0_d E powerν f → M.mem f G)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F₀ F H) (tests : Source_d X K T)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D H T) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) number D μ)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ z row s U, M.mem z D ∧ KPair_d M z row s ∧ M.mem row H ∧ M.mem s T ∧
        Rd_entry_d row U F ∧ M.mem s U ∧ Rd_entry_d z i number)
    (productA : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) A J G) (repNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) repIndex A μ)
    (hμO : M.mem μ O) (hνO : M.mem ν O) (hKO : M.mem K O)
    (hBO : M.mem B O) (hJO : M.mem J O) (hAO : M.mem A O) (hGO : M.mem G O) (hTO : M.mem T O)
    (hDO : M.mem D O) (hnumberO : M.mem number O) (hrepO : M.mem repIndex O)
    (hCO : M.mem C O) (hpowerO : M.mem powerν O) :
    ∃ ordinalRows, M.mem ordinalRows O ∧ Fn0_d μ A ordinalRows ∧
      ∀ x u, Rd_entry_d x u ordinalRows → ∃ a f, KPair_d M u a f ∧ Ep_value_d q e a f x := by
  obtain_dep ⟨A₁, hA₁O, sub, nodes⟩ := js_cover_short_bounded_nodes_l AM root owner productA tests
    hνO hKO hBO hJO hAO hGO hTO hpowerO
  have small : Sc_small_d O A := ⟨μ, repIndex, hμO, hrepO, Sc_index_d.of_injection_l (ZF.modelsKP (ZFC.models_zf_l AM)) oμ repNumber⟩
  obtain_dep ⟨V₁, eval, tV₁, ordinals, evalFn, onto, evaluated⟩ := js_cover_short_bounded_evaluation_l AM
    root family coherent system limit model target collapse trans bij constants comp image oν' hν'N
    hpower power hGX boundedPool nodes
  obtain_dep ⟨R₁, hR₁O, relation, member⟩ := js_cover_short_bounded_edges_l AM root owner family system
    limit model target collapse supports restriction tests product index decode hνO hKO hBO hJO hGO
    hTO hDO hnumberO hCO hpowerO hA₁O nodes evaluated
  obtain_dep ⟨_, ownerModel⟩ := owner.code
  obtain_dep ⟨_, hevalO⟩ := sc_presentation_l (ZFC.models_zf_l AM) owner.omega owner.transitive ownerModel owner.theory owner.collapse
    hA₁O hR₁O (small.mono_l sub) relation tV₁ evalFn onto member
  let ρ : Env M 1 := ⟨fun _ => eval, fun _ => eval⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  have sat x u : φ.denote ρ x u ↔ Rd_entry_d u x eval := readₛ rd_entry0_sat_l (ZFC.models_zf_l AM).1 ..
  obtain_dep ⟨rows, hrowsO, fn, selected⟩ := sc_uniform_source_l (ZFC.models_zf_l AM) owner.omega owner.transitive ownerModel
    owner.theory φ (by
      simp only [schema_read, φ]
      exact rd_entry0_delta_l ..) ρ (fun _ => hevalO) hμO hA₁O (fun x hx => by
        obtain_dep ⟨u, hu, hux⟩ := onto x (ordinals x (bound x hx))
        exact ⟨u, hu, (sat x u).mpr hux⟩)
  exact ⟨rows, hrowsO, fn.mono_target_l sub, fun x u h => ((evaluated u x).mp ((sat x u).mp (selected x u h))).2⟩

/-- 从实际短超幂读取原常值箭头，构造序数行后交给原码对角闭合。 -/
theoremₛ js_cover_short_query_close_of_ultra_l
    {ω ν K X R μ Kμ Rμ κO KO O RO B F F₀ c d N S j₀ ν' H J A G T D number C P qSquare repIndex powerν : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν K X R) (cover : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω μ Kμ X Rμ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω κO KO O RO)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) c X R) (shortModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) d N S)
    (short : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B F₀ c d j₀)
    (family : Em_source_d ω ν B X F₀) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω ν B X F₀)
    (image : Rd_entry_d ν ν' j₀) (bound : M.MemberSubset μ ν') (oμ : M.IsOrdinal μ) (oν : M.IsOrdinal ν)
    (hpower : M.mem powerν X) (power : Source_d X ν powerν) (hGX : M.mem G X)
    (boundedPool : ∀ n E f, M.mem n ω → Ep_space_d ν n E → M.mem f X → Fn0_d E powerν f → M.mem f G)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) F₀ F H) (tests : Source_d X K T)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) D H T) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) number D μ)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ z row s U, M.mem z D ∧ KPair_d M z row s ∧ M.mem row H ∧ M.mem s T ∧
        Rd_entry_d row U F ∧ M.mem s U ∧ Rd_entry_d z i number)
    (indices : ∀ a, M.mem a J ↔ Ei_d ω B a)
    (productA : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) A J G) (repNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) repIndex A μ)
    (hμO : M.mem μ O) (hνO : M.mem ν O) (hKO : M.mem K O)
    (hBO : M.mem B O) (hJO : M.mem J O) (hAO : M.mem A O) (hGO : M.mem G O) (hTO : M.mem T O)
    (hDO : M.mem D O) (hnumberO : M.mem number O) (hrepO : M.mem repIndex O)
    (hCO : M.mem C O) (hpowerO : M.mem powerν O)
    (hPO : M.mem P O) (hqO : M.mem qSquare O) (hPX : M.mem P X) (hqX : M.mem qSquare X) (hCX : M.mem C X)
    (productP : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) P μ μ) (squareNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) qSquare P μ)
    (returnPower : ∀ U, M.mem U O → M.MemberSubset U μ → M.mem U X)
    (capture : ∀ U, M.mem U X → M.MemberSubset U μ → M.mem U N) : False := by
  have trans := short.transitive_l (ZFC.models_zf_l AM) shortModel.1
  obtain_dep ⟨X', R', N', S', J', O₀, U₀, A₀, p, t, V, q, c₀, P₀, Q₀, i₀, e,
    mx, nx, system, limit, model, _, bij, collapse, _, constants, embed, comp⟩ := short
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) mx.1 rootModel.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AM))) nx.1 shortModel.1
  have sameJ := (ZFC.models_zf_l AM).1.eq_of_same_members J' J (fun a => (system.indices a).trans (indices a).symm)
  subst J'
  have oν' := Smap_d.ordinal_l (ZFC.models_zf_l AM) root.omega root.transitive trans rootModel shortModel embed image oν
  have hν'N := embed.1.1.output_mem_of_pairMember image
  obtain_dep ⟨rows, hrowsO, ordinalFunction, ordinalValue⟩ := js_cover_short_ordinal_rows_l AM root owner
    family coherent system limit model shortModel collapse trans bij constants comp image bound oμ oν' hν'N
    hpower power hGX boundedPool supports restriction tests product index decode productA repNumber
    hμO hνO hKO hBO hJO hAO hGO hTO hDO hnumberO hrepO hCO hpowerO
  exact js_cover_short_query_close_l AM root cover owner family coherent system limit model shortModel collapse
    trans bij constants comp image bound hpower power boundedPool supports restriction tests product index decode
    productA repNumber ordinalFunction ordinalValue hμO hνO hKO hBO hJO hAO hGO hTO hDO hnumberO hrepO hrowsO
    hPO hqO hPX hqX hCX productP squareNumber returnPower capture

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
