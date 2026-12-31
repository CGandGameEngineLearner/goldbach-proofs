import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBadTreeCountableParameterHull


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private set_predicate Js_bad_attempt_read_d / js_bad_attempt_read_m (ω T Q G E Y W z π A R) in M using (ZFC.models_zf_l ZC), ((ZFC.models_zf_l ZC)).1 :=
  ⟪(∀ s, s ∈ A ↔ Ja_cell_native_d(ω, T, Q, G, E, Y, W, z, π, s)) ∧
    (∀ s t, rd_entry0_sat_l(t, s, R) ↔ s ∈ A ∧ t ∈ A ∧ Ja_extend_d(T, s, t))⟫

private set_predicate Js_bad_attempt_pair_d / js_bad_attempt_pair_m (A R) in M :=
  ⟪∀ p ∈ R, ∃ s ∈ A, ∃ t ∈ A, kpair0_sat_l(p, t, s)⟫

private theoremₛ js_bad_attempt_read_preimage_l
    {ω κ K X R μ K' Y S c d j : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ K' Y S)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (hn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S) (hj : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d X Y j)
    (ρ η : Env M 11) (hw : ρ.bound 0 = ω)
    (images : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4)
      (η.bound 5) (η.bound 6) (η.bound 7) (η.bound 8) (η.bound 9) (η.bound 10))
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω (ρ.bound 1) (ρ.bound 2) (ρ.bound 3))
    (en : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω (ρ.bound 2) (ρ.bound 4)) :
    Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4)
      (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) := by
  let x : Nonempty {a // M.mem a X} := ⟨⟨ω, source.omega_mem⟩⟩
  let y : Nonempty {a // M.mem a Y} := ⟨⟨ω, target.omega_mem⟩⟩
  let ρ' : Env (rt_model_l X x) 11 :=
    ⟨fun i => ⟨ρ.bound i, hj.1.1.input_mem_of_pairMember (images i)⟩, fun _ => ⟨ω, source.omega_mem⟩⟩
  let η' : Env (rt_model_l Y y) 11 :=
    ⟨fun i => ⟨η.bound i, hj.1.1.output_mem_of_pairMember (images i)⟩, fun _ => ⟨ω, target.omega_mem⟩⟩
  have fixed := hj.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega source.transitive target.transitive hm hn source.omega_mem
  have hw' := hj.1.1.1.2 ω (η.bound 0) ω (hw ▸ images 0) fixed
  let φ := js_bad_attempt_read_m (d := 11) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
  have read {κ K H R} (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K H R) (nz : Nonempty {s // M.mem s H})
      (θ : Env (rt_model_l H nz) 11) (hw : (θ.bound 0).val = ω) : Formula.satisfies θ φ ↔
      (∀ s : (rt_model_l H nz).Domain, M.mem s.val (θ.bound 9).val ↔ Ja_cell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        (θ.bound 1).val (θ.bound 2).val (θ.bound 3).val (θ.bound 4).val (θ.bound 5).val
        (θ.bound 6).val (θ.bound 7).val (θ.bound 8).val s.val) ∧
      (∀ s t : (rt_model_l H nz).Domain, Rd_entry_d t.val s.val (θ.bound 10).val ↔
        M.mem s.val (θ.bound 9).val ∧ M.mem t.val (θ.bound 9).val ∧ Ja_extend_d (θ.bound 1).val s.val t.val) := by
    have entry {n} (env : Env (rt_model_l H nz) n) (a b g : Term n) :
        Formula.satisfies env (rd_entry0_m a b g) ↔
          Rd_entry_d (a.eval env).val (b.eval env).val (g.eval env).val := by
      simpa only [eval_image_env_l (M := rt_model_l H nz) (N := M) Subtype.val] using
        (rt_model_delta_l src.transitive nz (rd_entry0_delta_l a b g) env).trans
          (rd_entry0_sat_l (ZFC.models_zf_l ZC).1 ..)
    simp only [φ, js_bad_attempt_read_m, Formula.satisfies_conj_iff, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, src.ja_cell_l (ZFC.models_zf_l ZC) nz, ja_extend_relative_l (ZFC.models_zf_l ZC).1 src.transitive nz,
      entry, Definitional.Term.eval_weaken, Definitional.Term.eval_newest, Term.eval_bound, hw]
    rfl
  obtainₛ o, ho := ⟪∅[M]⟫
  have tr := spred_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega ⟨c, R, d, S, hm.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ho, hn.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ho, hj⟩
    x y φ (js_bad_attempt_read_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ρ' η' images
  obtain_dep ⟨nodeRead, edgeRead⟩ := (read source x ρ' hw).mp
    (tr.mpr ((read target y η' hw').mpr ⟨fun s => space.nodes s.val, fun s t => space.edges s.val t.val⟩))
  have owned i := hj.1.1.input_mem_of_pairMember (images i)
  have nodes s : M.mem s (ρ.bound 9) ↔ Ja_cell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)
      (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) s :=
    ⟨fun hs => (nodeRead ⟨s, source.transitive _ (owned 9) s hs⟩).mp hs,
      fun hs => (nodeRead ⟨s, hs.member_l (ZFC.models_zf_l ZC) source (owned 1)
        (source.transitive _ (owned 5)) diagram en⟩).mpr hs⟩
  let env (θ : Env M 11) : Env M 2 := ⟨Fin.cases (θ.bound 9) (fun _ => θ.bound 10), fun _ => ω⟩
  have rel := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega source.transitive target.transitive hm hn hj
    (js_bad_attempt_pair_m (.bound 0) (.bound 1)) (js_bad_attempt_pair_m_freeClosed _ _ rfl rfl)
    (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) (env ρ) (env η)
    (Fin.cases (images 9) (fun _ => images 10))
  have pairs := (js_bad_attempt_pair_sat_l (ZFC.models_zf_l ZC).1 (env ρ) _ _).mp
    (rel.mpr ((js_bad_attempt_pair_sat_l (ZFC.models_zf_l ZC).1 (env η) _ _).mpr (fun p hp => by
      obtain_dep ⟨t, s, pair⟩ := space.relation p hp
      have edge := (space.edges s t).mp ⟨p, pair, hp⟩
      exact ⟨s, edge.1, t, edge.2.1, pair⟩)))
  refine ⟨nodes, fun p hp => ?_, fun s t => ⟨?_, ?_⟩⟩
  · obtain_dep ⟨s, _, t, _, pair⟩ := pairs p hp
    exact ⟨t, s, pair⟩
  · intro h
    have ts := rd_entry_transitive_l source.transitive (owned 10) h
    exact (edgeRead ⟨s, ts.2⟩ ⟨t, ts.1⟩).mp h
  · intro h
    exact (edgeRead ⟨s, source.transitive _ (owned 9) s h.1⟩
      ⟨t, source.transitive _ (owned 9) t h.2.1⟩).mpr h

/-- Put the actual attempt set and edge relation in the same countable seed
as the original tree tables. Their inverse images under that hull's collapse
supply the two carriers for attempt-branch reflection. -/
theoremₛ js_bad_tree_attempt_carrier_production_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (hparamsU : M.MemberSubset params U)
    (htablesU : M.MemberSubset tables U)
    (hparamsCount : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) params ω)
    (htablesCount : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) tables ω)
    (hT : M.mem T tables) (hQ : M.mem Q tables) (hG : M.mem G tables)
    (hE : M.mem E tables) (hY : M.mem Y tables) (hW : M.mem W tables)
    (hz : M.mem z tables) (hπ : M.mem π tables)
    (htests : M.mem tests tables) (hα : M.mem α tables)
    (hO : M.mem O tables) (hV : M.mem V tables)
    (henumeration : M.mem enumeration tables)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (carrierClosure : ∀ A edges, Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A edges →
      M.mem A U ∧ M.mem edges U)
    (copiedProtocol : ∀ {tables'}
      (hull : Js_bad_tree_parameter_hull_d
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration),
      It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.T' hull.Q' hull.G' ∧
      Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.Q' hull.E') :
    ∃ (tables' A₁ R₁ : M.Domain)
      (hull : Js_bad_tree_parameter_hull_d
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration)
      (A₀ R₀ : M.Domain),
      M.MemberSubset tables tables' ∧ M.mem A₁ tables' ∧ M.mem R₁ tables' ∧
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁ ∧
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
        T Q G E Y W z π A₁ R₁ hull.j ∧
      ((¬ ∃ rows, Ja_attempt_branch_d ω A₁ R₁ rows) →
        ¬ ∃ rows, Ja_attempt_branch_d ω A₀ R₀ rows) := by
  obtain_dep ⟨A₁, R₁, originalSpace⟩ :=
    ja_space_l (ZFC.models_zf_l ZC) source.omega sourceDiagram sourceEnum (Y := Y) (W := W) (z := z) (π := π)
  have members := carrierClosure A₁ R₁ originalSpace
  obtain_dep ⟨pair, pairFinite, pairRead⟩ :=
    ZF.finite_params_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega (Fin.cases A₁ (fun _ : Fin 1 => R₁))
  obtainₛ tables', tablesRead := ⟪tables ∪ pair⟫
  have tableIn : M.MemberSubset tables tables' :=
    fun x hx => (tablesRead x).mpr (Or.inl hx)
  have hAt : M.mem A₁ tables' :=
    (tablesRead A₁).mpr (Or.inr ((pairRead A₁).mpr ⟨0, rfl⟩))
  have hRt : M.mem R₁ tables' :=
    (tablesRead R₁).mpr (Or.inr ((pairRead R₁).mpr ⟨1, rfl⟩))
  have tables'U : M.MemberSubset tables' U := by
    intro x hx
    rcases (tablesRead x).mp hx with original | added
    · exact htablesU x original
    · obtain_dep ⟨i, hi⟩ := (pairRead x).mp added
      have row (i : Fin 2) : M.mem (Fin.cases A₁ (fun _ : Fin 1 => R₁) i) U :=
        Fin.cases members.1 (fun _ => members.2) i
      exact hi ▸ row i
  have count' := ZF.countable_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega
    htablesCount (ZF.finite_countable_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega pairFinite) tablesRead
  obtain_dep ⟨hull⟩ := js_bad_tree_countable_parameter_hull_l ZC source mh
    hparamsU tables'U hparamsCount count'
    (tableIn T hT) (tableIn Q hQ) (tableIn G hG) (tableIn E hE)
    (tableIn Y hY) (tableIn W hW) (tableIn z hz) (tableIn π hπ)
    (tableIn tests htests) (tableIn α hα) (tableIn O hO) (tableIn V hV)
    (tableIn enumeration henumeration)
  obtain_dep ⟨A₀, _, hA⟩ := hull.iso.function.2.1 A₁ (hull.tables_mem A₁ hAt)
  obtain_dep ⟨R₀, _, hR⟩ := hull.iso.function.2.1 R₁ (hull.tables_mem R₁ hRt)
  have cardRead := copiedProtocol hull
  let ρ : Env M 11 := ⟨fun i => match i with
    | 0 => ω | 1 => hull.T' | 2 => hull.Q' | 3 => hull.G'
    | 4 => hull.E' | 5 => hull.Y' | 6 => hull.W' | 7 => hull.z'
    | 8 => hull.π' | 9 => A₀ | 10 => R₀, fun _ => ω⟩
  let η : Env M 11 := ⟨fun i => match i with
    | 0 => ω | 1 => T | 2 => Q | 3 => G
    | 4 => E | 5 => Y | 6 => W | 7 => z
    | 8 => π | 9 => A₁ | 10 => R₁, fun _ => ω⟩
  have iA : Rd_entry_d A₀ A₁ hull.j := (hull.collapse_read A₁ A₀).mpr hA
  have iR : Rd_entry_d R₀ R₁ hull.j := (hull.collapse_read R₁ R₀).mpr hR
  have images : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) hull.j :=
    Fin.cases hull.omega_image
      (Fin.cases hull.T_image
        (Fin.cases hull.Q_image
          (Fin.cases hull.G_image
            (Fin.cases hull.E_image
              (Fin.cases hull.Y_image
                (Fin.cases hull.W_image
                  (Fin.cases hull.z_image
                    (Fin.cases hull.π_image
                      (Fin.cases iA
                        (Fin.cases iR (fun i => Fin.elim0 i)))))))))))
  have shellSpace : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' hull.Q' hull.G' hull.E'
      hull.Y' hull.W' hull.z' hull.π' A₀ R₀ :=
    js_bad_attempt_read_preimage_l ZC hull.target source hull.model mh hull.map ρ η rfl images
      originalSpace cardRead.1 cardRead.2
  have rel := ja_collapsed_attempt_relation_l (ZFC.models_zf_l ZC) hull.target source hull.model mh hull.map
    shellSpace sourceDiagram sourceEnum hull.T_image hull.Q_image hull.G_image
    hull.E_image hull.Y_image hull.W_image hull.z_image hull.π_image iA iR
  exact ⟨tables', A₁, R₁, hull, A₀, R₀, tableIn, hAt, hRt, originalSpace, rel,
    ja_collapsed_attempt_no_branch_reflection_l (ZFC.models_zf_l ZC) hull.target source hull.model mh hull.map rel⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
