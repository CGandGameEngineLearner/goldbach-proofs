import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBadTreeAttemptNativeCode


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section CopiedShellAttemptSpace

variable (ZC : M.Models ZFC)

private set_predicate Js_copied_shell_read_d / js_copied_shell_read_m
    (ω T Q G E Y W z π A R) in M using (ZFC.models_zf_l ZC), ((ZFC.models_zf_l ZC)).1 :=
  ⟪(∀ s, s ∈ A ↔ Ja_cell_native_d(ω, T, Q, G, E, Y, W, z, π, s)) ∧
    (∀ s t, rd_entry0_sat_l(t, s, R) ↔ s ∈ A ∧ t ∈ A ∧ Ja_extend_d(T, s, t))⟫

private set_predicate Js_copied_shell_pair_d / js_copied_shell_pair_m (A R) in M :=
  ⟪∀ p ∈ R, ∃ s ∈ A, ∃ t ∈ A, kpair0_sat_l(p, t, s)⟫

private theoremₛ js_copied_shell_read_preimage_l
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
  let φ := js_copied_shell_read_m (d := 11) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
  have read {κ K H R} (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K H R)
      (nz : Nonempty {s // M.mem s H}) (θ : Env (rt_model_l H nz) 11)
      (hw : (θ.bound 0).val = ω) : Formula.satisfies θ φ ↔
      (∀ s : (rt_model_l H nz).Domain, M.mem s.val (θ.bound 9).val ↔ Ja_cell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        (θ.bound 1).val (θ.bound 2).val (θ.bound 3).val (θ.bound 4).val (θ.bound 5).val
        (θ.bound 6).val (θ.bound 7).val (θ.bound 8).val s.val) ∧
      (∀ s t : (rt_model_l H nz).Domain, Rd_entry_d t.val s.val (θ.bound 10).val ↔
        M.mem s.val (θ.bound 9).val ∧ M.mem t.val (θ.bound 9).val ∧
          Ja_extend_d (θ.bound 1).val s.val t.val) := by
    have entry {n} (env : Env (rt_model_l H nz) n) (a b g : Term n) :
        Formula.satisfies env (rd_entry0_m a b g) ↔
          Rd_entry_d (a.eval env).val (b.eval env).val (g.eval env).val := by
      simpa only [eval_image_env_l (M := rt_model_l H nz) (N := M) Subtype.val] using
        (rt_model_delta_l src.transitive nz (rd_entry0_delta_l a b g) env).trans
          (rd_entry0_sat_l (ZFC.models_zf_l ZC).1 ..)
    simp only [φ, js_copied_shell_read_m, Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      src.ja_cell_l (ZFC.models_zf_l ZC) nz, ja_extend_relative_l (ZFC.models_zf_l ZC).1 src.transitive nz, entry,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest, Term.eval_bound, hw]
    rfl
  obtainₛ o, ho := ⟪∅[M]⟫
  have tr := spred_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega
    ⟨c, R, d, S, hm.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ho, hn.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ho, hj⟩
    x y φ
    (js_copied_shell_read_m_freeClosed _ _ _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ρ' η' images
  obtain_dep ⟨nodeRead, edgeRead⟩ := (read source x ρ' hw).mp
    (tr.mpr ((read target y η' hw').mpr
      ⟨fun s => space.nodes s.val, fun s t => space.edges s.val t.val⟩))
  have owned i := hj.1.1.input_mem_of_pairMember (images i)
  have nodes s : M.mem s (ρ.bound 9) ↔ Ja_cell_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)
      (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) s :=
    ⟨fun hs => (nodeRead ⟨s, source.transitive _ (owned 9) s hs⟩).mp hs,
      fun hs => (nodeRead ⟨s, hs.member_l (ZFC.models_zf_l ZC) source (owned 1)
        (source.transitive _ (owned 5)) diagram en⟩).mpr hs⟩
  let env (θ : Env M 11) : Env M 2 :=
    ⟨Fin.cases (θ.bound 9) (fun _ => θ.bound 10), fun _ => ω⟩
  have rel := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega source.transitive target.transitive hm hn hj
    (js_copied_shell_pair_m (.bound 0) (.bound 1))
    (js_copied_shell_pair_m_freeClosed _ _ rfl rfl)
    (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (env ρ) (env η) (Fin.cases (images 9) (fun _ => images 10))
  have pairs := (js_copied_shell_pair_sat_l (ZFC.models_zf_l ZC).1 (env ρ) _ _).mp
    (rel.mpr ((js_copied_shell_pair_sat_l (ZFC.models_zf_l ZC).1 (env η) _ _).mpr (fun p hp => by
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

/-- The selected Round-108 hull already contains the original attempt carriers.
Their actual inverse-collapse images are the shell carriers, and the copied
diagram and enumeration from Round 109 read the original node and edge codes
back as a full `Ja_space_d` on those same images. -/
theoremₛ js_bad_tree_copied_shell_attempt_space_of_hull_l
    {ω κ K c U R params tables' T Q G E Y W z π tests α O V enumeration
     A₁ R₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (sourceSpace : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration)
    (hA₁ : M.mem A₁ tables') (hR₁ : M.mem R₁ tables') :
    ∃ A₀ R₀,
      M.mem A₀ hull.B ∧ M.mem R₀ hull.B ∧
      M.mem A₁ hull.X ∧ M.mem R₁ hull.X ∧
      M.mem A₁ U ∧ M.mem R₁ U ∧
      Rd_entry_d A₀ A₁ hull.j ∧ Rd_entry_d R₀ R₁ hull.j ∧
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀ ∧
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁ ∧
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
        T Q G E Y W z π A₁ R₁ hull.j := by
  have hA₁X : M.mem A₁ hull.X := hull.tables_mem A₁ hA₁
  have hR₁X : M.mem R₁ hull.X := hull.tables_mem R₁ hR₁
  obtain_dep ⟨A₀, hA₀B, hA₀F⟩ := hull.iso.function.2.1 A₁ hA₁X
  obtain_dep ⟨R₀, hR₀B, hR₀F⟩ := hull.iso.function.2.1 R₁ hR₁X
  have iA : Rd_entry_d A₀ A₁ hull.j := (hull.collapse_read A₁ A₀).mpr hA₀F
  have iR : Rd_entry_d R₀ R₁ hull.j := (hull.collapse_read R₁ R₀).mpr hR₀F
  have copied := js_bad_tree_attempt_copied_protocol_native_l ZC
    source mh sourceDiagram sourceEnum hull
  let ρ : Env M 11 := ⟨fun i => match i with
    | 0 => ω | 1 => hull.T' | 2 => hull.Q' | 3 => hull.G'
    | 4 => hull.E' | 5 => hull.Y' | 6 => hull.W' | 7 => hull.z'
    | 8 => hull.π' | 9 => A₀ | 10 => R₀, fun _ => ω⟩
  let η : Env M 11 := ⟨fun i => match i with
    | 0 => ω | 1 => T | 2 => Q | 3 => G
    | 4 => E | 5 => Y | 6 => W | 7 => z
    | 8 => π | 9 => A₁ | 10 => R₁, fun _ => ω⟩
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
    js_copied_shell_read_preimage_l ZC hull.target source hull.model mh hull.map
      ρ η rfl images sourceSpace copied.1 copied.2
  have relation := ja_collapsed_attempt_relation_l (ZFC.models_zf_l ZC) hull.target source hull.model mh hull.map
    shellSpace sourceDiagram sourceEnum hull.T_image hull.Q_image hull.G_image
    hull.E_image hull.Y_image hull.W_image hull.z_image hull.π_image iA iR
  exact ⟨A₀, R₀, hA₀B, hR₀B, hA₁X, hR₁X,
    hull.map.1.1.output_mem_of_pairMember iA,
    hull.map.1.1.output_mem_of_pairMember iR,
    iA, iR, shellSpace, sourceSpace, relation⟩

/-- The stronger Round-104 consumer uses the relation whose shell space was
produced above; no independent copy of the diagram or carrier closure is
passed to this reflection step. -/
theoremₛ js_bad_tree_copied_shell_attempt_no_branch_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration
     A₀ R₀ A₁ R₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables T Q G E Y W z π tests α O V enumeration)
    (relation : Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
      hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
      T Q G E Y W z π A₁ R₁ hull.j)
    (bad : ¬ ∃ rows, Ja_attempt_branch_d ω A₁ R₁ rows) :
    ¬ ∃ rows, Ja_attempt_branch_d ω A₀ R₀ rows := by
  exact ja_collapsed_attempt_no_branch_reflection_l (ZFC.models_zf_l ZC) hull.target source
    hull.model mh hull.map relation bad

/-- Direct producer-to-consumer packaging: the shell carriers are the ones
produced from the selected hull, and the no-branch conclusion is about those
same carriers. -/
theoremₛ js_bad_tree_copied_shell_attempt_no_branch_of_hull_l
    {ω κ K c U R params tables' T Q G E Y W z π tests α O V enumeration
     A₁ R₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (sourceSpace : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration)
    (hA₁ : M.mem A₁ tables') (hR₁ : M.mem R₁ tables')
    (bad : ¬ ∃ rows, Ja_attempt_branch_d ω A₁ R₁ rows) :
    ∃ A₀ R₀, ¬ ∃ rows, Ja_attempt_branch_d ω A₀ R₀ rows := by
  obtain_dep ⟨A₀, R₀, _hA₀B, _hR₀B, _hA₁X, _hR₁X, _hA₁U, _hR₁U,
      _iA, _iR, _shellSpace, _sourceSpaceOut, relation⟩ :=
    js_bad_tree_copied_shell_attempt_space_of_hull_l ZC source mh
      sourceDiagram sourceEnum sourceSpace hull hA₁ hR₁
  exact ⟨A₀, R₀,
    js_bad_tree_copied_shell_attempt_no_branch_l ZC source mh hull relation bad⟩

end CopiedShellAttemptSpace

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
