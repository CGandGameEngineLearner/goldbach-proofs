import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBadTreeAttemptCarrierProduction


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section AttemptEnumReflection

variable (Z : M.Models ZF)

private theoremₛ js_bad_tree_attempt_enum_function_reflect_l
    {ω κ K X R₀ μ K' V S₀ c d j E E' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (hE : Rd_entry_d E E' j) :
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E' → M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E := by
  obtain_dep ⟨o, ho⟩ := KP.exists_empty (ZF.modelsKP Z)
  let x : Nonempty {a // M.mem a X} := ⟨⟨ω, source.omega_mem⟩⟩
  let y : Nonempty {a // M.mem a V} := ⟨⟨ω, target.omega_mem⟩⟩
  let ρ : Env (rt_model_l X x) 1 :=
    ⟨fun _ => ⟨E, map.1.1.input_mem_of_pairMember hE⟩,
      fun _ => ⟨ω, source.omega_mem⟩⟩
  let η : Env (rt_model_l V y) 1 :=
    ⟨fun _ => ⟨E', map.1.1.output_mem_of_pairMember hE⟩,
      fun _ => ⟨ω, target.omega_mem⟩⟩
  let φ := Formula.isFunction kpair_convention_l (.bound 0 : Term 1)
  have tr := spred_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega
    ⟨c, R₀, d, S₀, mh.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) ho, mv.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) ho, map⟩
    x y φ (by simp -implicitDefEqProofs [φ])
    ρ η (fun _ => hE)
  have readSource := rt_function_formula_l source.transitive x Z.1
    (KP.exists_pair (ZF.modelsKP Z)) ρ (.bound 0)
  have readTarget := rt_function_formula_l target.transitive y Z.1
    (KP.exists_pair (ZF.modelsKP Z)) η (.bound 0)
  exact fun h => (readSource).mp (tr.mpr ((readTarget).mpr h))

private theoremₛ js_bad_tree_attempt_enum_domain_reflect_l
    {ω κ K X R₀ μ K' V S₀ c d j E E' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (hω : Rd_entry_d ω ω j) (hE : Rd_entry_d E E' j) :
    M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) ω E' → M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) ω E := by
  obtain_dep ⟨o, ho⟩ := KP.exists_empty (ZF.modelsKP Z)
  let x : Nonempty {a // M.mem a X} := ⟨⟨ω, source.omega_mem⟩⟩
  let y : Nonempty {a // M.mem a V} := ⟨⟨ω, target.omega_mem⟩⟩
  let ρ : Env (rt_model_l X x) 2 :=
    ⟨Fin.cases ⟨ω, source.omega_mem⟩ (fun _ => ⟨E, map.1.1.input_mem_of_pairMember hE⟩),
      fun _ => ⟨ω, source.omega_mem⟩⟩
  let η : Env (rt_model_l V y) 2 :=
    ⟨Fin.cases ⟨ω, target.omega_mem⟩ (fun _ => ⟨E', map.1.1.output_mem_of_pairMember hE⟩),
      fun _ => ⟨ω, target.omega_mem⟩⟩
  let φ := Formula.isDomain kpair_convention_l (.bound 0 : Term 2) (.bound 1)
  have images : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j :=
    Fin.cases hω (Fin.cases hE (fun i => Fin.elim0 i))
  have tr := spred_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega
    ⟨c, R₀, d, S₀, mh.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) ho, mv.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) ho, map⟩
    x y φ (by simp -implicitDefEqProofs [φ]) ρ η images
  have readSource := rt_domain_formula_l source.transitive x Z.1
    (KP.exists_pair (ZF.modelsKP Z)) ρ (.bound 0) (.bound 1)
  have readTarget := rt_domain_formula_l target.transitive y Z.1
    (KP.exists_pair (ZF.modelsKP Z)) η (.bound 0) (.bound 1)
  exact fun h => (readSource).mp (tr.mpr ((readTarget).mpr h))

private theoremₛ js_bad_tree_attempt_enum_row_reflect_l
    {ω κ K X R₀ μ K' V S₀ c d j Q E Q' E' i e q A R : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (hω : Rd_entry_d ω ω j) (hQ : Rd_entry_d Q Q' j) (hE : Rd_entry_d E E' j)
    (hiω : M.mem i ω)
    (he : Rd_entry_d i e E) (hq : Rd_entry_d i q Q)
    (hp : KPair_d M q A R)
    (row' : ∀ e' q' A' R', Rd_entry_d i e' E' → Rd_entry_d i q' Q' →
      KPair_d M q' A' R' →
      Fn0_d ω A' e' ∧ ∀ y, M.mem y A' →
        ∃ n, M.mem n ω ∧ Rd_entry_d n y e') :
    Fn0_d ω A e ∧ ∀ x, M.mem x A →
      ∃ n, M.mem n ω ∧ Rd_entry_d n x e := by
  have fixed := map.natural_l Z source.omega source.transitive target.transitive
    mh mv source.omega_mem
  have heX := (rd_entry_transitive_l source.transitive
    (map.1.1.input_mem_of_pairMember hE) he).2
  have hqX := (rd_entry_transitive_l source.transitive
    (map.1.1.input_mem_of_pairMember hQ) hq).2
  have hAR := hp.mem_l M source.transitive hqX
  obtain_dep ⟨e', _, hee'⟩ := map.1.1.2.2 e heX
  obtain_dep ⟨q', _, hqq'⟩ := map.1.1.2.2 q hqX
  obtain_dep ⟨A', _, hAA'⟩ := map.1.1.2.2 A hAR.1
  obtain_dep ⟨R', _, hRR'⟩ := map.1.1.2.2 R hAR.2
  have hp' := (map.kpair_l Z source.omega source.transitive target.transitive
    mh mv hqq' hAA' hRR').mp hp
  have he' := (map.entry_l Z source.omega source.transitive target.transitive
    mh mv (fixed i hiω) hee' hE).mp he
  have hq' := (map.entry_l Z source.omega source.transitive target.transitive
    mh mv (fixed i hiω) hqq' hQ).mp hq
  have targetRow := row' e' q' A' R' he' hq' hp'
  have fn := (map.function_l Z source.omega source.transitive target.transitive
    mh mv hω hAA' hee').mpr targetRow.1
  refine ⟨fn, ?_⟩
  intro x hx
  have hxX := source.transitive A (map.1.1.input_mem_of_pairMember hAA') x hx
  obtain_dep ⟨y, _, hxy⟩ := map.1.1.2.2 x hxX
  have hyA' := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mh mv map hxy hAA').mp hx
  obtain_dep ⟨n, hnω, hny⟩ := targetRow.2 y hyA'
  exact ⟨n, hnω, (map.entry_l Z source.omega source.transitive target.transitive
    mh mv (fixed n hnω) hxy hee').mpr hny⟩

theoremₛ js_bad_tree_attempt_enum_reflect_l
    {ω κ K X R₀ μ K' V S₀ c d j Q E Q' E' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' V S₀)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R₀) (mv : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S₀)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X V j)
    (hω : Rd_entry_d ω ω j) (hQ : Rd_entry_d Q Q' j) (hE : Rd_entry_d E E' j) :
    Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q' E' → Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q E := by
  intro en'
  have sourceFunction :=
    js_bad_tree_attempt_enum_function_reflect_l Z source target mh mv map hE en'.function
  have sourceDomain :=
    js_bad_tree_attempt_enum_domain_reflect_l Z source target mh mv map hω hE en'.domain
  refine ⟨sourceFunction, sourceDomain, ?_⟩
  intro i e q A R he hq hp
  have hiω : M.mem i ω := (sourceDomain i).mpr ⟨e, he⟩
  exact js_bad_tree_attempt_enum_row_reflect_l Z source target mh mv map hω hQ hE
    hiω he hq hp (fun e' q' A' R' he' hq' hp' => en'.rows i e' q' A' R' he' hq' hp')

theoremₛ js_bad_tree_attempt_enum_shell_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) c U R)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP Z)) ω c U R params tables T Q G E Y W z π tests α O V enumeration)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q E) :
    Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω hull.Q' hull.E' := by
  exact js_bad_tree_attempt_enum_reflect_l Z hull.target source hull.model mh hull.map
    hull.omega_image hull.Q_image hull.E_image sourceEnum

end AttemptEnumReflection

section AttemptCarrierProduction

variable (ZC : M.Models ZFC)

theoremₛ js_bad_tree_attempt_copied_protocol_of_enum_l
    {ω κ K c U R params T Q G E Y W z π tests α O V enumeration : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (copyDiagram : ∀ {tables'}
      (hull : Js_bad_tree_parameter_hull_d
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration),
      It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.T' hull.Q' hull.G')
    {tables'}
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration) :
    It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.T' hull.Q' hull.G' ∧
      Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.Q' hull.E' := by
  exact ⟨copyDiagram hull, js_bad_tree_attempt_enum_shell_l (ZFC.models_zf_l ZC) source mh hull sourceEnum⟩

theoremₛ js_bad_tree_attempt_carrier_production_of_enum_l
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
    (copyDiagram : ∀ {tables'}
      (hull : Js_bad_tree_parameter_hull_d
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration),
      It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω hull.T' hull.Q' hull.G') :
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
  refine js_bad_tree_attempt_carrier_production_l ZC source mh
    hparamsU htablesU hparamsCount htablesCount hT hQ hG hE hY hW hz hπ
    htests hα hO hV henumeration sourceDiagram sourceEnum carrierClosure ?_
  intro tables' hull
  exact js_bad_tree_attempt_copied_protocol_of_enum_l ZC source mh sourceEnum copyDiagram hull

end AttemptCarrierProduction

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
