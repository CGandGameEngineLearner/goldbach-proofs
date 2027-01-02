import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCopiedShellAttemptSpace
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptLift
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptRank


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section

variable (Z : M.Models ZF)

/-- A cofinal branch with elementary legs into a common target yields an actual
descending sequence of finite attempts. The root constraint uses an empty graph. -/
theoremₛ js_attempt_descent_of_branch_embedding_l
    {ω T Q G E B Y W z π A R d P : M.Domain}
    (hω : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T Q G) (enumeration : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q E)
    (branch : It_branch_d ω T B) (legs : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y W P)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R)
    (empty : ∀ x, ¬ M.mem x π) :
    ∃ rows, Ja_attempt_branch_d ω A R rows := by
  have attempt (k : M.Domain) (hk : M.mem k B) (j : M.Domain) (hj : Rd_entry_d k j P) :
      ∃ s L, KPair_d M s k L ∧ M.mem s A ∧ Ja_lift_d (kp_pair_l (ZF.modelsKP Z)) T G E k j L := by
    obtain_dep ⟨c, X, V, hc, mdl⟩ := diagram.model_l Z (branch.subset k hk)
    have terminal := legs.elementary k j c X V hj hc mdl
    obtain_dep ⟨L, node, read⟩ := ja_node_of_l Z hω diagram enumeration
      (branch.subset k hk) hc mdl legs.model terminal (fun x y hxy => by
        obtain ⟨p, _, hp⟩ := hxy
        exact (empty p hp).elim)
    obtain_dep ⟨s, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total k L
    exact ⟨s, L, pair, (space.nodes s).mpr ⟨k, L, pair, node⟩,
      node.lift_l Z diagram enumeration read⟩
  obtainₛ F, raw, read := ⟪k ∈ B ↦ s ∈ A | ∃ j L,
    rd_entry0_sat_l(k, j, P) ∧ kpair0_sat_l(s, k, L) ∧ ja_lift_sat_l(T, G, E, k, j, L)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro k hk
    obtain ⟨j, hj⟩ := (legs.domain k).mp hk
    obtain_dep ⟨s, L, pair, _, lift⟩ := attempt k hk j hj
    exact ⟨s, j, L, hj, pair, lift⟩
  case unique =>
    intro k _ s t hs ht
    obtain_dep ⟨j, L, hj, pair, lift⟩ := hs
    obtain_dep ⟨j', L', hj', pair', lift'⟩ := ht
    have sameJ := legs.function.2 k j j' hj hj'
    subst j'
    have sameL := lift.unique_l (ZF.modelsKP Z) lift'
    subst L'
    exact kpair_unique_l M Z.1 pair pair'
  case bound =>
    intro k s hk hs
    obtain_dep ⟨j, L, hj, pair, lift⟩ := hs
    obtain_dep ⟨t, L', pair', ht, lift'⟩ := attempt k hk j hj
    have same := lift.unique_l (ZF.modelsKP Z) lift'
    subst L'
    exact (kpair_unique_l M Z.1 pair' pair) ▸ ht
  have fn : Fn0_d B A F := fn0_of_function_l (ZF.modelsKP Z) raw
  have rowExtends {k l s t : M.Domain} (hk : M.mem k l) (edge : Rd_entry_d k l T)
      (hs : Rd_entry_d k s F) (ht : Rd_entry_d l t F) : Rd_entry_d t s R := by
    obtain_dep ⟨_, j, L, hj, pair, lift⟩ := (read k s).mp hs
    obtain_dep ⟨_, j', L', hj', pair', lift'⟩ := (read l t).mp ht
    obtain_dep ⟨g, hg⟩ := diagram.map_l Z edge
    refine (space.edges s t).mpr ⟨(fn.bound_l hs).2, (fn.bound_l ht).2,
      k, L, l, L', pair, pair', hk, edge, ?_⟩
    intro i p q hip hiq r hr
    obtain_dep ⟨n, y, pr⟩ := (lift.2.2 i p hip).1 r hr
    obtain_dep ⟨hn, e, f, x, v, he, hf, hnx, hxv, hvy⟩ :=
      ((lift.2.2 i p hip).2 n y).mp ⟨r, pr, hr⟩
    obtain_dep ⟨a, X, V, ha, mdl⟩ := diagram.model_l Z (diagram.order.bound k l edge).1
    obtain_dep ⟨b, X', V', hb, mdl'⟩ := diagram.model_l Z (diagram.order.bound k l edge).2
    have trans := diagram.elementary k l g a X V b X' V' hg ha hb mdl mdl'
    have leg := legs.elementary k j a X V hj ha mdl
    obtain_dep ⟨v', hv', hvv'⟩ := trans.1.1.2.2 v (leg.1.1.input_mem_of_pairMember hvy)
    obtain_dep ⟨y', _, hv'y'⟩ := (legs.elementary l j' b X' V' hj' hb mdl').1.1.2.2 v' hv'
    have yEq := leg.1.1.1.2 v y' y (legs.commute k l g j j' hg hj hj' v v' y' hvv' hv'y') hvy
    have ik := diagram.map_bound_l Z hf
    obtain_dep ⟨f', hf'⟩ := diagram.map_l Z (diagram.order.trans i k l ik edge)
    have hnl := (diagram.order.ordinal.mem (diagram.order.bound k l edge).2).transitive k hk n hn
    have nqy : Rd_entry_d n y q := ((lift'.2.2 i q hiq).2 n y).mpr
      ⟨hnl, e, f', x, v', he, hf', hnx,
        diagram.comp i k l f g f' hf hg hf' x v v' hxv hvv', yEq ▸ hv'y'⟩
    obtain ⟨r', pr', hr'⟩ := nqy
    exact (kpair_unique_l M Z.1 pr' pr) ▸ hr'
  obtain_dep ⟨o, _, ho⟩ := hω.1.1
  obtain_dep ⟨k, hk, _⟩ := branch.cofinal o ho
  obtain_dep ⟨S, stages, _, step, _⟩ := branch.successor_sequence_l Z hω diagram.order hk
  obtain_dep ⟨rows, comp⟩ := cp0_exists_l (ZF.modelsKP Z) stages fn
  refine ⟨rows, comp.1, ?_⟩
  intro n m s t succ hs ht
  obtain_dep ⟨k, hnk, hks⟩ := (comp.entry_l stages fn).mp hs
  obtain_dep ⟨l, hml, hlt⟩ := (comp.entry_l stages fn).mp ht
  have pred := step n m k l succ hnk hml
  exact rowExtends pred.1 ((pred.2 k).mpr
    (Or.inr (diagram.order.refl k (branch.subset k (stages.bound_l hnk).2)))) hks hlt

/-- Decode the terminal stages and compatible maps from the same descent through
the attempt relation. The resulting cofinal branch has a well-founded direct limit
whenever the target of the finite maps is well founded. -/
theoremₛ js_attempt_descent_wf_branch_l
    {ω T Q G E Y W z π A R rows d : M.Domain}
    (hω : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T Q G) (enumeration : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q E)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R)
    (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y W) (targetWf : Wf_rel_d Y W)
    (descent : Ja_attempt_branch_d ω A R rows) :
    ∃ B P, Ja_path_d ω T rows B ∧ It_wf_branch_d Z ω ω T Q G B ∧
      It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y W P ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ Ja_leg_d E rows i f := by
  obtain_dep ⟨B, path⟩ :=
    ja_path_l Z hω diagram.order space descent.function descent.descent
  obtain_dep ⟨P, legs, readLegs⟩ :=
    ja_decode_l Z hω diagram enumeration target space descent.function path
  obtain_dep ⟨zero, _, hz⟩ := hω.1.1
  obtain_dep ⟨i, hi, _⟩ := path.branch.cofinal zero hz
  have well := it_realized_branch_l Z hω diagram path.branch ⟨i, hi⟩
    (legs.realizer_l Z hω) targetWf
  exact ⟨B, P, path, well, legs, readLegs⟩

/-- A well-founded cofinal branch supplies a set-sized well-founded target
and a descent. Take the raw branch limit itself as the target. -/
theoremₛ js_omega_wf_branch_iff_attempt_l
    {ω T Q G E z π : M.Domain} (hω : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T Q G) (enumeration : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q E)
    (empty : ∀ x, ¬ M.mem x π) :
    (∃ B, It_wf_branch_d Z ω ω T Q G B) ↔
      ∃ d Y W A R rows, Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y W ∧ Wf_rel_d Y W ∧
        Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R ∧ Ja_attempt_branch_d ω A R rows := by
  constructor
  · rintro ⟨B, well⟩
    obtain_dep ⟨branch, L, D, p, H, S, q, d, Y, W, _, system,
      elementary, limit, mdl, wf⟩ := well
    obtain_dep ⟨id, identity, read⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (X := Y) (c := d) hω
    obtain_dep ⟨P, _, cone, _, _, _⟩ := it_limit_cone_l Z hω diagram branch.subset
      system elementary limit mdl mdl identity (fun y hy => ⟨y, hy, (read y y).mpr ⟨hy, rfl⟩⟩)
    obtain_dep ⟨A, R, space⟩ := ja_space_l Z hω diagram enumeration
      (Y := Y) (W := W) (z := z) (π := π)
    obtain_dep ⟨rows, descent⟩ := js_attempt_descent_of_branch_embedding_l Z hω diagram
      enumeration branch cone.toIt_embedding_d space empty
    exact ⟨d, Y, W, A, R, rows, mdl, wf, space, descent⟩
  · rintro ⟨d, Y, W, A, R, rows, mdl, wf, space, descent⟩
    obtain_dep ⟨B, _, _, well, _, _⟩ :=
      js_attempt_descent_wf_branch_l Z hω diagram enumeration space mdl wf descent
    exact ⟨B, well⟩

/-- Failure of the original tree gives well-foundedness of the concrete search
relation for each fixed well-founded target. -/
theoremₛ js_attempt_wf_of_no_wf_branch_l
    {ω T Q G E Y W z π A R d : M.Domain}
    (hω : M.IsOmega ω) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T Q G) (enumeration : Ja_enum_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q E)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP Z)) ω T Q G E Y W z π A R)
    (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y W) (targetWf : Wf_rel_d Y W)
    (bad : ¬ ∃ B, It_wf_branch_d Z ω ω T Q G B) :
    Wf_rel_d A R := by
  apply wf_of_no_desc_l Z dc
  intro rows fn hdesc
  obtain_dep ⟨B, _, _, well, _, _⟩ :=
    js_attempt_descent_wf_branch_l Z hω diagram enumeration space target targetWf ⟨fn, hdesc⟩
  exact bad ⟨B, well⟩

end

section

variable (ZC : M.Models ZFC)

/-- Pull back well-foundedness along the selected countable hull and rank the
actual inverse images of the search carriers in the hull. -/
theoremₛ js_bad_tree_copied_shell_attempt_rank_l
    {ω κ K c U R params tables T Q G E Y W z π tests α O V enumeration
      A₁ R₁ d : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G) (en : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables T Q G E Y W z π tests α O V enumeration)
    (hA₁ : M.mem A₁ tables) (hR₁ : M.mem R₁ tables)
    (target : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y W) (targetWf : Wf_rel_d Y W)
    (bad : ¬ ∃ B, It_wf_branch_d (ZFC.models_zf_l ZC) ω ω T Q G B) :
    ∃ A₀ R₀ β F,
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
        T Q G E Y W z π A₁ R₁ hull.j ∧
      Wf_rel_d A₀ R₀ ∧ M.IsOrdinal β ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F A₀ β ∧ Wr_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A₀ R₀ F := by
  have dc : Dc_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω := ZFC.dc_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC source.omega
  have wf := js_attempt_wf_of_no_wf_branch_l (ZFC.models_zf_l ZC) source.omega dc
    diagram en space target targetWf bad
  obtain_dep ⟨A₀, R₀, _, _, _, _, _, _, _, _, _, _, copied⟩ :=
    js_bad_tree_copied_shell_attempt_space_of_hull_l ZC source mh
      diagram en space hull hA₁ hR₁
  have shellWf := ja_bounded_attempt_bad_tree_reflection_l (ZFC.models_zf_l ZC) hull.target source
    hull.model mh hull.map copied.sourceSpace copied.targetSpace
    copied.nodeImage copied.relationImage dc wf
  obtain_dep ⟨β, F, ord, fn, _, rank⟩ := wr_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) shellWf
  exact ⟨A₀, R₀, β, F, copied, shellWf, ord, fn, rank⟩

end

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
