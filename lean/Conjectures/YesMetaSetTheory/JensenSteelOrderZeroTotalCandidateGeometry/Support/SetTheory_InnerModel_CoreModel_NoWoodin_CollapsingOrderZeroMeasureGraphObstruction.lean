import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeArchiveImage
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSourcePushforward
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxProjectedCompleteness
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxProjectedNormal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxNormalMeasureReturn.PhalanxMeasureReturn


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A graph value is also the singleton measure of the original column.
Each witness is bounded by the Kuratowski pairs that encode its occurrence. -/
private set_predicate Js_order_zero_measure_graph_value_d /
    js_order_zero_measure_graph_value_m (g x G) in M :=
  ⟪∃ p ∈ g, ∃ t ∈ p, ∃ V ∈ t, kpair0_sat_l(p, x, V) ∧
    (∃ q ∈ G, ∃ s ∈ q, ∃ a ∈ s, kpair0_sat_l(q, a, V) ∧
      (∃ b ∈ a, ∃ d ∈ b, ∃ z ∈ d, kpair0_sat_l(b, z, x) ∧
        (∀ w ∈ z, ¬ (w = w)) ∧ (∀ r ∈ a, kpair0_sat_l(r, z, x))))⟫

private theorem js_order_zero_measure_graph_value_delta_l {n} (g x G : Term n) :
    (js_order_zero_measure_graph_value_m g x G).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) ?_)))
  refine .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) ?_)))
  exact .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (.forallMem _ (.neg (.atom _ _ _))) (.forallMem _ (kpair0_delta_l ..))))))

include Z in
private theoremₛ js_order_zero_measure_graph_value_read_l
    {g x G zero : M.Domain} (empty : ∀ z, ¬ M.mem z zero) :
    Js_order_zero_measure_graph_value_d g x G ↔
      ∃ V a, Rd_entry_d x V g ∧
        Js_order_zero_singleton_index_d zero x a ∧ Rd_entry_d a V G := by
  constructor
  · rintro ⟨p, hp, t, _, V, _, graphPair, q, hq, s, _, a, _, measurePair,
      b, hb, d, _, z, _, support, noMembers, only⟩
    have eq : z = zero := Z.1.eq_of_same_members z zero fun w =>
      ⟨fun hw => (noMembers w hw (fun _ => Iff.rfl)).elim,
        fun hw => (empty w hw).elim⟩
    subst z
    exact ⟨V, a, ⟨p, graphPair, hp⟩, ⟨⟨b, hb, support⟩, only⟩, ⟨q, measurePair, hq⟩⟩
  · rintro ⟨V, a, ⟨p, graphPair, hp⟩, ⟨⟨b, hb, support⟩, only⟩, ⟨q, measurePair, hq⟩⟩
    obtain_dep ⟨t, htp, hVt⟩ := (kpair_union_l M graphPair V).mpr (Or.inr rfl)
    obtain_dep ⟨s, hsq, has⟩ := (kpair_union_l M measurePair a).mpr (Or.inl rfl)
    obtain_dep ⟨d, hdb, hzd⟩ := (kpair_union_l M support zero).mpr (Or.inl rfl)
    exact ⟨p, hp, t, htp, V, hVt, graphPair, q, hq, s, hsq, a, has, measurePair,
      b, hb, d, hdb, zero, hzd, support, fun w hw _ => empty w hw, only⟩

private theoremₛ js_order_zero_graph_singleton_index_l
    {ω μ ℓ Y F zero : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ z, ¬ M.mem z zero)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F) :
    Js_order_zero_singleton_index_d zero μ data.a := by
  have oOne := (hω.isOrdinal (ZF.modelsKP Z)).mem data.one_mem
  have emptyData z (hz : M.mem z data.zero) : False := by
    have hzOne := oOne.transitive data.zero data.zero_mem z hz
    exact KP.mem_irrefl_d (ZF.modelsKP Z) data.zero (data.singleton z hzOne ▸ hz)
  have zeroEq : data.zero = zero := Z.1.eq_of_same_members data.zero zero fun z =>
    ⟨fun h => (emptyData z h).elim, fun h => (empty z h).elim⟩
  have seed : Rd_entry_d zero μ data.a := zeroEq ▸ data.support_zero
  obtain_dep ⟨q, hq, hqA⟩ := seed
  refine ⟨⟨q, hqA, hq⟩, ?_⟩
  intro t ht
  obtain_dep ⟨i, hi, x, _, pair⟩ := data.support.1 t ht
  have hiEq : i = zero := (data.singleton i hi).trans zeroEq
  subst i
  have hx := (fn0_function_l (ZF.modelsKP Z) data.support).1.2 zero x μ ⟨t, pair, ht⟩ ⟨q, hq, hqA⟩
  exact hx ▸ pair

/-- A selected graph value retains the original index and measure edge of
its original source row. -/
theoremₛ js_order_zero_measure_graph_original_edge_l
    {ω X A₀ D zero graph frow fν fF ξ V : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ z, ¬ M.mem z zero)
    (selection : Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph)
    (value : Rd_entry_d ξ V graph) :
    ∃ r ν G ℓ a, Rd_entry_d ξ G fF ∧ M.mem r A₀ ∧ Rd_triple_d r ν ξ G ∧ M.mem ξ ℓ ∧
      Ei_d ω ℓ a ∧ Js_order_zero_singleton_index_d zero ξ a ∧ Rd_entry_d a V G := by
  obtain_dep ⟨r, ν, G, ℓ, _, _, hG, hr, tag, hξℓ, data, same⟩ := selection.source ξ V value
  exact ⟨r, ν, G, ℓ, data.a, hG, hr, tag, hξℓ, data.index,
    js_order_zero_graph_singleton_index_l Z hω empty data, same ▸ data.measure⟩

/-- In the selected collapse, the image of the old selection graph at the
identity class is the actual singleton measure in the target extender. -/
theoremₛ js_order_zero_measure_graph_target_edge_l
    {ω μ K X R U Y A₀ j D zero graph frow fν fF F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hDU : M.mem D U) (hDX : M.mem D X) (hDμ : M.MemberSubset D μ)
    (empty : ∀ z, ¬ M.mem z zero)
    (selection : Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph)
    (hFG : M.mem fF cert.G) (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F) :
    ∃ imageGraph V a, Rd_entry_d graph imageGraph j ∧ Rd_entry_d μ V imageGraph ∧
      Js_order_zero_singleton_index_d zero μ a ∧ Rd_entry_d a V F := by
  obtain ⟨constant, hconstant⟩ :=
    js_order_zero_const_exists_l Z owner owner.cardinal_mem selection.member
  have hconstantG := (cert.stage.functions constant.graph).mpr
    ⟨constant.member, constant.function⟩
  obtain_dep ⟨b, hb, hconstantClass⟩ :=
    cert.stage.model.map.projection.2.2 constant.graph hconstantG
  obtain_dep ⟨imageGraph, _, hgraphValue⟩ := cert.collapse_function.2.1 b hb
  have imageEdge : Rd_entry_d graph imageGraph j := (realizer graph imageGraph).mpr
    ⟨selection.member, b, ⟨constant.graph, hconstantClass, hconstant⟩, hgraphValue⟩
  obtain_dep ⟨_, sourceCode⟩ := owner.code
  have relChange (f g : M.Domain) :
      Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U cert.E f g ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g := by
    constructor
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A, hAU, fun ξ hξ => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hfx, hgy, hxy⟩ := hA ξ hξ
      exact ⟨x, hx, y, hy, hfx, hgy,
        (sourceCode.2 x y).mpr ⟨hx, hy, ((cert.stage.membership x y).mp hxy).2.2⟩⟩
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A, hAU, fun ξ hξ => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hfx, hgy, hxy⟩ := hA ξ hξ
      exact ⟨x, hx, y, hy, hfx, hgy,
        (cert.stage.membership x y).mpr ⟨hx, hy, ((sourceCode.2 x y).mp hxy).2.2⟩⟩
  have modelR : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) μ X U R cert.c cert.G cert.p cert.C cert.T := {
    map := cert.stage.model.map
    code := cert.stage.model.code
    relation := by
      intro f g B E hf hg
      exact (cert.stage.model.relation f g B E hf hg).trans (relChange f g) }
  obtain_dep ⟨d, S, targetModel, readS⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨μ, (cert.collapse_function.bound_l cert.identity_value).2⟩
  have targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S := ⟨targetModel, readS⟩
  have collapseMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cert.c d cert.C Y cert.F :=
    js_order_zero_measured_collapse_smap_l Z owner.omega
      cert.stage.model.code targetModel readS collapse
  let φ : Formula 1 3 := js_order_zero_measure_graph_value_m .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := js_order_zero_measure_graph_value_m_freeClosed _ _ _ rfl rfl rfl
  have sat (ρ : Env M 3) : Formula.satisfies ρ φ ↔
      Js_order_zero_measure_graph_value_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) :=
    js_order_zero_measure_graph_value_sat_l Z.1 ρ .newest (.bound 1) (.bound 2)
  let f : Fin 3 → M.Domain := Fin.cases constant.graph (Fin.cases cert.id.graph (fun _ => fF))
  let ρ : Env M 3 := ⟨Fin.cases imageGraph (Fin.cases μ (fun _ => F)), fun _ => μ⟩
  have hidG := (cert.stage.functions cert.id.graph).mpr ⟨cert.id.member, cert.id.function⟩
  have hf : ∀ i, M.mem (f i) cert.G := Fin.cases hconstantG (Fin.cases hidG (fun _ => hFG))
  have values : ∀ i, ∃ c, Rd_entry_d (f i) c cert.p ∧ Rd_entry_d c (ρ.bound i) cert.F :=
    Fin.cases ⟨b, hconstantClass, hgraphValue⟩
      (Fin.cases ⟨cert.a, cert.ida, cert.identity_value⟩ (fun _ => FValue))
  have los := rs_delta_image_l Z owner.omega owner.transitive sourceCode owner.theory
    (Sc_collection_d.uniform_l (kp_pair_l (ZF.modelsKP Z)) owner.collection owner.cardinal_small)
    owner.cardinal_mem cert.ultra cert.stage.functions modelR cert.transitive
    targetCode collapseMap φ closed (js_order_zero_measure_graph_value_delta_l ..) f hf ρ values
  have targetSat : Formula.satisfies ρ φ := los.mpr ⟨D, hDX, hDU, hDμ, by
    intro ξ hξ η entries
    have hξμ := hDμ ξ hξ
    have hgraph : Rd_entry_d ξ (η.bound 0) constant.graph := entries 0
    have hpoint : Rd_entry_d ξ (η.bound 1) cert.id.graph := entries 1
    have hcolumn : Rd_entry_d ξ (η.bound 2) fF := entries 2
    have graphEq := (fn0_function_l (ZF.modelsKP Z) constant.function).1.2 ξ (η.bound 0) graph
      hgraph (hconstant ξ hξμ)
    have pointEq := (fn0_function_l (ZF.modelsKP Z) cert.id.function).1.2 ξ (η.bound 1) ξ
      hpoint (cert.identity ξ hξμ)
    obtain_dep ⟨V, _, hV⟩ := selection.function.2.1 ξ hξ
    obtain_dep ⟨_, _, G, _, a, hG, _, _, _, _, canonical, measure⟩ :=
      js_order_zero_measure_graph_original_edge_l Z owner.omega empty selection hV
    have columnEq := (fn0_function_l (ZF.modelsKP Z) ((cert.stage.functions fF).mp hFG).2).1.2
      ξ G (η.bound 2) hG hcolumn
    apply (sat η).mpr
    apply (js_order_zero_measure_graph_value_read_l Z empty).mpr
    rw [graphEq, pointEq]
    exact ⟨V, a, hV, canonical, columnEq ▸ measure⟩⟩
  obtain_dep ⟨V, a, hV, canonical, measure⟩ :=
    (js_order_zero_measure_graph_value_read_l Z empty).mp ((sat ρ).mp targetSat)
  exact ⟨imageGraph, V, a, imageEdge, hV, canonical, measure⟩

include Z in
private theoremₛ js_order_zero_graph_measure_eq_l
    {ω μ ℓ Y F zero a V : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ z, ¬ M.mem z zero)
    (family : Em_source_d ω μ ℓ Y F)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F)
    (canonical : Js_order_zero_singleton_index_d zero μ a) (measure : Rd_entry_d a V F) :
    V = data.V := by
  have actual := js_order_zero_graph_singleton_index_l Z hω empty data
  obtain_dep ⟨p, hpA, hp⟩ := canonical.1
  obtain_dep ⟨q, hqA, hq⟩ := actual.1
  have sameSupport : a = data.a := Z.1.eq_of_same_members a data.a fun t =>
    ⟨fun ht => kpair_unique_l M Z.1 hq (canonical.2 t ht) ▸ hqA,
      fun ht => kpair_unique_l M Z.1 hp (actual.2 t ht) ▸ hpA⟩
  exact family.function a V data.V measure (sameSupport.symm ▸ data.measure)

/-- Read the original locality certificate in the target membership model. -/
private theoremₛ js_order_zero_local_short_row_l
    {ω μ K Y S ℓ F : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S μ ℓ F) :
    ∃ (hw : M.mem ω Y) (hμ : M.mem μ Y) (hℓ : M.mem ℓ Y) (hF : M.mem F Y),
      let nx : Nonempty {x // M.mem x Y} := ⟨⟨μ, hμ⟩⟩
      let N := rt_model_l Y nx
      let J := rt_pair_l target.transitive nx Z.1 (target.algebra_l (ZF.modelsKP Z)).pair
      Ex_short_d J (⟨ω, hw⟩ : N.Domain) ⟨μ, hμ⟩ ⟨ℓ, hℓ⟩ ⟨F, hF⟩ := by
  obtain_dep ⟨hw, hμ, hℓ, hF, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) target.code).mp locality
  let nx : Nonempty {x // M.mem x Y} := ⟨⟨μ, hμ⟩⟩
  let N := rt_model_l Y nx
  let w : N.Domain := ⟨ω, hw⟩
  let k : N.Domain := ⟨μ, hμ⟩
  let l : N.Domain := ⟨ℓ, hℓ⟩
  let G : N.Domain := ⟨F, hF⟩
  let J := rt_pair_l target.transitive nx Z.1 (target.algebra_l (ZF.modelsKP Z)).pair
  let ρ : Env N 4 := ⟨Fin.cases G (Fin.cases l (Fin.cases k (fun _ => w))), fun _ => w⟩
  have ext := rt_model_ext_l Z.1 target.transitive nx
  exact ⟨hw, hμ, hℓ, hF, (ex_short_sat_l J ext ρ (.bound 3) (.bound 2) (.bound 1) .newest).mp sat⟩

/-- The original singleton coordinate projects to a normal measure owned
by the target. Normality uses the locality of the original target column. -/
private theoremₛ js_order_zero_graph_singleton_projection_l
    {ω μ K Y S ℓ F : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S μ ℓ F)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F) :
    ∃ K' Q W, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' Y S ∧ M.mem Q Y ∧ Source_d Y μ Q ∧
      Ed_push_d data.D μ data.V data.π W ∧ Js_phalanx_normal_measure_d Y μ W := by
  obtain_dep ⟨hw, hμ, hℓ, hF, short⟩ := js_order_zero_local_short_row_l Z target locality
  obtain_dep ⟨_, code⟩ := target.code
  let nx : Nonempty {x // M.mem x Y} := ⟨⟨μ, hμ⟩⟩
  let N := rt_model_l Y nx
  let k : N.Domain := ⟨μ, hμ⟩
  let l : N.Domain := ⟨ℓ, hℓ⟩
  let G : N.Domain := ⟨F, hF⟩
  have ext := rt_model_ext_l Z.1 target.transitive nx
  have oμ := (locality.ordinals_l (ZF.modelsKP Z) target.transitive target.code).1
  obtain_dep ⟨K', owner⟩ := target.rebase_l hμ (oμ.transitive ω short.uncountable)
    (sc_ordinal_small_l Z target.omega target.transitive code target.theory hμ oμ)
  have av := rd_entry_transitive_l target.transitive hF data.measure
  have hDY := owner.space_mem_l Z data.one_mem data.space
  have hπY := js_order_zero_singleton_projection_source_owned_l Z owner data
  let n : N.Domain := ⟨data.one, target.transitive ω hw data.one data.one_mem⟩
  let z : N.Domain := ⟨data.zero, target.transitive data.one n.property data.zero data.zero_mem⟩
  let a : N.Domain := ⟨data.a, av.1⟩
  let V : N.Domain := ⟨data.V, av.2⟩
  let D : N.Domain := ⟨data.D, hDY⟩
  have fn := (rt_fn_l target.transitive nx Z.1 n l a).mpr data.support
  have space (s : N.Domain) : N.mem s D ↔ Fn0_d n k s :=
    (data.space s.val).trans (rt_fn_l target.transitive nx Z.1 n k s).symm
  have seed := (rt_entry_l target.transitive nx Z.1 z k a).mpr data.support_zero
  have edge := (rt_entry_l target.transitive nx Z.1 a V G).mpr data.measure
  have maximal := short.measures.at_l ext edge fn space
  have free := short.nonprincipal a V z k edge seed (KP.mem_irrefl_d (ZF.modelsKP Z) μ)
  have complete := short.complete n a V D fn edge space
  have coordinate : Ep_coord_d μ data.D data.zero data.π :=
    ⟨fn0_of_function_l (ZF.modelsKP Z) data.projection, data.projection_read⟩
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) data.π data.D μ := by
    refine ⟨⟨data.projection, data.projection_injective⟩, ?_⟩
    intro x hx
    obtainₛ s, hs, read := ⟪data.one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    have hsD := (data.space s).mpr (fn0_of_function_l (ZF.modelsKP Z) hs)
    exact ⟨s, hsD, (data.projection_read s x).mpr
      ⟨hsD, (read data.zero x).mpr ⟨data.zero_mem, rfl⟩⟩⟩
  have powers := js_phalanx_owner_finite_powers_l Z target locality
  obtain_dep ⟨P, hP, powerP⟩ := powers data.one data.D data.one_mem hDY data.space
  obtain_dep ⟨Q, hQ, powerQ⟩ := js_phalanx_project_power_l Z target.omega target.transitive
    code target.theory hμ hDY hπY bij hP powerP
  obtain_dep ⟨W, hW, push, ultra⟩ := js_phalanx_project_ultra_l Z target.omega target.transitive
    code target.theory hμ hDY hπY bij av.2 hP powerP hQ powerQ maximal
  have freeW := js_phalanx_project_nonprincipal_l Z target.transitive hμ hDY av.2 hW bij push maximal free
  have completeW := js_phalanx_project_complete_l Z target.omega target.transitive
    code target.theory hμ hDY hπY bij av.2 hW push complete
  have normalW := js_phalanx_project_normal_l Z owner locality powers data.one_mem data.zero_mem
    data.support data.support_zero data.space data.measure hπY coordinate hμ hW push
  exact ⟨K', Q, W, owner, hQ, powerQ, push, hμ, hW, ⟨ultra, freeW, completeW, normalW⟩⟩

/-- Every old subset of the critical point is the intersection of its
actual image with the seed ordinal. -/
private theoremₛ js_order_zero_critical_subset_cover_l
    {ω μ K K' X R Y S A₀ B₀ j k : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' Y S)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k) :
    ∀ A, M.mem A X → M.MemberSubset A μ → M.mem A Y := by
  intro A hAX sub
  have hj : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1
  obtain_dep ⟨B, hBY, image⟩ := hj.2.2 A hAX
  have point (x : M.Domain) (hx : M.mem x μ) : M.mem x A ↔ M.mem x B := by
    let φ : Formula 1 2 := .mem (.bound 1) .newest
    let ρ : Env M 2 := ⟨Fin.cases A (fun _ => x), fun _ => x⟩
    let η : Env M 2 := ⟨Fin.cases B (fun _ => x), fun _ => x⟩
    have hφ : φ.FreeClosed := ⟨rfl, rfl⟩
    have tr := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive
      φ hφ (.mem _ _) ρ η (Fin.cases image (fun _ => crit.fixed x hx))
    change
      (Formula.satisfies ρ φ ↔ Formula.satisfies η φ) at tr
    exact tr
  obtain_dep ⟨_, code⟩ := target.code
  let ρ : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  let φ : UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1) }
  have read (x : M.Domain) : φ.denote ρ x ↔ M.mem x B := by
    simp only [φ, schema_eval, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨C, hCY, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega target.transitive
    code target.theory φ (by simp only [schema_read, φ]; exact .mem _ _)
    ρ (fun _ => hBY) target.cardinal_mem
  have same : C = A := Z.1.eq_of_same_members C A fun x => by
    constructor
    · intro hx
      obtain ⟨hxμ, hform⟩ := (spec x).mp hx
      exact (point x hxμ).mpr ((read x).mp hform)
    · intro hx
      have hxμ := sub x hx
      exact (spec x).mpr ⟨hxμ, (read x).mpr ((point x hxμ).mp hx)⟩
  exact same ▸ hCY

/-- The projected measure is normal in the old source and belongs to its
selected ultrapower. Its singleton edge comes from the old selection graph. -/
theoremₛ js_order_zero_measure_graph_mitchell_predecessor_l
    {ω μ K K' X R U Y S A₀ B₀ j k D zero graph frow fν fF F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hDU : M.mem D U) (hDX : M.mem D X) (hDμ : M.MemberSubset D μ)
    (empty : ∀ z, ¬ M.mem z zero)
    (selection : Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph)
    (hFG : M.mem fF cert.G) (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (hμℓ : M.mem μ ℓ) (family : Em_source_d ω μ ℓ Y F)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S) (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S μ ℓ F)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (insideSource : M.MemberSubset Y X) :
    ∃ imageGraph, ∃ data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F, ∃ W,
      Rd_entry_d graph imageGraph j ∧ Rd_entry_d μ data.V imageGraph ∧
      Ed_push_d data.D μ data.V data.π W ∧ Js_phalanx_normal_measure_d X μ W ∧ M.mem W Y := by
  obtain_dep ⟨imageGraph, V, a, image, value, canonical, measure⟩ :=
    js_order_zero_measure_graph_target_edge_l Z owner cert collapse realizer
      hDU hDX hDμ empty selection hFG FValue
  obtain_dep ⟨data⟩ := js_order_zero_singleton_coordinate_data_exists_l Z owner.omega hμℓ family
  have sameMeasure := js_order_zero_graph_measure_eq_l Z owner.omega empty family data canonical measure
  obtain_dep ⟨_, Q, W, targetμ, hQY, powerQ, push, hμY, hWY, normalY⟩ :=
    js_order_zero_graph_singleton_projection_l Z target locality data
  have down : Ea_subset_d ω μ Y X := fun _ _ A _ _ _ hAY => insideSource A hAY
  have cover := js_order_zero_critical_subset_cover_l Z owner targetμ emb crit
  have up := ea_subset_cover_l Z owner targetμ crit.ordinal cover down
  have hWX := insideSource W hWY
  have normalX := js_phalanx_measure_test_transfer_l Z targetμ owner up crit.ordinal
    (fun _ h => h) hμY owner.cardinal_mem hQY powerQ hWY hWX normalY
  exact ⟨imageGraph, data, W, image, sameMeasure ▸ value, push,
    ⟨owner.cardinal_mem, hWX, normalX⟩, hWY⟩

/-- Mitchell order zero for the selected normal measure. A predecessor
would be a normal measure of the old source in the range of this collapse. -/
def Js_order_zero_mitchell_zero_d {μ U X Y : M.Domain}
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y) : Prop :=
  ∀ W, Js_phalanx_normal_measure_d X μ W → ¬ ∃ b, Rd_entry_d b W cert.F

/-- Any total critical row in the original Ω-truncation gives a Mitchell
predecessor. The original locality and length apply to that same row. -/
theoremₛ js_order_zero_native_cut_sequence_excludes_total_l
    {ω Ω μ K K' X R U Y S A₀ B₀ A j k : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j) (hA₀X : M.mem A₀ X) (hU : M.mem U X)
    (cut : Je_seq_passive_cut_d B₀ Ω A)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k) (insideSource : M.MemberSubset Y X)
    (rowLocality : ∀ ν row ℓ F, M.mem row A → Rd_triple_d row ν μ F →
      Em_source_d ω μ ℓ Y F → It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S μ ℓ F)
    (orderZero : Js_order_zero_mitchell_zero_d Z cert) :
    ¬ Js_phalanx_sequence_total_d ω Y A μ := by
  rintro ⟨ν, row, ℓ, F, rowMem, tag, family⟩
  have locality := rowLocality ν row ℓ F rowMem tag family
  obtain_dep ⟨_, _, lengthMem, _, short⟩ := js_order_zero_local_short_row_l Z target locality
  have criticalBelow : M.mem μ ℓ := short.above
  have archiveEdge := js_order_zero_native_archive_image_l Z owner cert realizer emb hA₀X
  have hB₀Y : M.mem B₀ Y := by
    obtain_dep ⟨_, b, _, image⟩ := (realizer A₀ B₀).mp archiveEdge
    exact (cert.collapse_function.bound_l image).2
  have hrowY := cert.transitive B₀ hB₀Y row ((cut row).mp rowMem).1
  obtain ⟨hνY, _, hFY⟩ := rd_triple_mem_l tag cert.transitive hrowY
  have represent (x : M.Domain) (hx : M.mem x Y) :
      ∃ f, M.mem f cert.G ∧ ∃ b, Rd_entry_d f b cert.p ∧ Rd_entry_d b x cert.F := by
    obtain_dep ⟨b, hb, bx⟩ := collapse.onto x hx
    obtain_dep ⟨f, fb⟩ := (cert.stage.model.map.range b).mp hb
    exact ⟨f, cert.stage.model.map.projection.input_mem_of_pairMember fb, b, fb, bx⟩
  obtain_dep ⟨frow, hrowG, rowValue⟩ := represent row hrowY
  obtain_dep ⟨fν, hνG, νValue⟩ := represent ν hνY
  obtain_dep ⟨fF, hFG, FValue⟩ := represent F hFY
  obtain_dep ⟨D, zero, graph, hDU, hDX, hDμ, empty, selection, _⟩ :=
    js_order_zero_total_row_source_family_readback_l Z owner cert collapse realizer hU
      archiveEdge cut hrowG hνG hFG rowValue νValue FValue rowMem tag lengthMem criticalBelow family
  obtain_dep ⟨_, _, W, _, _, _, normalX, hWY⟩ :=
    js_order_zero_measure_graph_mitchell_predecessor_l Z owner cert collapse realizer
      hDU hDX hDμ empty selection hFG FValue criticalBelow family target locality emb crit insideSource
  obtain_dep ⟨b, _, hW⟩ := collapse.onto W hWY
  exact orderZero W normalX ⟨b, hW⟩

/-- Apply the exclusion to the original model and sequence tables in
Definition 4.2(c). -/
theoremₛ js_order_zero_native_cut_sequence_stable_at_l
    {ω Ω μ K K' X R U Y S A₀ B₀ A j k
      a α T Q G E Applied Degrees N L D Seq i d γ : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (sequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq)
    (iRow : Rd_entry_d i d Q) (code : KPair_d M d Y S) (seqRow : Rd_entry_d i A Seq)
    (largest : Js_phalanx_largest_cardinal_d Z Y γ) (inside : Js_internal_cofinality_d Y μ γ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j) (hA₀X : M.mem A₀ X) (hU : M.mem U X)
    (cut : Je_seq_passive_cut_d B₀ Ω A)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k) (insideSource : M.MemberSubset Y X)
    (rowLocality : ∀ ν row ℓ F, M.mem row A → Rd_triple_d row ν μ F →
      Em_source_d ω μ ℓ Y F → It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S μ ℓ F)
    (orderZero : Js_order_zero_mitchell_zero_d Z cert) :
    Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq i := by
  have excluded := js_order_zero_native_cut_sequence_excludes_total_l Z owner cert collapse
    realizer emb hA₀X hU cut target crit insideSource rowLocality orderZero
  intro c' Y' S' A' γ' μ' iRow' code' seqRow' _ largest' inside'
  have sameModel : c' = d := tree.models.2 i c' d iRow' iRow
  subst c'
  obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M code' code
  have sameSeq : A' = A := sequences.2 i A' A seqRow' seqRow
  subst A'
  have sameCardinal : γ' = γ :=
    (Js_phalanx_largest_cardinal_d.unique_l Z target largest largest').symm
  subst γ'
  have sameCofinality : μ' = μ := Js_internal_cofinality_d.unique_l Z inside' inside
  subst μ'
  exact excluded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
