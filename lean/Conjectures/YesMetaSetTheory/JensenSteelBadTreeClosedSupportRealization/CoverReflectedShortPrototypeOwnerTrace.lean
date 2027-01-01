import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverReflectedShortPrototypeNativeCopy
import YesMetaZFC.Model.SetTheory.ReducedPower.Restriction

/-! # Claim 5.12 度零短源的 owner 迹因子

Round 67 的短高度定理仍用拥有者源低秩证书把完整测度图的字面限制与源内
迹图认同。本文件删除这组拥有者前提：完整 owner 行 `U` 与其源内迹行
`P = X ∩ U` 在每个源测试集上给出同一判定。源中的精确等号测试集和成员
测试集把这一判定转成同一个约化幂模型码，因此短迹系统可以直接作为完整
原型的支撑限制因子。

这里仍不声称完整原型 `It_ultra_d` 由短表产生，也不把短商良基性改名为
另一个前提。完整原型继续提供良基参考端；被删除的是 Round 67 因子比较
所需的 owner 传递性、owner 源、源秩、极限秩和临界点成员前提。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 完整 owner 行与同一支撑的源内迹行在全部源测试集上判定一致。迹行由
    原限制构造给出；完整图的函数性把它对应的 owner 行唯一化。 -/
theoremₛ js_cover_owner_trace_test_rows_l
    {ω μ L X F H G a P U : M.Domain}
    (family : Em_source_d ω μ L X F)
    (rows : ∀ a V, Rd_entry_d a V G ↔ M.mem a H ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T V ↔ M.mem T X ∧ M.mem T U₀)
    (traceRow : Rd_entry_d a P G) (ownerRow : Rd_entry_d a U F) :
    ∀ T, M.mem T X → (M.mem T P ↔ M.mem T U) := by
  obtain ⟨_, U₀, row, trace⟩ := (rows a P).mp traceRow
  have same := family.function a U₀ U row ownerRow
  subst U₀
  intro T hTX
  exact (trace T).trans (and_iff_right hTX)

/-- 同一支撑的完整 owner 分量与源内迹分量具有同一个约化幂分量码。完整
    分量的源内限制由精确测试集构造；它与迹行外延相等，再由模型码唯一性
    统一短系统与完整系统中的分量码。 -/
theoremₛ js_cover_owner_trace_component_code_l
    {ω μ K L X R F B H G a d e : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (below : M.MemberSubset B L)
    (rows : ∀ a V, Rd_entry_d a V G ↔ M.mem a H ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T V ↔ M.mem T X ∧ M.mem T U₀)
    (small : Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω μ B X R G a d)
    (full : Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F a e) :
    d = e := by
  obtain ⟨m, D, P, pool, p, C, T, hm, hB, space, aP, hpool, modelP⟩ := small
  obtain ⟨n, E, U, pool', p', C', T', hn, hL, space', aU, hpool', modelU⟩ := full
  have sameLength := hL.domain_eq_l Z.1 (hB.mono_target_l below)
  subst n
  have sameSpace : E = D := Z.1.eq_of_same_members E D fun s =>
    (space' s).trans (space s).symm
  subst E
  have samePool : pool' = pool := Z.1.eq_of_same_members pool' pool fun f =>
    (hpool' f).trans (hpool f).symm
  subst pool'
  obtain ⟨_, U₀, aU₀, trace⟩ := (rows a P).mp aP
  have sameRow := family.function a U₀ U aU₀ aU
  subst U₀
  have tests := js_cover_owner_trace_test_rows_l family rows aP aU
  have hD := source.space_mem_l Z hm space
  obtain ⟨c, sourceCode⟩ := source.code
  have ultra := family.at_l Z.1 aU hL space
  obtain ⟨field, V, hfield, _, readV, modelV⟩ :=
    rs_restrict_model_l Z source.omega source.transitive sourceCode source.theory
      hD ultra hpool' modelU
  have sameTrace : V = P := Z.1.eq_of_same_members V P fun A => by
    constructor
    · intro hAV
      obtain ⟨hAfield, hAU⟩ := (readV A).mp hAV
      have hAX := ((hfield A).mp hAfield).1
      exact (tests A hAX).mpr hAU
    · intro hAP
      have hAX := ((trace A).mp hAP).1
      have hAU := (tests A hAX).mp hAP
      exact (readV A).mpr ⟨(hfield A).mpr ⟨hAX, ultra.base.bounds A hAU⟩, hAU⟩
  subst V
  exact modelP.unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 modelV

/-- 完整系统到源内迹限制系统的初等因子。与 `ep_support_factor_l` 不同，
    这里的限制图逐行保存 `X ∩ U`，不要求完整 owner 分量本身已经包含于
    `X`。分量码一致由上一引理从原测试表取得。 -/
theoremₛ js_cover_owner_trace_support_factor_l
    {ω μ K L X R F B J O U A p T V q c C W : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (below : M.MemberSubset B L)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W) :
    ∃ H G J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ c₀ C₀ W₀ g,
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧
      Em_source_d ω μ B X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ B X G ∧
      (∀ a P, Rd_entry_d a P G ↔ M.mem a H ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T P ↔ M.mem T X ∧ M.mem T U₀) ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ B X R G J₀ O₀ U₀ A₀ p₀ T₀ V₀ ∧
      Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ W₀ ∧
      Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O₀ A₀ p₀ T₀ V₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c C₀ C g ∧
      ∀ a f E E', Ep_repr_d q₀ a f E → (Rd_entry_d E E' g ↔ Ep_repr_d q a f E') := by
  obtain ⟨H, supports⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega B
  obtain ⟨G, graph, family₀, coherent₀, rows⟩ :=
    js_cover_source_extender_restrict_l Z source supports below family coherent
  obtain_dep ⟨J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, small, limit₀, model₀, elem₀⟩ :=
    ep_ultrapower_l Z source family₀ coherent₀
  obtain_dep ⟨_, codes⟩ := full.codes
  obtain_dep ⟨_, codes₀⟩ := small.codes
  have elem := full.toEp_graph_d.elementary_l Z source family coherent
  have oldRow {a d} (ad : Rd_entry_d a d U₀) : Rd_entry_d a d U := by
    obtain_dep ⟨n, hn, ha, inj⟩ := (small.indices a).mp (codes₀.bound_l ad).1
    have haJ := (full.indices a).mpr ⟨n, hn, ha.mono_target_l below, inj⟩
    obtain_dep ⟨d', _, ad'⟩ := codes.2.1 a haJ
    obtain_dep ⟨m, D, P, pool, r, Q, S, hm, hb, space, aP, reps, comp⟩ :=
      small.components a d ad
    obtain_dep ⟨m', D', U', pool', r', Q', S', hm', hb', space', aU', reps', comp'⟩ :=
      full.components a d' ad'
    have smallComponent : Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω μ B X R G a d :=
      ⟨m, D, P, pool, r, Q, S, hm, hb, space, aP, reps, comp⟩
    have fullComponent : Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F a d' :=
      ⟨m', D', U', pool', r', Q', S', hm', hb', space', aU', reps', comp'⟩
    have same := js_cover_owner_trace_component_code_l Z source family below rows
      smallComponent fullComponent
    exact same.symm ▸ ad'
  have inside : M.MemberSubset A₀ A := by
    intro u hu
    obtain_dep ⟨a, B', tag, d, D, S, ad, code, hB'⟩ := (small.nodes u).mp hu
    exact (full.nodes u).mpr ⟨a, B', tag, d, D, S, oldRow ad, code, hB'⟩
  have arrow {u v} (uv : Rd_entry_d u v T₀) : Rd_entry_d u v T := by
    obtain_dep ⟨hu, hv, a, b, P, Q, up, vq, m, n, r, f, g, hm, hn, hr, hb, hba, hf, hg, pull⟩ :=
      (small.arrows u v).mp uv
    exact (full.arrows u v).mpr ⟨inside u hu, inside v hv, a, b, P, Q, up, vq, m, n, r, f, g,
      hm, hn, hr, hb.mono_target_l below, cp0_mono_l below hba, hf, hg, pull⟩
  obtainₛ r, restr := ⟪q ↾ A₀⟫ using (kp_pair_l (ZF.modelsKP Z))
  have hr := restr.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) limit.projection) inside
  have commute u v E E' (uv : Rd_entry_d u v T₀)
      (uE : Rd_entry_d u E r) (vE' : Rd_entry_d v E' r) : E = E' :=
    limit.commute_l full.diagram (arrow uv) ((restr.2 u E).mp uE).2 ((restr.2 v E').mp vE').2
  have cone a d P S (stage : Di_stage_d (kp_pair_l (ZF.modelsKP Z)) A₀ p₀ V₀ a d P S) :
      ∃ k, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d c P C k ∧ ∀ x y, Rd_entry_d x y k ↔ M.mem x P ∧ Rd_entry_d x y r := by
    obtain_dep ⟨x, hx⟩ := stage.1.2.1
    have aJ := (small.projection.bound_l ((stage.2.1 x).mp hx).2).2
    obtain_dep ⟨b, _, ab⟩ := codes₀.2.1 a aJ
    obtain_dep ⟨_, _, _, _, _, D, R', _, _, _, _, _, comp⟩ := small.components a b ab
    obtain_dep ⟨v, _, hv, _, tag, _⟩ := ep_tag_l Z source.omega small.codes small.nodes small.index
      small.toEg_graph_d.label_l small.toEg_graph_d.relation_l stage ab comp.code
    obtain_dep ⟨s, hs, stageMap⟩ := ep_stage_embedding_l Z source.omega full.toEg_graph_d full.diagram
      limit elem model (oldRow ab) comp.code
    obtain_dep ⟨k, hk, spec⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hv hs
    refine ⟨k, hk, fun x y => (spec x y).trans (and_congr_right fun hx => ?_)⟩
    constructor
    · rintro ⟨D', xv, sy⟩
      obtain_dep ⟨_, u, pair, uy⟩ := (stageMap D' y).mp sy
      have same := kpair_unique_l M Z.1 ((tag x D').mp xv).2 pair
      exact (restr.2 x y).mpr ⟨((stage.2.1 x).mp hx).1, same.symm ▸ uy⟩
    · intro xy
      obtain_dep ⟨D', hD', xv⟩ := hv.1.1.2.2 x hx
      exact ⟨D', xv, (stageMap D' y).mpr ⟨hD', x, ((tag x D').mp xv).2, ((restr.2 x y).mp xy).2⟩⟩
  obtain_dep ⟨g, hg, law, _⟩ := di_factor_elementary_l Z source.omega small.diagram limit₀ elem₀
    model₀ model (fn0_of_function_l (ZF.modelsKP Z) hr) commute cone
  have forward {a f E E'} (smallRep : Ep_repr_d q₀ a f E) (edge : Rd_entry_d E E' g) :
      Ep_repr_d q a f E' := by
    obtain_dep ⟨u, P, tag, hf, uE⟩ := smallRep
    obtain_dep ⟨y, _, uy⟩ := hr.2.2 u (limit₀.projection.bound_l uE).1
    have same := hg.1.1.1.2 E y E' (law u E y uE uy) edge
    exact ⟨u, P, tag, hf, same ▸ ((restr.2 u y).mp uy).2⟩
  refine ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
    supports, graph, family₀, coherent₀, rows, small, limit₀, model₀, elem₀, hg,
    fun a f E E' smallRep => ⟨forward smallRep, ?_⟩⟩
  intro oldRep
  obtain_dep ⟨u, P, tag, hf, uE⟩ := smallRep
  obtain_dep ⟨y, _, Ey⟩ := hg.1.1.2.2 E (limit₀.projection.bound_l uE).2
  have other := forward (⟨u, P, tag, hf, uE⟩ : Ep_repr_d q₀ a f E) Ey
  obtain_dep ⟨_, n, hn, ha, D, sp, fn⟩ := other.source_l Z family full limit
  obtain_dep ⟨V', row⟩ := family.total n a hn ha
  have eq := rp_eq_refl_l (family.at_l Z.1 row ha sp).base fn
  exact (ep_repr_atoms_l Z family full limit row other oldRep).1.mpr eq ▸ Ey

/-- 完整比较的良基性沿 owner 迹因子传到任意同一字面短迹系统。这里不再
    需要拥有者传递性、owner 源或任何低秩一致性。 -/
theoremₛ js_cover_owner_trace_limit_restricted_wf_l
    {ω μ K L X R F θ slots G J Ograph Zgraph A p T S q Y V : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (below : M.MemberSubset θ L)
    (comparison : Ep_limit_d Z ω μ L X R F)
    (rows : ∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G J Ograph Zgraph A p T S)
    (limit : Di_limit_d A p T S q Y V) :
    Wf_rel_d Y V := by
  obtain ⟨Jfull, Ofull, Zfull, Afull, pfull, Tfull, Sfull, qfull, cfull, Cfull, Wfull,
    fullSystem, fullLimit, fullModel, fullWf, _fullElementary, _fullCollapse⟩ := comparison
  obtain ⟨H, G₀, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
    supports₀, _graph₀, restricted₀, _coherent₀, rows₀, small, limit₀, model₀, _elementary₀,
    factor, _law⟩ := js_cover_owner_trace_support_factor_l Z source family coherent below
      fullSystem fullLimit fullModel
  have wf₀ : Wf_rel_d C₀ W₀ := by
    apply wf_of_map_l Z fullWf (fn0_of_function_l (ZF.modelsKP Z) factor.1.1)
    intro B D E F hBD hBE hDF
    exact (factor.relation_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega model₀ fullModel hBE hDF).mp hBD
  have components₀ : ∀ a c, Rd_entry_d a c Zgraph →
      Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G₀ a c := by
    intro a c hac
    obtain ⟨n, D, Ucomp, pool, proj, C, relation, hn, ha, hD, haUcomp, hpool, model⟩ :=
      system.components a c hac
    obtain ⟨_, Uorig, haUorig, trace⟩ := (rows a Ucomp).mp haUcomp
    have haH : M.mem a H := (supports₀ a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩
    have haUfactor : Rd_entry_d a Ucomp G₀ :=
      (rows₀ a Ucomp).mpr ⟨haH, Uorig, haUorig, trace⟩
    exact ⟨n, D, Ucomp, pool, proj, C, relation, hn, ha, hD, haUfactor, hpool, model⟩
  have graph₀ : Ep_graph_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G₀ J Ograph Zgraph A p T S := {
    order := system.order
    order_spec := system.order_spec
    projection := system.projection
    indices := system.indices
    codes := system.codes
    nodes := system.nodes
    index := system.index
    components := components₀
    relations := system.relations
    arrows := system.arrows
  }
  have system₀ : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G₀ J Ograph Zgraph A p T S :=
    ⟨graph₀, system.diagram, system.representatives⟩
  obtain ⟨c, sourceCode⟩ := source.code
  obtain ⟨e, he, heRel, _heLaw⟩ :=
    ep_inclusion_l Z sourceCode sourceCode (fun _ hx => hx)
      restricted₀ restricted₀ system₀ limit small limit₀
  apply wf_of_map_l Z wf₀ (fn0_of_function_l (ZF.modelsKP Z) he.1)
  intro B D E F hBD hBE hDF
  exact (heRel B D E F hBE hDF).mp hBD

/-- 原生完整原型给出参考良基性；owner 迹因子把它传到同一短迹系统。 -/
theoremₛ js_cover_owner_trace_prototype_restricted_wf_l
    {ω μ K L X R F θ slots G J Ograph Zgraph A p T S q Y V c dprot jprot : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (below : M.MemberSubset θ L)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (prototype : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c dprot jprot)
    (rows : ∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G J Ograph Zgraph A p T S)
    (limit : Di_limit_d A p T S q Y V) :
    Wf_rel_d Y V := by
  have comparison := js_cover_native_prototype_limit_l Z source family coherent sourceCode prototype
  exact js_cover_owner_trace_limit_restricted_wf_l Z source family coherent below comparison
    rows system limit

/-- 度零短源高度定理的 owner 迹版本。完整实际原型仍提供良基参考端，但
    Round 67 的 owner 源低秩参数已全部删除；反射原型表给出的短迹行直接
    构造到完整原型的初等因子。 -/
theoremₛ Js_cover_prototype_ordinal_table_d.short_degree_zero_height_of_owner_trace_l
    {ω α s t C E N Q Hcut A B Heights L J P Ω D β δ p μ K X R F π N₀ V₀
      projecta projectum lam degree dprot jprot : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q Hcut A B)
    (heights : Js_cover_prototype_ordinal_table_d Z ω α P Ω D)
    (heightRow : Rd_entry_d β δ D) (sourceRow : Rd_entry_d β p P)
    (nextCardinalRow : Rd_entry_d β lam A)
    (short : M.mem δ Ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N₀ V₀)
    (cardinalInHull : ∀ κ, Rd_entry_d β κ C → M.mem κ N₀)
    (imageBounds : ∀ κ θ, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      M.MemberSubset θ L ∧ M.mem θ Ω)
    (degreeEmpty : ∀ x, ¬ M.mem x degree)
    (zeroDegree : Js_cover_largest_degree_d ω projecta projectum lam degree)
    (prototype : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F p dprot jprot) :
    ∃ κ θ slots G d Y S j height,
      Rd_entry_d β κ C ∧ Rd_entry_d κ θ π ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ slots ∧
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ G p d j ∧
      M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ x, M.mem x height ↔ M.mem x Y ∧ M.IsOrdinal x := by
  have wellFounded : ∀ κ θ slots G, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) →
      ∀ J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q Y₀ V,
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G J₀ O₀ Z₀ A₀ p₀ T₀ S₀ →
        Di_limit_d A₀ p₀ T₀ S₀ q Y₀ V → Wf_rel_d Y₀ V := by
    intro κ θ slots G cardinal image rows J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q Y₀ V system limit
    exact js_cover_owner_trace_prototype_restricted_wf_l Z source family coherent
      (imageBounds κ θ cardinal image).1 sourceCode prototype rows system limit
  exact Js_cover_prototype_ordinal_table_d.short_degree_zero_height_l Z tables cuts heights
    heightRow sourceRow nextCardinalRow short background sourceCode source family coherent
    reflection cardinalInHull imageBounds degreeEmpty zeroDegree wellFounded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
