import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoveringReflectedPrototypeRows
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonRestriction
import Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor.SupportFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence

/-! # Claim 5.12 度零短源的原生限制因子

完整比较先给出原字面测度族的良基直极限。`ep_support_factor_l` 在同一源、
同一有限支撑上构造限制商到完整商的初等因子。拥有者与严格极限秩段把原图
的有限幂判定统一到字面源，因此原图的任意实际短系统都能按真实分量行转运
到该限制商；完整商的良基性再沿因子回拉。

这里不要求 `Ftop ↾ θ = G`，也不把任意目标高度或额外测试集载体放进前提。
必要前提是已经记录的同字面源完整比较，以及拥有者的源低秩证书。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原图在支撑上的字面截取，在拥有者与源一致时，正好是保留源测试集迹的
    限制图。两个限制图因此具有逐行相同的实际函数值。 -/
theoremₛ js_cover_factor_trace_rows_l
    {ω μ K L X R F O θ H G : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ H)
    (below : M.MemberSubset θ L)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (owner : M.TransitiveSet O) (owned : M.mem F O)
    (agree : Ea_agree_d ω μ O X)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H) :
    ∀ a V, Rd_entry_d a V G ↔ M.mem a H ∧ ∃ U, Rd_entry_d a U F ∧
      ∀ T, M.mem T V ↔ M.mem T X ∧ M.mem T U := by
  obtain_dep ⟨Gtrace, graph, _familyTrace, _coherentTrace, rows⟩ :=
    js_cover_source_extender_restrict_l Z source supports below family coherent
  have literal := js_cover_original_extender_restriction_l Z owner owned agree
    family graph.1 rows
  have eq : Gtrace = G := by
    apply literal.1.eq_of_pairMember_iff Z.1 restriction.1
    intro a V
    exact (literal.2 a V).trans (restriction.2 a V).symm
  exact eq ▸ rows

/-- 完整比较的良基性传到同一字面源的任意实际短限制系统。证明先构造限制
    商到完整商的原生因子，再把任意系统的每个真实分量行运到该限制图；
    最后用 `ep_inclusion_l` 与 `wf_of_map_l` 回拉良基性。 -/
theoremₛ js_cover_full_limit_restricted_wf_l
    {ω μ K L X R F O θ slots G J Ograph Zgraph A p T S q Y V : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (owner : M.TransitiveSet O) (owned : M.mem F O)
    (agree : Ea_agree_d ω μ O X)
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
    supports₀, restriction₀, restricted₀, small, limit₀, model₀, _elementary₀, factor, _law⟩ :=
    ep_support_factor_l Z source family coherent below fullSystem fullLimit fullModel
  have rows₀ := js_cover_factor_trace_rows_l Z source supports₀ below family coherent
    owner owned agree restriction₀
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

/-- 度零短源高度定理的完整比较版本。真实拥有者的严格极限秩段给出有限幂
    一致；随后由同字面源的完整比较和原生限制因子供给原定理的良基性前提。
    结论仍是由实际短超幂证书读出的精确序数高度。 -/
theoremₛ Js_cover_prototype_ordinal_table_d.short_degree_zero_height_of_full_limit_l
    {ω α s t C E N Q Hcut A B Heights L J P Ω D β δ p μ K X R F π N₀ V₀
      projecta projectum lam degree O Rowner ρ Kowner : M.Domain}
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
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ Kowner O Rowner)
    (owned : M.mem F O) (sourceInOwner : M.mem X O)
    (sourceRank : Vr_d O ρ X) (limitRank : M.IsLimitOrdinal ρ)
    (criticalInSource : M.mem μ X)
    (comparison : Ep_limit_d Z ω μ L X R F) :
    ∃ κ θ slots G d Y S j height,
      Rd_entry_d β κ C ∧ Rd_entry_d κ θ π ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ slots ∧
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ G p d j ∧
      M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ x, M.mem x height ↔ M.mem x Y ∧ M.IsOrdinal x := by
  have agree : Ea_agree_d ω μ O X := by
    intro n D A' hn hD hA'
    exact (ownerSource.rank_agree_l Z sourceInOwner sourceRank limitRank criticalInSource
      n D A' hn hD hA').symm
  have wellFounded : ∀ κ θ slots G, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) →
      ∀ J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q Y₀ V,
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G J₀ O₀ Z₀ A₀ p₀ T₀ S₀ →
        Di_limit_d A₀ p₀ T₀ S₀ q Y₀ V → Wf_rel_d Y₀ V := by
    intro κ θ slots G cardinal image rows J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q Y₀ V system limit
    exact js_cover_full_limit_restricted_wf_l Z source family coherent
      ownerSource.transitive owned agree (imageBounds κ θ cardinal image).1
      comparison rows system limit
  exact Js_cover_prototype_ordinal_table_d.short_degree_zero_height_l Z tables cuts heights
    heightRow sourceRow nextCardinalRow short background sourceCode source family coherent
    reflection cardinalInHull imageBounds degreeEmpty zeroDegree wellFounded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
