import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverReflectedShortPrototypeFactor
import YesMetaZFC.SetTheory.Collapse.RelationExistence

/-! # Claim 5.12 度零短源的实际原型复制

实际原型复制 `It_ultra_d` 已经给出同一字面源、同一完整测度图的直极限、
传递坍塌和双射。其坍塌图反映内部良基性，因此先从这个原生证书重建完整
`Ep_limit_d`，再把真实短迹系统按有限支撑限制到该原型的初等因子。

这里不以短商已经良基为前提，也不把短迹图换成另一个任意超幂。短系统的
每个分量仍按原测试集迹读取；`ep_support_factor_l` 提供实际支撑与代表像，
`ep_inclusion_l` 提供同一源函数律下的极限比较。度零高度定理消费这条比较
得到的良基性，并保留 Round 66 已有的拥有者源低秩证书。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际原型复制已经是同一完整测度图的良基参考系统。坍塌双射给出原直极限
    的良基性，原系统与源证书补回完整极限的初等性和坍塌证书。 -/
theoremₛ js_cover_native_prototype_limit_l
    {ω μ K L X R F p d j : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R)
    (prototype : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F p d j) :
    Ep_limit_d Z ω μ L X R F := by
  obtain_dep ⟨X', R', Y', S', J, O, U, A, p₀, T, V, q, b, C, W, i, e,
      mx, my, full, limit, model, wc, bij, he, hi, constants, hj, comp⟩ := prototype
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx.1 sourceCode.1
  have wf : Wf_rel_d C W :=
    wf_of_collapse_l Z (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) wc
  have elementary := full.toEp_graph_d.elementary_l Z source family coherent
  have collapse := ep_collapse_l Z source family full limit model elementary wf
  exact ⟨J, O, U, A, p₀, T, V, q, b, C, W, full, limit, model, wf,
    elementary, collapse⟩

/-- 从实际原型复制的完整极限，把良基性传到同一字面短迹系统的任意实际直极限。
    证明保留短图 `G` 与逐行迹公式，只使用原型在真实支撑上的限制因子。 -/
theoremₛ js_cover_native_prototype_restricted_wf_l
    {ω μ K L X R F O θ slots G J Ograph Zgraph A p T S q Y V c dprot jprot : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (owner : M.TransitiveSet O) (owned : M.mem F O)
    (agree : Ea_agree_d ω μ O X)
    (below : M.MemberSubset θ L)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (prototype : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c dprot jprot)
    (rows : ∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G J Ograph Zgraph A p T S)
    (limit : Di_limit_d A p T S q Y V) :
    Wf_rel_d Y V := by
  have comparison := js_cover_native_prototype_limit_l Z source family coherent
    sourceCode prototype
  exact js_cover_full_limit_restricted_wf_l Z source family coherent owner owned agree
    below comparison rows system limit

/-- 度零短源高度定理的实际原型复制版本。真实拥有者的严格极限秩段给出有限幂
    一致；实际原型复制供给原生良基参考系统，限制比较消费同一短迹系统。 -/
theoremₛ Js_cover_prototype_ordinal_table_d.short_degree_zero_height_of_native_prototype_l
    {ω α s t C E N Q Hcut A B Heights L J P Ω D β δ p μ K X R F π N₀ V₀
      projecta projectum lam degree O Rowner ρ Kowner dprot jprot : M.Domain}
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
    (prototype : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F p dprot jprot) :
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
    exact js_cover_native_prototype_restricted_wf_l Z source family coherent
      ownerSource.transitive owned agree (imageBounds κ θ cardinal image).1
      sourceCode prototype rows system limit
  exact Js_cover_prototype_ordinal_table_d.short_degree_zero_height_l Z tables cuts heights
    heightRow sourceRow nextCardinalRow short background sourceCode source family coherent
    reflection cardinalInHull imageBounds degreeEmpty zeroDegree wellFounded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
