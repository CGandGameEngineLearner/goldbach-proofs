import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessActiveBackgroundFactor
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoverLeastWitnessMergedActiveIndex
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopyApplication

/-! # Claim 5.4 active limit：反射复制图下的背景完整比较

先在背景字面源上装配实际的有限支撑超幂系统，再把已良基的比较目标沿
真实反射图 `π` 与拥有者移位图 `σ` 复制到该系统。`ep_copy_l` 在节点
`(a,[f])` 上使用 `(σ(a),[π(f)])`，并以有限支撑、函数拉回和共同分量方程
证明代表无关；所得 `Ec_limit_d` 同时记录精确代表比较图、常值方块和唯一性。
目标完整比较的良基性沿该图回拉，随后与背景系统的初等性和坍塌拼成
`Ep_limit_d`。最后从实际主动索引行取得同一个短图 `G`，并在该 `G` 上
产出普通超幂证书。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 已良基的比较目标沿实际反射复制图给出背景字面源的完整比较。
    返回的 `Ec_limit_d` 保留代表比较图 `τ` 的精确 `Ec_node_d` 方程，
    不以有限幂一致替代函数载体，也不预含背景侧的 `Ep_limit_d`。 -/
theoremₛ js_least_witness_background_full_comparison_of_copy_l
    {ω κ κ' L L' K K' X R Y S N N' R₀ R₁ F F'
      cX cY b b' π σ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (family : Em_source_d ω κ L X F)
    (family' : Em_source_d ω κ' L' Y F')
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (coherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y F')
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) cX X R) (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) cY Y S)
    (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cX cY X Y π) (hκ : Rd_entry_d κ κ' π)
    (owner : M.TransitiveSet N) (owner' : M.TransitiveSet N')
    (h₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N R₀) (h₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' R₁)
    (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R₀) (hωN : M.mem ω N)
    (hL : Rd_entry_d L L' σ) (hF : Rd_entry_d F F' σ)
    (agree : Ea_maps_d ω κ X π σ)
    (comparison' : Ep_limit_d Z ω κ' L' Y S F') :
    ∃ q c C W q' c' C' W',
      Ep_limit_d Z ω κ L X R F ∧
      Ec_limit_d Z ω cX X cY Y π σ q q' c C W c' C' W' := by
  obtain_dep ⟨J, O, Zgraph, A, p, T, V, q, c, C, W,
    system, limit, model, elementary⟩ :=
    ep_ultrapower_l Z source family coherent
  obtain_dep ⟨J', O', Zgraph', A', p', T', S', q', c', C', W',
    system', limit', model', wf', _elementary', _collapse'⟩ := comparison'
  have raw : Ec_limit_d Z ω cX X cY Y π σ q q' c C W c' C' W' :=
    ep_copy_l Z source target hm hn hπ hκ owner owner' h₀ h₁ hσ theory hωN
      hL hF family family' coherent coherent' agree system limit model
      system' limit' model'
  have wf : Wf_rel_d C W := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, descends⟩ := raw
    exact descends wf'
  have collapse : Ep_collapse_d Z ω X R q c C W :=
    ep_collapse_l Z source family system limit model elementary wf
  have built : Ep_limit_d Z ω κ L X R F :=
    ⟨J, O, Zgraph, A, p, T, V, q, c, C, W,
      system, limit, model, wf, elementary, collapse⟩
  exact ⟨q, c, C, W, q', c', C', W', built, raw⟩

/-- 实际主动索引行给出的短图与反射复制产生的背景完整比较相接。
    同一个 `G` 同时满足原完成行和顶图的有限支撑截取方程；最终超幂
    就在这个 `G` 上，而不是在另选的图或另设的良基目标上。 -/
theoremₛ js_least_witness_active_background_full_comparison_l
    {ω κ ν L K R E α X Yshift shift zero one A l Ftop TopSpace
      κ' L' K' Y S N N' R₀ R₁ F' cX cY b b' π σ : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (κν : M.mem κ ν) (νL : M.mem ν L)
    (νX : M.mem ν X) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (family' : Em_source_d ω κ' L' Y F')
    (coherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y F')
    (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) cY Y S)
    (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cX cY X Y π) (hκ : Rd_entry_d κ κ' π)
    (owner : M.TransitiveSet N) (owner' : M.TransitiveSet N')
    (h₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N R₀) (h₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' R₁)
    (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R₀) (hωN : M.mem ω N)
    (hL : Rd_entry_d L L' σ) (hF : Rd_entry_d Ftop F' σ)
    (agree : Ea_maps_d ω κ X π σ)
    (comparison' : Ep_limit_d Z ω κ' L' Y S F')
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) cX X R) :
    Ep_limit_d Z ω κ L X R Ftop ∧
    (∃ q c C W q' c' C' W',
      Ec_limit_d Z ω cX X cY Y π σ q q' c C W c' C' W') ∧
    ∃ r H G, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      M.mem G X ∧ Momega_support_cut_d ω ν H G ∧
      Momega_support_cut_d ω ν Ftop G ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H) ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U Ftop) ∧
      (∀ G', Momega_support_cut_d ω ν Ftop G' → G = G') ∧
      Em_source_d ω κ ν X G ∧
      Momega_active_measure_d ω X A one ν G ∧
      ∃ d j, It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G cX d j ∧ It_source_d Z ω d := by
  obtain_dep ⟨r, H, G, rX, rE, row, gX, fullCut, topCut, rowEntry,
    topEntry, unique, shortFamily, measure⟩ :=
    js_least_witness_merged_active_index_cut_l Z oa lev source shiftMap top family
      active ne zeroX oneX oL κν νL νX νl activeAt indexed
  obtain_dep ⟨q, c, C, W, q', c', C', W', comparison, copyGraph⟩ :=
    js_least_witness_background_full_comparison_of_copy_l Z source target family
      family' topCoherent coherent' hm hn hπ hκ owner owner' h₀ h₁ hσ theory
      hωN hL hF agree comparison'
  have below : M.MemberSubset ν L := oL.transitive ν νL
  have shortCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X G :=
    js_least_witness_active_cut_coherence_l Z topCoherent below topCut
  obtain_dep ⟨qg, cg, Cg, Vg, ⟨cert⟩⟩ :=
    js_least_witness_active_canonical_ultrapower_l Z source shortFamily shortCoherent
  obtain_dep ⟨d, j, ultra, newSource⟩ :=
    js_least_witness_active_limit_it_ultra_l Z source family topCoherent below
      topCut comparison cert hm
  exact ⟨comparison, ⟨q, c, C, W, q', c', C', W', copyGraph⟩,
    r, H, G, rX, rE, row, gX, fullCut, topCut, rowEntry, topEntry, unique,
    shortFamily, measure, ⟨d, j, ultra, newSource⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
