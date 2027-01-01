import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessActiveLimitFactor
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoverLeastWitnessMergedActiveIndex

/-! # Claim 5.4 active limit：背景字面源上的短超幂因子

从合并主动索引行恢复同一个规范短图，在背景字面源上构造规范商证书，
再把完整比较极限的良基性经 `js_least_witness_active_limit_it_ultra_l`
用于该短图。后续消费者只在第二侧已经具有同一字面短图上的实际超幂时
读取共同像层；两侧都由完整比较证书恢复时，还要求第二侧拥有同一顶图
上的原生源族、协调律与完整比较证书。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 完整背景比较在字面源 `X` 上恢复第一个短超幂。短族由实际顶图的规范
    截取给出，低秩一致只用于两源之间的交换，不用于搬运函数载体。 -/
theoremₛ js_least_witness_active_background_short_ultrapower_l
    {ω κ ν L K K' J J' E α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ c : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E)
    (commonRank : ∃ V β, M.mem V X ∧ M.mem V X' ∧
      Vr_d X β V ∧ Vr_d X' β V ∧ M.IsLimitOrdinal β ∧ M.mem ν V)
    (successor : M.SuccessorOf θ ν)
    (comparison : Ep_limit_d Z ω κ L X R Ftop)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
    ∃ r H G d j, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      M.mem G X ∧ Momega_support_cut_d ω ν H G ∧
      Momega_support_cut_d ω ν Ftop G ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U H) ∧
      (∀ a U, Rd_entry_d a U G ↔
        (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U Ftop) ∧
      (∀ G', Momega_support_cut_d ω ν Ftop G' → G = G') ∧
      Em_source_d ω κ ν X G ∧
      Ea_agree_d ω ν X X' ∧ Ea_agree_d ω κ X X' ∧
      Momega_active_measure_d ω X A one ν G ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c d j ∧ It_source_d Z ω d ∧
      ∀ n a T, M.mem n ω → Fn0_d n ν a → M.mem T θ →
        ∃ p q, KPair_d M p one q ∧ KPair_d M q a T ∧
          (M.mem p A ↔ ∃ U, M.mem U X ∧ Rd_entry_d a U G ∧ M.mem T U) := by
  obtain_dep ⟨r, H, G, rX, rE, row, gX, fullCut, topCut, _, _, unique,
    shortFamily, measure⟩ :=
    js_least_witness_merged_active_index_cut_l Z oa lev source shiftMap top family active
      ne zeroX oneX oL κν νL wide.cardinal_mem νl activeAt indexed
  have below : M.MemberSubset ν L := oL.transitive ν νL
  have shortCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X G :=
    js_least_witness_active_cut_coherence_l Z topCoherent below topCut
  obtain_dep ⟨qg, cg, Cg, Vg, ⟨cert⟩⟩ :=
    js_least_witness_active_canonical_ultrapower_l Z source shortFamily shortCoherent
  obtain_dep ⟨d, j, ultra, newSource⟩ :=
    js_least_witness_active_limit_it_ultra_l Z source family topCoherent below topCut
      comparison cert hm
  obtain_dep ⟨V, β, hVX, hVX', rank, rank', hβ, hν⟩ := commonRank
  have initial : Ea_agree_d ω ν X X' :=
    js_least_witness_common_rank_finite_agreement_l Z wide wide' hVX rank hVX' rank' hβ hν
  have belowκ : Ea_agree_d ω κ X X' :=
    initial.mono_l Z (oν.transitive κ κν)
  have cutClosed : M.MemberSubset θ X := by
    intro T hT
    rcases (successor T).mp hT with hTν | same
    · exact source.transitive ν wide.cardinal_mem T hTν
    · exact (Z.1.eq_of_same_members T ν same).symm ▸ wide.cardinal_mem
  refine ⟨r, H, G, d, j, rX, rE, row, gX, fullCut, topCut,
    (fun _ _ => fullCut.entry_l), (fun _ _ => topCut.entry_l), unique,
    shortFamily, initial, belowκ, measure, ultra, newSource, ?_⟩
  intro n a T hn ha hT
  exact measure n a T hn ha (cutClosed T hT)

/-- 第一侧的短超幂由完整背景比较恢复，第二侧保留为同一字面短图上的
    实际超幂。两张截取图由规范截取唯一性识别，然后读取共同像层。 -/
theoremₛ js_least_witness_active_background_comparison_l
    {ω κ ν L K K' J J' E α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ G c c' d' Ybg Sbg j' B₁ : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E)
    (commonRank : ∃ V β, M.mem V X ∧ M.mem V X' ∧
      Vr_d X β V ∧ Vr_d X' β V ∧ M.IsLimitOrdinal β ∧ M.mem ν V)
    (successor : M.SuccessorOf θ ν)
    (comparison : Ep_limit_d Z ω κ L X R Ftop)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (cutG : Momega_support_cut_d ω ν Ftop G)
    (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (hn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Ybg Sbg)
    (ultra' : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c' d' j')
    (image' : Rd_entry_d ν B₁ j') :
    ∃ d j Y S B₀,
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c d j ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      Rd_entry_d ν B₀ j ∧ B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j ↔ Rd_entry_d x y j')) ∧
      (∀ x y, M.mem x B₀ → M.mem y B₀ →
        (Rd_entry_d x y S ↔ Rd_entry_d x y Sbg)) := by
  obtain_dep ⟨_, _, G₀, d, j, _, _, _, _, _, topCut, _, _, _, shortFamily,
    initial, _, _, ultra, _, _⟩ :=
    js_least_witness_active_background_short_ultrapower_l Z oa lev source source' wide wide'
      shiftMap top family topCoherent active ne zeroX oneX oL oν κν νL νl
      activeAt indexed commonRank successor comparison hm
  have sameGraph : G₀ = G := topCut.unique_l Z.1 cutG
  subst G₀
  obtain_dep ⟨Y, S, hn, _⟩ := ultra.target_mem_l Z
  obtain_dep ⟨B₀, _, image⟩ :=
    (ultra.elementary_l Z hm.1 hn.1).1.1.2.2 ν wide.cardinal_mem
  obtain_dep ⟨sameImage, sameEdges, sameRelation⟩ :=
    js_least_witness_active_index_initial_segment_ultrapower_l Z source source' wide wide'
      shortFamily initial oν κν hm hm' hn hn' ultra ultra' image image'
  exact ⟨d, j, Y, S, B₀, ultra, hn, image, sameImage, sameEdges, sameRelation⟩

/-- 两侧完整比较证书分别在各自字面源上时，从同一顶图的两个规范截取
    恢复两个短超幂。第二侧的源族与协调律是原生前提，不由有限幂一致性
    转移；两侧短图的同一性由截取唯一性证明。 -/
theoremₛ js_least_witness_active_two_sided_background_factor_l
    {ω κ ν L K K' J J' E α X X' R R' Yshift shift zero one A l
      Ftop TopSpace θ G c c' : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (wide : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J X R) (wide' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J' X' R')
    (shiftMap : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) shift X Yshift)
    (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) shift κ L TopSpace Ftop)
    (family : Em_source_d ω κ L X Ftop)
    (topCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X Ftop)
    (family' : Em_source_d ω κ L X' Ftop)
    (topCoherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X' Ftop)
    (active : Momega_active_predicate_d X E Ftop zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (oν : M.IsOrdinal ν)
    (κν : M.mem κ ν) (νL : M.mem ν L) (νl : M.mem ν l)
    (activeAt : ∃ r H, M.mem r X ∧ M.mem r E ∧ Rd_triple_d r l κ H ∧
      Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X shift H)
    (indexed : Je_seq_indexed_d E)
    (commonRank : ∃ V β, M.mem V X ∧ M.mem V X' ∧
      Vr_d X β V ∧ Vr_d X' β V ∧ M.IsLimitOrdinal β ∧ M.mem ν V)
    (successor : M.SuccessorOf θ ν)
    (comparison : Ep_limit_d Z ω κ L X R Ftop)
    (comparison' : Ep_limit_d Z ω κ L X' R' Ftop)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (cutG : Momega_support_cut_d ω ν Ftop G) :
    ∃ d j Y S B₀ d' j' Y' S' B₁,
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c d j ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν G c' d' j' ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S' ∧
      Rd_entry_d ν B₀ j ∧ Rd_entry_d ν B₁ j' ∧ B₀ = B₁ ∧
      (∀ x y, M.mem x ν → (Rd_entry_d x y j ↔ Rd_entry_d x y j')) ∧
      (∀ x y, M.mem x B₀ → M.mem y B₀ →
        (Rd_entry_d x y S ↔ Rd_entry_d x y S')) := by
  have below : M.MemberSubset ν L := oL.transitive ν νL
  have shortFamily' : Em_source_d ω κ ν X' G :=
    Momega_support_cut_d.source_family_l Z family' below cutG
  have shortCoherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ ν X' G :=
    js_least_witness_active_cut_coherence_l Z topCoherent' below cutG
  obtain_dep ⟨qg', cg', Cg', Vg', ⟨cert'⟩⟩ :=
    js_least_witness_active_canonical_ultrapower_l Z source' shortFamily' shortCoherent'
  obtain_dep ⟨d', j', ultra', newSource'⟩ :=
    js_least_witness_active_limit_it_ultra_l Z source' family' topCoherent' below cutG
      comparison' cert' hm'
  obtain_dep ⟨Y', S', hn', _⟩ := ultra'.target_mem_l Z
  obtain_dep ⟨B₁, _, image'⟩ :=
    (ultra'.elementary_l Z hm'.1 hn'.1).1.1.2.2 ν wide'.cardinal_mem
  obtain_dep ⟨d, j, Y, S, B₀, ultra, hn, image, sameImage, sameEdges, sameRelation⟩ :=
    js_least_witness_active_background_comparison_l Z oa lev source source' wide wide'
      shiftMap top family topCoherent active ne zeroX oneX oL oν κν νL νl
      activeAt indexed commonRank successor comparison hm cutG hm' hn' ultra' image'
  exact ⟨d, j, Y, S, B₀, d', j', Y', S', B₁, ultra, ultra', hn, hn',
    image, image', sameImage, sameEdges, sameRelation⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
