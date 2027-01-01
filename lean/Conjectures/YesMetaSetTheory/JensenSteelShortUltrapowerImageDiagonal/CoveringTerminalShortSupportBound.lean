import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortSeedFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RankAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraSupport
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply

/-! # 同一个短常值箭头上的覆盖段界

长支撑保留覆盖基数本身。原种子识别给出它在实际短坍塌中的坐标值，
再与同一个短常值箭头的临界点像作分量比较。全支撑时用超幂唯一性
识别原常值箭头与短常值箭头，并读取原支撑界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 长支撑中保留了 `μ`，其短坍塌种子是严格小于实际临界点像的同一个序数。 -/
theoremₛ js_cover_short_long_support_bound_l
    {ω ν K X R μ L F c d j B F₀ H θ parameterSupport b N S₀ j₀ ν' : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (original : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν L F c d j)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (atoms : Ea_atoms_d ω ν L F) (normal : En_source_d ω ν L X F)
    (oν : M.IsOrdinal ν) (oL : M.IsOrdinal L) (oμ : M.IsOrdinal μ) (hμL : M.mem μ L)
    (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x parameterSupport))
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F₀ F H)
    (shortFamily : Em_source_d ω ν B X F₀)
    (short : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν B F₀ c b j₀) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N S₀)
    (image : Rd_entry_d ν ν' j₀) : M.MemberSubset μ ν' := by
  have below : M.MemberSubset B L := fun x hx => ((cut x).mp hx).1
  have inside (x : M.Domain) (hx : M.mem x θ) : M.mem x L := by
    rcases (succ x).mp hx with xμ | eq
    · exact oL.transitive μ hμL x xμ
    · exact (Z.1.eq_of_same_members x μ eq).symm ▸ hμL
  have retained : M.MemberSubset θ B := fun x hx =>
    (cut x).mpr ⟨inside x hx, Or.inl hx⟩
  obtain_dep ⟨θ', oθ', succ'⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oμ
  have oθ : M.IsOrdinal θ := (Structure.SuccessorOf.eq Z.1 succ' succ) ▸ oθ'
  have tr := short.transitive_l Z target.1
  obtain_dep ⟨X', R', Y, S, J', O', U', A', p', T', V', q, b', C, W, i, e,
    mx, _, full, originalLimit, model, originalCollapse, originalBij, _, _, _, _, _⟩ := original
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx.1 rootModel.1
  subst X' R'
  obtain_dep ⟨X', R', N', S', J, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, i₀, e₀,
    mx', mn', system, limit, _, collapse, bij, _, _, constants, arrow, comp⟩ := short
  obtain ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx'.1 rootModel.1
  obtain ⟨sameN, sameS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mn'.1 target.1
  subst X' R' N' S'
  have fixed := (js_cover_short_seed_collapse_l Z root family coherent atoms normal
    oν.transitive oL.transitive oθ.transitive below retained supports restriction
    full originalLimit model originalCollapse originalBij shortFamily system limit tr collapse bij).2
  have μB := retained μ succ.predecessor_mem
  obtain_dep ⟨E, _, n, a, k, D, f, ha, hk, space, coord, repr⟩ :=
    ep_seed_exists_l Z root shortFamily system limit μB
  have μValue := fixed μ E succ.predecessor_mem ⟨n, a, k, D, f, ha, hk, space, coord, repr⟩
  have haJ := repr.index_l Z system limit
  obtain_dep ⟨m, hm, ha', _⟩ := (system.indices a).mp haJ
  have eq := ha'.domain_eq_l Z.1 ha
  subst m
  obtain_dep ⟨g, _, hg, constant, P, reprG, Pν⟩ :=
    ep_value_constant_l Z root shortFamily system limit constants comp hm haJ ha space root.cardinal_mem image
  have edge : Rd_entry_d E P W₀ :=
    ep_repr_bound_mem_l Z root shortFamily system limit hg constant reprG root.cardinal_mem hm ha space coord.1 repr
  have μν' := (collapse.member_l (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.1.2 μValue Pν).mp edge
  exact (arrow.ordinal_l Z root.omega root.transitive tr rootModel target image oν).transitive μ μν'

/-- 保留全支撑时，两条实际常值箭头一致，因而对同一个像得到原支撑界。 -/
theoremₛ js_cover_short_full_support_read_l
    {ω ν K X R μ L F c d j Y S B F₀ b j₀ N S₀ ν' : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (first : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N S₀)
    (original : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν L F c d j)
    (short : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω ν B F₀ c b j₀)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (atoms : Ea_atoms_d ω ν L F) (normal : En_source_d ω ν L X F)
    (oν : M.IsOrdinal ν) (oL : M.IsOrdinal L)
    (allSupports : ¬ M.mem μ L → B = L ∧ F₀ = F) (hμL : ¬ M.mem μ L)
    (image : Rd_entry_d ν ν' j₀) : Rd_entry_d ν ν' j ∧ M.MemberSubset L ν' := by
  obtain ⟨sameB, sameF⟩ := allSupports hμL
  subst B F₀
  have same : j = j₀ :=
    (it_ultra_unique_l Z root family rootModel first target original short).2.2
  have originalImage : Rd_entry_d ν ν' j := same.symm ▸ image
  exact ⟨originalImage, It_ultra_d.support_l Z root family coherent atoms normal oν oL
    rootModel first original originalImage⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
