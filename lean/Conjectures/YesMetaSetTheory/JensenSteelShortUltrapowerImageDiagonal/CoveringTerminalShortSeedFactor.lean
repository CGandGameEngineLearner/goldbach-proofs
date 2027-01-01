import Conjectures.YesMetaSetTheory.JensenSteelSupportRestrictionFactor.SupportFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SeedCollapse
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 原短限制的种子坍塌

原限制因子保持同一个支撑和同一个源函数。把它移到给定的两个传递坍塌上，
原种子覆盖保留的序数段。该段上的因子恒等式遂计算出短坍塌的实际种子值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_short_quotient_factor_l
    {ω ν K X R L F B F₀ H J O U A p T V q c C W
      J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (below : M.MemberSubset B L)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F₀ F H)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X R F J O U A p T V) (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    (short : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R F₀ J₀ O₀ U₀ A₀ p₀ T₀ V₀)
    (shortLimit : Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀) :
    ∃ g, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C₀ C ∧
      (∀ E D E' D', Rd_entry_d E E' g → Rd_entry_d D D' g →
        (Rd_entry_d E D W₀ ↔ Rd_entry_d E' D' W)) ∧
      ∀ a f E E', Ep_repr_d q₀ a f E → (Rd_entry_d E E' g ↔ Ep_repr_d q a f E') := by
  obtain_dep ⟨H', F', J', O', U', A', p', T', V', q', c', C', W', k,
    supports', restriction', family', system', limit', model', _, factor, reps⟩ :=
    ep_support_factor_l Z root family coherent below full limit model
  have sameH : H' = H := Z.1.eq_of_same_members H' H fun a =>
    (supports' a).trans (supports a).symm
  subst H'
  have sameF : F' = F₀ := Structure.IsRestrictionOf.eq Z.1 restriction' restriction
  subst F'
  obtain_dep ⟨_, rootModel⟩ := root.code
  obtain_dep ⟨h, hh, hRel, hRep⟩ := ep_inclusion_l Z rootModel rootModel (fun _ hx => hx)
    family' family' short shortLimit system' limit'
  obtainₛ g, hg, graph := ⟪k ∘ h⟫ via hh.1, factor.1.1
  have inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) g := by
    intro E D F' hEF hDF
    obtain_dep ⟨_, E', hEE, kEF⟩ := (graph E F').mp hEF
    obtain_dep ⟨_, D', hDD, kDF⟩ := (graph D F').mp hDF
    have same := factor.1.2 E' D' F' kEF kDF
    exact hh.2 E D E' hEE (same.symm ▸ hDD)
  have relation E D E' D' (hEE : Rd_entry_d E E' g) (hDD : Rd_entry_d D D' g) :
      Rd_entry_d E D W₀ ↔ Rd_entry_d E' D' W := by
    obtain_dep ⟨_, P, hEP, kPE⟩ := (graph E E').mp hEE
    obtain_dep ⟨_, Q, hDQ, kQD⟩ := (graph D D').mp hDD
    exact (hRel E D P Q hEP hDQ).trans
      (factor.relation_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega model' model kPE kQD)
  refine ⟨g, ⟨hg, inj⟩, relation, ?_⟩
  intro a f E E' repr
  constructor
  · intro hEE
    obtain_dep ⟨_, P, hEP, kPE⟩ := (graph E E').mp hEE
    exact (reps a f P E' ((hRep a f E P repr).mp hEP)).mp kPE
  · intro orig
    obtain_dep ⟨u, P₀, pair, hf, uE⟩ := repr
    have hE := (shortLimit.projection.bound_l uE).2
    have repr : Ep_repr_d q₀ a f E := ⟨u, P₀, pair, hf, uE⟩
    obtain_dep ⟨P, _, hEP⟩ := hh.1.2.2 E hE
    have kPE := (reps a f P E' ((hRep a f E P repr).mp hEP)).mpr orig
    exact (graph E E').mpr ⟨hE, P, hEP, kPE⟩

/-- 原短商与原首后继中的支撑代表经实际因子相容。若一个传递段的坐标全被保留，
    该段上每个种子的短坍塌值就是原序数。 -/
theoremₛ js_cover_short_seed_collapse_l
    {ω ν K X R L F B F₀ H J O U A p T V q c C W Y e
      J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ C₀ W₀ N e₀ δ : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R)
    (family : Em_source_d ω ν L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X F)
    (atoms : Ea_atoms_d ω ν L F) (normal : En_source_d ω ν L X F)
    (hν : M.TransitiveSet ν) (hL : M.TransitiveSet L) (hδ : M.TransitiveSet δ)
    (below : M.MemberSubset B L) (retained : M.MemberSubset δ B)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H) (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F₀ F H)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν L X R F J O U A p T V) (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W) (collapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (shortFamily : Em_source_d ω ν B X F₀)
    (short : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν B X R F₀ J₀ O₀ U₀ A₀ p₀ T₀ V₀)
    (shortLimit : Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀)
    (tr : M.TransitiveSet N) (shortCollapse : Wc_graph_d C₀ W₀ e₀)
    (shortBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e₀ C₀ N) :
    M.MemberSubset δ N ∧ ∀ x E, M.mem x δ → Ep_seed_d ν B q₀ x E → Rd_entry_d E x e₀ := by
  obtain_dep ⟨g, hg, rel, reps⟩ :=
    js_cover_short_quotient_factor_l Z root family coherent below supports restriction
      full limit model short shortLimit
  obtainₛ inv, invBij, invSpec := ⟪invₛ(e₀)⟫ via shortBij
  obtainₛ k, hk, kSpec := ⟪g ∘ inv⟫ via invBij.1.1, hg.1
  obtainₛ σ, hσ, spec := ⟪e ∘ k⟫ via hk, bij.1.1
  have graph y x : Rd_entry_d y x σ ↔
      M.mem y N ∧ ∃ E E', Rd_entry_d E y e₀ ∧ Rd_entry_d E E' g ∧ Rd_entry_d E' x e := by
    constructor
    · intro h
      obtain_dep ⟨hy, E', hyE, hE'x⟩ := (spec y x).mp h
      obtain_dep ⟨_, E, hyE₀, hEE⟩ := (kSpec y E').mp hyE
      exact ⟨hy, E, E', (invSpec y E).mp hyE₀, hEE, hE'x⟩
    · rintro ⟨hy, E, E', hEy, hEE, hE'x⟩
      exact (spec y x).mpr ⟨hy, E', (kSpec y E').mpr
        ⟨hy, E, (invSpec y E).mpr hEy, hEE⟩, hE'x⟩
  have inj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) σ := by
    intro y z x hy hz
    obtain_dep ⟨_, A₁, A₂, hy₀, hy₁, hy₂⟩ := (graph y x).mp hy
    obtain_dep ⟨_, B₁, B₂, hz₀, hz₁, hz₂⟩ := (graph z x).mp hz
    have same₂ := bij.1.2 A₂ B₂ x hy₂ hz₂
    have same₁ := hg.2 A₁ B₁ A₂ hy₁ (same₂.symm ▸ hz₁)
    exact shortBij.1.1.1.2 A₁ y z hy₀ (same₁.symm ▸ hz₀)
  have member y z x w (hyx : Rd_entry_d y x σ) (hzw : Rd_entry_d z w σ) :
      M.mem y z ↔ M.mem x w := by
    obtain_dep ⟨_, E, E', hy, hEE, hx⟩ := (graph y x).mp hyx
    obtain_dep ⟨_, D, D', hz, hDD, hw⟩ := (graph z w).mp hzw
    exact (shortCollapse.member_l (fn0_of_function_l (ZF.modelsKP Z) shortBij.1.1)
      shortBij.1.2 hy hz).symm.trans ((rel E D E' D' hEE hDD).trans
        (collapse.member_l (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.1.2 hx hw))
  have original := (ep_seed_collapse_l Z root hν hL family coherent atoms normal full limit
    collapse (fn0_of_function_l (ZF.modelsKP Z) bij.1.1)).2
  have lift x E (seed : Ep_seed_d ν B q₀ x E) :
      ∃ y, Rd_entry_d E y e₀ ∧ Rd_entry_d y x σ := by
    obtain_dep ⟨n, a, i, D, f, ha, hx, space, coord, rep⟩ := seed
    obtain_dep ⟨u, P, pair, hf, uE⟩ := rep
    have hE := (shortLimit.projection.bound_l uE).2
    have rep : Ep_repr_d q₀ a f E := ⟨u, P, pair, hf, uE⟩
    obtain_dep ⟨y, hy, hEy⟩ := shortBij.1.1.2.2 E hE
    obtain_dep ⟨E', _, hEE⟩ := hg.1.2.2 E hE
    have old : Ep_seed_d ν L q x E' :=
      ⟨n, a, i, D, f, ha.mono_target_l below, hx, space, coord, (reps a f E E' rep).mp hEE⟩
    exact ⟨y, hEy, (graph y x).mpr ⟨hy, E, E', hEy, hEE, original x E' old⟩⟩
  have cover x (hx : M.mem x δ) : ∃ y, Rd_entry_d y x σ := by
    obtain_dep ⟨E, _, seed⟩ := ep_seed_exists_l Z root shortFamily short shortLimit (retained x hx)
    exact (lift x E seed).imp fun _ h => h.2
  obtain_dep ⟨sub, fixed⟩ := mem_embedding_fixed_l Z tr ⟨hσ, inj⟩ member hδ cover
  refine ⟨sub, fun x E hx seed => ?_⟩
  obtain_dep ⟨y, hEy, hyx⟩ := lift x E seed
  exact inj y x x hyx (fixed x hx) ▸ hEy

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
