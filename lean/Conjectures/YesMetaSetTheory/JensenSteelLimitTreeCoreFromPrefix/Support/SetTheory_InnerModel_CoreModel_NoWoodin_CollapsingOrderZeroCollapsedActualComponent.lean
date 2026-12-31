import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroActualQuotientCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_it_ultra_component_limit_constant_l
    {ω μ K L X R F c d f a n D V G : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (index : Ei_d ω L a) (hn : M.mem n ω) (support : Fn0_d n L a)
    (space : Ep_space_d μ n D) (measure : Rd_entry_d a V F)
    (readG : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d D X g) :
    ∃ b p B S b₀ C₀ W₀ q ℓ Y₀ e i,
      Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X V R b G p B S ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ C₀ W₀ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b₀ B C₀ ℓ ∧
      (∀ A E, Rd_entry_d A E ℓ ↔ M.mem A B ∧
        ∃ u, KPair_d M u a A ∧ Rd_entry_d u E q) ∧
      (∀ A h, M.mem A B → Rd_entry_d h A p →
        ∃ H, Rd_entry_d A H ℓ ∧ Ep_repr_d q a h H) ∧
      Wc_iso_d C₀ W₀ Y₀ e ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c b₀ X C₀ i ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y₀ f ∧
      It_comp_d i e f ∧
      ∀ x y, M.mem x X → Rd_entry_d x y f →
        ∃ h H A, M.mem h X ∧ Fn0_d D X h ∧ Rs_const_d D x h ∧
          M.mem A B ∧ Rd_entry_d h A p ∧ Rd_entry_d A H ℓ ∧
          Ep_repr_d q a h H ∧ Rd_entry_d H y e ∧
          ∀ z, Rd_entry_d H z e ↔ Rd_entry_d x z f := by
  obtain_dep ⟨X', R', Y₀, S₀, J, O, Z₀, A, p₀, T₀, V₀, q, b₀, C₀, W₀,
    i, e, mx, my, system, limit, model, collapse, bij, _, mapI, constants, mapJ, comp⟩ := actual
  obtain_dep ⟨sameSource, sameRelation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx.1 source.1
  subst X'
  subst R'
  obtain_dep ⟨Q, codes⟩ := system.codes
  obtain_dep ⟨b, _, hb⟩ := codes.2.1 a ((system.indices a).mpr index)
  obtain_dep ⟨m, D', V', G', p, B, S, _, hm, hD', hV', hG', component⟩ :=
    system.components a b hb
  have sameArity := hm.domain_eq_l Z.1 support
  subst m
  have sameSpace := Z.1.eq_of_same_members D' D (fun s => (hD' s).trans (space s).symm)
  subst D'
  have sameMeasure := family.function a V' V hV' measure
  subst V'
  have sameG := Z.1.eq_of_same_members G' G (fun g => (hG' g).trans (readG g).symm)
  subst G'
  have elementary := system.toEp_graph_d.elementary_l Z owner family coherent
  obtain_dep ⟨ℓ, hℓ, ℓread⟩ :=
    ep_stage_embedding_l Z owner.omega system.toEg_graph_d system.diagram
      limit elementary model hb component.code
  obtain_dep ⟨_, _, _, _, _, ext⟩ :=
    ep_constant_l Z owner family system limit model elementary
  have transY : M.TransitiveSet Y₀ := by
    intro y hy z hz
    obtain_dep ⟨A, _, hAy⟩ := bij.2 y hy
    obtain_dep ⟨P, _, _, hPz⟩ := ((collapse.2 A y hAy).2.2 z).mp hz
    exact bij.1.1.output_mem_of_pairMember hPz
  have wf := wf_of_collapse_l Z (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) collapse
  have range (y : M.Domain) : M.mem y Y₀ ↔ ∃ A, M.mem A C₀ ∧ Rd_entry_d A y e := by
    constructor
    · intro hy
      obtain_dep ⟨A, hA, hAy⟩ := bij.2 y hy
      exact ⟨A, hA, hAy⟩
    · rintro ⟨A, _, hAy⟩
      exact bij.1.1.output_mem_of_pairMember hAy
  have isoLimit : Wc_iso_d C₀ W₀ Y₀ e :=
    js_wc_graph_iso_l Z wf ext transY (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) collapse range
  have limitLeg : ∀ B₀ h, M.mem B₀ B → Rd_entry_d h B₀ p →
      ∃ H, Rd_entry_d B₀ H ℓ ∧ Ep_repr_d q a h H := by
    intro B₀ h hB₀ hh
    obtain_dep ⟨u, hu⟩ := (kp_pair_l (ZF.modelsKP Z)).total a B₀
    have huA : M.mem u A :=
      (system.nodes u).mpr ⟨a, B₀, hu, b, B, S, hb, component.code.1, hB₀⟩
    obtain_dep ⟨H, _, huH⟩ := limit.projection.2.1 u huA
    refine ⟨H, (ℓread B₀ H).mpr ⟨hB₀, u, hu, huH⟩, ?_⟩
    exact ⟨u, B₀, hu,
      component.map.representative_l (kp_pair_l (ZF.modelsKP Z)) (family.at_l Z.1 measure support space).base hh, huH⟩
  have constantValue : ∀ x y, M.mem x X → Rd_entry_d x y f →
      ∃ h H A, M.mem h X ∧ Fn0_d D X h ∧ Rs_const_d D x h ∧
        M.mem A B ∧ Rd_entry_d h A p ∧ Rd_entry_d A H ℓ ∧
        Ep_repr_d q a h H ∧ Rd_entry_d H y e ∧
        ∀ z, Rd_entry_d H z e ↔ Rd_entry_d x z f := by
    intro x y hx hxy
    have haJ : M.mem a J := (system.indices a).mpr index
    obtain_dep ⟨h, hhX, hhFn, hhconst, hvalue⟩ :=
      ep_value_constant_l Z owner family system limit constants comp
        hn haJ support space hx hxy
    obtain_dep ⟨H, hrep, hHy⟩ := hvalue
    have hhG : M.mem h G := (readG h).mpr ⟨hhX, hhFn⟩
    obtain_dep ⟨A, hAB, hhA⟩ := component.map.projection.2.2 h hhG
    obtain_dep ⟨H', hAH', hrep'⟩ := limitLeg A h hAB hhA
    have hH'H : H' = H :=
      ep_repr_constant_l Z owner family system limit hhFn hhFn hhconst hhconst hrep' hrep
    subst H'
    have nodeOfProjection (E : M.Domain) (hxE : Rd_entry_d x E i) : E = H := by
      obtain_dep ⟨u, a', B', f', D', _, sf, fc', hfB, pair, huE⟩ := constants x E hxE
      have hf'Fn : Fn0_d D' X f' := sf.function_l owner.transitive
      have hrepNode : Ep_repr_d q a' f' E := ⟨u, B', pair, hfB, huE⟩
      exact ep_repr_constant_l Z owner family system limit hf'Fn hhFn fc' hhconst hrepNode hrep
    refine ⟨h, H, A, hhX, hhFn, hhconst, hAB, hhA, hAH', hrep, hHy, ?_⟩
    intro z
    constructor
    · intro hHz
      obtain_dep ⟨H₁, hxH₁, _⟩ := (comp.2 x y).mp hxy
      have hxH : Rd_entry_d x H i := (nodeOfProjection H₁ hxH₁) ▸ hxH₁
      exact (comp.2 x z).mpr ⟨H, hxH, hHz⟩
    · intro hxz
      obtain_dep ⟨H', hxH', hH'z⟩ := (comp.2 x z).mp hxz
      exact (nodeOfProjection H' hxH') ▸ hH'z
  exact ⟨b, p, B, S, b₀, C₀, W₀, q, ℓ, Y₀, e, i,
    component, model, hℓ, ℓread, limitLeg, isoLimit, mapI, mapJ, comp, constantValue⟩

theoremₛ js_order_zero_collapsed_actual_component_constant_image_l
    {ω μ K₀ X R L F U H G p C T c₀ c d f : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hU : FilterZF.Base_d (ℳ := M) μ U)
    (hV : FilterZF.Base_d (ℳ := M) data.D data.V)
    (push : Js_order_zero_singleton_pushforward_d μ data.D data.π U data.V)
    (stageH : Js_order_zero_stage_d Z μ U X R c₀ H p C T)
    (ultra : Sf_ultra_d X μ U)
    (readG : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d data.D X g)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (x b : M.Domain) (hx : M.mem x X)
    (hb : Js_order_zero_constant_at_d μ p x b) :
    ∃ j Y F₀ E b₁ p₁ B S b₀ C₀ W₀ q ℓ Y₀ e i h a₀ H y y₀,
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j C B ∧
      (∀ B₁ B₂ A₁ A₂, M.PairMember (kp_pair_l (ZF.modelsKP Z)) B₁ A₁ j → M.PairMember (kp_pair_l (ZF.modelsKP Z)) B₂ A₂ j →
        (M.PairMember (kp_pair_l (ZF.modelsKP Z)) B₁ B₂ T ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) A₁ A₂ S)) ∧
      Wc_iso_d C T Y F₀ ∧ Wc_iso_d B S Y E ∧
      Rp_model_d (kp_pair_l (ZF.modelsKP Z)) data.D X data.V R b₁ G p₁ B S ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) b₀ C₀ W₀ ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b₁ b₀ B C₀ ℓ ∧
      (∀ A E₀, Rd_entry_d A E₀ ℓ ↔ M.mem A B ∧
        ∃ u, KPair_d M u data.a A ∧ Rd_entry_d u E₀ q) ∧
      Wc_iso_d C₀ W₀ Y₀ e ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c b₀ X C₀ i ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y₀ f ∧
      It_comp_d i e f ∧
      M.mem h X ∧ M.mem h G ∧ Fn0_d data.D X h ∧ Rs_const_d data.D x h ∧
      Ep_repr_d q data.a h H ∧
      M.mem b C ∧ M.mem a₀ B ∧ M.mem H C₀ ∧
      M.mem y Y ∧ M.mem y₀ Y₀ ∧
      Rd_entry_d b a₀ j ∧ Rd_entry_d a₀ H ℓ ∧
      Rd_entry_d a₀ y E ∧ Rd_entry_d H y₀ e ∧
      (∀ z, Rd_entry_d H z e ↔ Rd_entry_d x z f) := by
  obtain_dep ⟨b₁, p₁, B, S, b₀, C₀, W₀, q, ℓ, Y₀, e, i,
    component, modelLimit, hℓ, ℓread, limitLeg, isoLimit, mapI, mapJ, comp, constantValue⟩ :=
    js_it_ultra_component_limit_constant_l Z owner source family coherent actual
      data.index data.one_mem data.support data.space data.measure readG
  obtain_dep ⟨_, j, Y, F₀, E, _, _, hj, _, relation, isoLeft, isoRight, _, _, _, constValues⟩ :=
    js_order_zero_singleton_projection_stage_collapse_l Z owner data hU hV push
      stageH ultra readG component
  obtain_dep ⟨f₀, hfb, hfconst⟩ := hb
  have hfH : M.mem f₀ H := stageH.model.map.projection.input_mem_of_pairMember hfb
  obtain_dep ⟨h₁, b', a₀, y, hhG, hhX, hhFn, hhconst, hbC, hdB, hyY, hfb', hhd, hbd, _, hdy⟩ :=
    constValues x f₀ hfH hfconst
  have hb'b : b' = b := stageH.model.map.projection.1.2 f₀ b' b hfb' hfb
  subst b'
  obtain_dep ⟨y₀, _, hxy₀⟩ := mapJ.1.1.2.2 x hx
  obtain_dep ⟨h₂, H, d₂, hh₂X, hh₂Fn, hh₂const, hd₂B, hh₂d₂, hd₂H, hrep, hHy₀, hiff⟩ :=
    constantValue x y₀ hx hxy₀
  have hEq : h₁ = h₂ := hhFn.ext_l Z.1 hh₂Fn fun s hs =>
    ⟨x, hhconst s hs, hh₂const s hs⟩
  subst h₁
  have hd₂d : d₂ = a₀ := component.map.projection.1.2 h₂ d₂ a₀ hh₂d₂ hhd
  subst d₂
  have hHC : M.mem H C₀ := hℓ.1.1.output_mem_of_pairMember hd₂H
  have hy₀Y : M.mem y₀ Y₀ := (isoLimit.function.bound_l hHy₀).2
  exact ⟨j, Y, F₀, E, b₁, p₁, B, S, b₀, C₀, W₀, q, ℓ, Y₀, e, i, h₂, a₀, H, y, y₀,
    hj, relation, isoLeft, isoRight, component, modelLimit, hℓ, ℓread, isoLimit,
    mapI, mapJ, comp, hh₂X, hhG, hh₂Fn, hh₂const, hrep,
    hbC, hdB, hHC, hyY, hy₀Y, hbd, hd₂H, hdy, hHy₀, hiff⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
