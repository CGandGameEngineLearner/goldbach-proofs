import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeSeedStage


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_order_zero_singleton_source_graph_coordinate_row_l
    {ω μ K X R L F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R μ L F)
    (hμL : M.mem μ L) :
    ∃ data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F,
      M.mem data.V X := by
  obtain_dep ⟨data⟩ :=
    js_order_zero_singleton_coordinate_data_exists_l Z owner.omega hμL family
  obtain_dep ⟨_, _, _, hF, _⟩ := loc
  obtain_dep ⟨code, pair, hcode⟩ := data.measure
  have hcodeX : M.mem code X := owner.transitive F hF code hcode
  exact ⟨data, (KPair_d.mem_l M pair owner.transitive hcodeX).2⟩

theoremₛ js_collapsing_selected_order_zero_native_source_graph_singleton_row_stage_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f S Y B₀ j k
      J O Z₀ A p₀ T V q D W Y₀ a n i e : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F₀ U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hP : M.mem P X) (power : Source_d X μ P) (lim : M.IsLimitOrdinal μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R μ L F)
    (hμL : M.mem μ L)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J O Z₀ A p₀ T V)
    (limit : Di_limit_d A p₀ T V q D W)
    (constants : Ep_constants_d X q i)
    (comp : It_comp_d i e j)
    (hn : M.mem n ω) (haJ : M.mem a J) (ha : Fn0_d n L a)
    (space : Ep_space_d μ n D)
    (collapse : Wc_graph_d D W e)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Y)
    (trans : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B₀ j)
    (native : Js_order_zero_native_step_d Z ω μ L X R F q D W e j a cert.p cert.C cert.T)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hL : M.MemberSubset L k) (hSY : M.MemberSubset S Y)
    (hF : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j μ L S F) :
    ∃ (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
      (b G p B S₁ Y₁ e₁ : M.Domain),
      M.mem data.V X ∧ Js_order_zero_stage_d Z μ U X R b G p B S₁ ∧
        Wc_iso_d B S₁ Y₁ e₁ := by
  obtain_dep ⟨data, hV⟩ :=
    js_order_zero_singleton_source_graph_coordinate_row_l Z owner family loc hμL
  obtain_dep ⟨b, G, p, B, S₁, Y₁, e₁, stage, iso⟩ :=
    js_collapsing_selected_order_zero_native_singleton_support_stage_common_seed_l Z
      selected owner hP power lim source family coherent actual data hV cert system limit
      constants comp hn haJ ha space collapse bij trans emb native crit hL hSY hF
  exact ⟨data, b, G, p, B, S₁, Y₁, e₁, hV, stage, iso⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
