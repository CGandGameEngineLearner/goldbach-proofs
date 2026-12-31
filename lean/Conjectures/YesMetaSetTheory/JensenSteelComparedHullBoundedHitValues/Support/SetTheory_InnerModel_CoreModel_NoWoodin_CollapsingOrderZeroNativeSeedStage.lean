import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeSelectedRealizer
import YesMetaZFC.Model.SetTheory.Source.Field


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_order_zero_source_order_zero_complements_l
    {ω μ K X R : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) :
    ∀ A, M.mem A X → M.MemberSubset A μ →
      ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ M.mem x μ ∧ ¬ M.mem x A := by
  obtain_dep ⟨code, source⟩ := owner.code
  obtain_dep ⟨P, hP, field⟩ :=
    sc_source_field_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive source owner.theory owner.cardinal_mem
  intro A hAX hAμ
  obtain_dep ⟨B, hBP, hB⟩ := field.diff A ((hP A).mpr ⟨hAX, hAμ⟩)
  exact ⟨B, ((hP B).mp hBP).1, hB⟩

/-- Discharge the selected realizer and source complement obligations from the
native graph, then feed the resulting derived measure to the common singleton
seed consumer. -/
theoremₛ js_collapsing_selected_order_zero_native_singleton_support_stage_common_seed_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f S Y B₀ j k
      J O Z₀ A p₀ T V q D W Y₀ a n i e : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F₀ U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hP : M.mem P X) (power : Source_d X μ P) (lim : M.IsLimitOrdinal μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hV : M.mem data.V X)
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
    ∃ b G p B S₁ Y₁ e₁,
      Js_order_zero_stage_d Z μ U X R b G p B S₁ ∧ Wc_iso_d B S₁ Y₁ e₁ := by
  have normal : Js_phalanx_normal_measure_d X μ U := by
    obtain_dep ⟨_, _, _, _, _, h, _⟩ := selected
    exact h
  have hU : M.mem U X := normal.2.1
  obtain_dep ⟨cert', _, realizer⟩ :=
    js_order_zero_selected_native_realizer_l Z owner cert family system limit constants comp
      hn haJ ha space collapse bij trans emb native
  have derived := js_order_zero_selected_derived_filter_l Z owner cert' hU emb realizer
  have hcompX := js_order_zero_source_order_zero_complements_l Z owner
  exact js_collapsing_selected_order_zero_singleton_support_stage_common_seed_l Z
    selected owner hP power lim source family coherent actual data hV
    trans emb crit hL hSY hF derived hcompX

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
