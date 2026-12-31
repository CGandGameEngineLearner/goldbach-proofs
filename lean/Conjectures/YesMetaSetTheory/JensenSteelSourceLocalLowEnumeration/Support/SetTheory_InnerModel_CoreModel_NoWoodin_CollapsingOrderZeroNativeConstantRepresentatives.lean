import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeSelectedRealizer


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_order_zero_native_constant_representative_l
    {ω μ K U X Y₀ L R F q D W e j a x b n : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y₀)
    (native : Js_order_zero_native_step_d Z ω μ L X R F q D W e j a cert.p cert.C cert.T)
    (hn : M.mem n ω) (space : Ep_space_d μ n D)
    (hb : Js_order_zero_constant_at_d μ cert.p x b) :
    ∃ h H, M.mem D X ∧ M.mem h X ∧ Fn0_d D X h ∧ Rs_const_d D x h ∧
      Ep_repr_d q a h H ∧ Rd_entry_d b H native.k ∧ M.mem H D := by
  have hDX : M.mem D X := owner.space_mem_l Z hn space
  obtain_dep ⟨f, hfb, hf⟩ := hb
  obtain_dep ⟨_, hfFn⟩ := (cert.stage.functions f).mp
    (cert.stage.model.map.projection.input_mem_of_pairMember hfb)
  obtain_dep ⟨h, H, hhX, hhFn, pull, hrep, hbH⟩ :=
    native.representative f b hfb
  have hhconst : Rs_const_d D x h := by
    obtain_dep ⟨ξ, hξ⟩ := cert.ultra.proper μ cert.ultra.base.top
    have hξμ : M.mem ξ μ := cert.ultra.base.bounds μ cert.ultra.base.top ξ hξ
    obtain_dep ⟨x₀, _, hξx₀⟩ := hfFn.2.1 ξ hξμ
    have hx₀ : x₀ = x :=
      (fn0_function_l (ZF.modelsKP Z) hfFn).1.2 ξ x₀ x hξx₀ (hf ξ hξμ)
    intro s hs
    exact pull ξ x hξμ (hx₀ ▸ hξx₀) s hs
  have hHD : M.mem H D := native.bijection.1.1.output_mem_of_pairMember hbH
  exact ⟨h, H, hDX, hhX, hhFn, hhconst, hrep, hbH, hHD⟩

theoremₛ js_order_zero_native_constant_value_l
    {ω μ K L X R F J O Z₀ A p T V q D W Y₀ Y B₀ j a n i e U x b : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y₀)
    (family : Em_source_d ω μ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J O Z₀ A p T V)
    (limit : Di_limit_d A p T V q D W)
    (constants : Ep_constants_d X q i)
    (comp : It_comp_d i e j)
    (hn : M.mem n ω) (space : Ep_space_d μ n D)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B₀ j)
    (native : Js_order_zero_native_step_d Z ω μ L X R F q D W e j a cert.p cert.C cert.T)
    (hx : M.mem x X)
    (hb : Js_order_zero_constant_at_d μ cert.p x b) :
    ∃ H h, Rd_entry_d b H native.k ∧ Ep_repr_d q a h H ∧
      M.mem h X ∧ Fn0_d D X h ∧ Rs_const_d D x h ∧ M.mem H D ∧
      ∀ y, Rd_entry_d H y e ↔ Rd_entry_d x y j := by
  obtain_dep ⟨h, H, _, hhX, hhFn, hhconst, hrep, hbH, hHD⟩ :=
    js_order_zero_native_constant_representative_l Z owner cert native hn space hb
  have hjFrom : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, hj⟩ := emb
    exact hj.1.1
  have nodeOfProjection (E : M.Domain) (hxE : Rd_entry_d x E i) : E = H := by
    obtain_dep ⟨u, a', B', f', D', _, sf, fc', hfB, pair, huE⟩ := constants x E hxE
    have hf'Fn : Fn0_d D' X f' := sf.function_l owner.transitive
    have hrep' : Ep_repr_d q a' f' E := ⟨u, B', pair, hfB, huE⟩
    exact ep_repr_constant_l Z owner family system limit hf'Fn hhFn fc' hhconst hrep' hrep
  refine ⟨H, h, hbH, hrep, hhX, hhFn, hhconst, hHD, ?_⟩
  intro y
  constructor
  · intro hHy
    obtain_dep ⟨y₀, _, hxy₀⟩ := hjFrom.2.2 x hx
    obtain_dep ⟨H₁, hxH₁, _⟩ := (comp.2 x y₀).mp hxy₀
    have hxH : Rd_entry_d x H i := (nodeOfProjection H₁ hxH₁) ▸ hxH₁
    exact (comp.2 x y).mpr ⟨H, hxH, hHy⟩
  · intro hxy
    obtain_dep ⟨H', hxH', hH'y⟩ := (comp.2 x y).mp hxy
    exact (nodeOfProjection H' hxH') ▸ hH'y

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
