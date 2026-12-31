import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeProjectionRepresentative


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The representative map assembled inside the model induces an isomorphism
of the actual reduced powers for the measure and its singleton component. -/
theoremₛ js_order_zero_singleton_projection_quotient_bijection_l
    {ω μ K₀ X R L F U H G p C q N c d T W : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hU : FilterZF.Base_d (ℳ := M) μ U)
    (hV : FilterZF.Base_d (ℳ := M) data.D data.V)
    (push : Js_order_zero_singleton_pushforward_d μ data.D data.π U data.V)
    (readH : ∀ g, M.mem g H ↔ M.mem g X ∧ Fn0_d μ X g)
    (readG : ∀ h, M.mem h G ↔ M.mem h X ∧ Fn0_d data.D X h)
    (modelH : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) μ X U R c H p C T)
    (modelG : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) data.D X data.V R d G q N W) :
    ∃ k j, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k H G ∧
      (∀ g h, M.PairMember (kp_pair_l (ZF.modelsKP Z)) g h k ↔ M.mem g H ∧ M.mem h G ∧
        (∀ s x, Rd_entry_d s x h ↔
          ∃ y, Rd_entry_d s y data.π ∧ Rd_entry_d y x g)) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j C N ∧ Rp_lift_d (kp_pair_l (ZF.modelsKP Z)) k p q j ∧
      (∀ B B' A A', M.PairMember (kp_pair_l (ZF.modelsKP Z)) B A j → M.PairMember (kp_pair_l (ZF.modelsKP Z)) B' A' j →
        (M.PairMember (kp_pair_l (ZF.modelsKP Z)) B B' T ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) A A' W)) := by
  let D := data.D
  let π := data.π
  have projection : Fn0_d D μ π := fn0_of_function_l (ZF.modelsKP Z) data.projection
  have separation := js_order_zero_singleton_source_separation_from_coordinates_l Z
    owner owner.cardinal_mem data
  have readComp {g h : M.Domain} (gf : Fn0_d μ X g) (hf : Fn0_d D X h) :
      (∀ s, M.mem s D → ∀ x, M.mem x X →
        (Rd_entry_d s x h ↔ ∃ y, M.mem y μ ∧ Rd_entry_d s y π ∧ Rd_entry_d y x g)) ↔
      (∀ s x, Rd_entry_d s x h ↔ ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g) := by
    constructor
    · intro restricted s x
      constructor
      · intro hsx
        have bounds := hf.bound_l hsx
        obtain_dep ⟨y, _, hsy, hyx⟩ := (restricted s bounds.1 x bounds.2).mp hsx
        exact ⟨y, hsy, hyx⟩
      · rintro ⟨y, hsy, hyx⟩
        have bounds := projection.bound_l hsy
        exact (restricted s bounds.1 x (gf.bound_l hyx).2).mpr ⟨y, bounds.2, hsy, hyx⟩
    · intro full s hs x hx
      exact (full s x).trans ⟨fun ⟨y, hsy, hyx⟩ => ⟨y, (projection.bound_l hsy).2, hsy, hyx⟩,
        fun ⟨y, _, hsy, hyx⟩ => ⟨y, hsy, hyx⟩⟩
  obtainₛ k, hk, read := ⟪g ∈ H ↦ h ∈ G | h ∈ G ∧
    (∀ s ∈ D, ∀ x ∈ X, rd_entry0_sat_l(s, x, h) ↔
      ∃ y ∈ μ, rd_entry0_sat_l(s, y, π) ∧ rd_entry0_sat_l(y, x, g))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro g hgH
    obtain ⟨hgX, hg⟩ := (readH g).mp hgH
    obtain_dep ⟨h, hh, comp⟩ := js_order_zero_singleton_precompose_function_l Z data.projection hg
    have hhX := separation.precompose_mem g h hgX hg hh comp
    exact ⟨h, (readG h).mpr ⟨hhX, hh⟩, (readComp hg hh).mpr comp⟩
  case unique =>
    intro g hgH h h' hh hh'
    have gf := ((readH g).mp hgH).2
    have hf := ((readG h).mp hh.1).2
    have hf' := ((readG h').mp hh'.1).2
    exact js_order_zero_singleton_precompose_unique_l Z data.projection gf hf hf'
      ((readComp gf hf).mp hh.2) ((readComp gf hf').mp hh'.2)
  have kread g h : M.PairMember (kp_pair_l (ZF.modelsKP Z)) g h k ↔ M.mem g H ∧ M.mem h G ∧
      (∀ s x, Rd_entry_d s x h ↔ ∃ y, Rd_entry_d s y π ∧ Rd_entry_d y x g) := by
    refine (read g h).trans ?_
    constructor
    · rintro ⟨hg, hh, comp⟩
      exact ⟨hg, hh, (readComp ((readH g).mp hg).2 ((readG h).mp hh).2).mp comp⟩
    · rintro ⟨hg, hh, comp⟩
      exact ⟨hg, hh, (readComp ((readH g).mp hg).2 ((readG h).mp hh).2).mpr comp⟩
  have atoms g g' h h' (gh : M.PairMember (kp_pair_l (ZF.modelsKP Z)) g h k) (gh' : M.PairMember (kp_pair_l (ZF.modelsKP Z)) g' h' k) :
      (Rp_eq_d X U g g' ↔ Rp_eq_d X data.V h h') ∧
      (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R g g' ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X data.V R h h') := by
    have comp := ((kread g h).mp gh).2.2
    have comp' := ((kread g' h').mp gh').2.2
    exact ⟨js_order_zero_singleton_eq_transport_l Z data.projection push
        hU.bounds hV.bounds data.projection_injective comp comp',
      js_order_zero_singleton_rel_transport_l Z data.projection push
        hU.bounds hV.bounds data.projection_injective comp comp'⟩
  obtain_dep ⟨j, hj, lift⟩ := rp_lift_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hU hV modelH.map modelG.map hk
    (fun g g' h h' gh gh' => (atoms g g' h h' gh gh').1)
  have onto A (hAN : M.mem A N) : ∃ B, M.mem B C ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) B A j := by
    obtain_dep ⟨h, hhq⟩ := (modelG.map.range A).mp hAN
    have hhG := ((modelG.map.classes h A).mp hhq).1
    obtain ⟨hhX, hh⟩ := (readG h).mp hhG
    obtain_dep ⟨g, hgX, hg, comp⟩ := js_order_zero_singleton_projection_descent_l Z owner data hhX hh
    have hgH := (readH g).mpr ⟨hgX, hg⟩
    obtain_dep ⟨B, hBC, hgp⟩ := modelH.map.projection.2.2 g hgH
    exact ⟨B, hBC, lift g h B A ((kread g h).mpr ⟨hgH, hhG, comp⟩) hgp hhq⟩
  refine ⟨k, j, hk, kread, ⟨hj, onto⟩, lift, ?_⟩
  intro B B' A A' hBA hB'A'
  obtain_dep ⟨g, hgp⟩ := (modelH.map.range B).mp (hj.1.input_mem_of_pairMember hBA)
  obtain_dep ⟨g', hg'p⟩ := (modelH.map.range B').mp (hj.1.input_mem_of_pairMember hB'A')
  obtain_dep ⟨h, _, hgh⟩ := hk.2.2 g (modelH.map.projection.input_mem_of_pairMember hgp)
  obtain_dep ⟨h', _, hg'h'⟩ := hk.2.2 g' (modelH.map.projection.input_mem_of_pairMember hg'p)
  obtain_dep ⟨A₀, _, hhq⟩ := modelG.map.projection.2.2 h (hk.output_mem_of_pairMember hgh)
  obtain_dep ⟨A₁, _, hh'q⟩ := modelG.map.projection.2.2 h' (hk.output_mem_of_pairMember hg'h')
  have hEq := hj.1.1.2 B A₀ A (lift g h B A₀ hgh hgp hhq) hBA
  have hEq' := hj.1.1.2 B' A₁ A' (lift g' h' B' A₁ hg'h' hg'p hh'q) hB'A'
  subst A₀
  subst A₁
  exact (modelH.relation g g' B B' hgp hg'p).trans
    ((atoms g g' h h' hgh hg'h').2.trans (modelG.relation h h' A A' hhq hh'q).symm)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
