import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonProjectionLift
import YesMetaZFC.SetTheory.Collapse.RelationBounded


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_wc_iso_transport_bijection_l
    {C T N W Y F k : M.Domain}
    (hk : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C N)
    (rel : ∀ x y x' y',
      Rd_entry_d x x' k → Rd_entry_d y y' k →
        (Rd_entry_d x y T ↔ Rd_entry_d x' y' W))
    (collapse : Wc_iso_d C T Y F) :
    ∃ G, Wc_iso_d N W Y G ∧
      ∀ x x' y, Rd_entry_d x x' k → Rd_entry_d x y F →
        ∃ y', Rd_entry_d x' y' G ∧ y = y' := by
  obtainₛ inv, hinv, hinvRead := ⟪invₛ(k)⟫ via hk
  obtainₛ G, hG, hcomp := ⟪F ∘ inv⟫ via hinv.1.1, (fn0_function_l (ZF.modelsKP Z) collapse.function)
  have hGFn : Fn0_d N Y G := fn0_of_function_l (ZF.modelsKP Z) hG
  refine ⟨G, ⟨collapse.transitive, hGFn, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain_dep ⟨a, ha, hay⟩ := collapse.onto y hy
    obtain_dep ⟨n, hn, hank⟩ := hk.1.1.2.2 a ha
    exact ⟨n, hn, (hcomp n y).mpr ⟨hn, a, (hinvRead n a).mpr hank, hay⟩⟩
  · intro n hn n' hn' y hy hny hn'y
    obtain_dep ⟨_, a, hna, hay⟩ := (hcomp n y).mp hny
    obtain_dep ⟨_, a', hn'a', hay'⟩ := (hcomp n' y).mp hn'y
    have haC : M.mem a C := hinv.1.1.output_mem_of_pairMember hna
    have ha'C : M.mem a' C := hinv.1.1.output_mem_of_pairMember hn'a'
    have haa' : a = a' := collapse.injective a haC a' ha'C y hy hay hay'
    subst a'
    exact hinv.1.2 n n' a hna hn'a'
  · intro n hn n' hn' y hy y' hy' hny hn'y'
    obtain_dep ⟨_, a, hna, hay⟩ := (hcomp n y).mp hny
    obtain_dep ⟨_, a', hn'a', hay'⟩ := (hcomp n' y').mp hn'y'
    have hank : Rd_entry_d a n k := (hinvRead n a).mp hna
    have ha'n'k : Rd_entry_d a' n' k := (hinvRead n' a').mp hn'a'
    exact (rel a a' n n' hank ha'n'k).symm.trans
      (collapse.member a (hinv.1.1.output_mem_of_pairMember hna)
        a' (hinv.1.1.output_mem_of_pairMember hn'a')
        y hy y' hy' hay hay')
  · intro x x' y hxx' hxy
    refine ⟨y, (hcomp x' y).mpr ⟨hk.1.1.output_mem_of_pairMember hxx',
      x, (hinvRead x' x).mpr hxx', hxy⟩, rfl⟩

/-- Independently constructed transitive collapses agree as sets, and the
same relation-preserving bijection identifies all values of their graphs. -/
theoremₛ js_wc_iso_equal_under_bijection_l
    {C T N W Y Y' F G k : M.Domain}
    (hk : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C N)
    (rel : ∀ x y x' y',
      Rd_entry_d x x' k → Rd_entry_d y y' k →
        (Rd_entry_d x y T ↔ Rd_entry_d x' y' W))
    (left : Wc_iso_d C T Y F) (right : Wc_iso_d N W Y' G) :
    Y = Y' ∧ ∀ x x' y, Rd_entry_d x x' k →
      (Rd_entry_d x y F ↔ Rd_entry_d x' y G) := by
  obtain_dep ⟨G₀, transported, values⟩ := js_wc_iso_transport_bijection_l Z hk rel left
  have same := transported.unique_l Z right
  have sameGraph := transported.graph_unique_l Z right
  subst G₀
  refine ⟨same, ?_⟩
  intro x x' y edge
  constructor
  · intro h
    obtain_dep ⟨y', hy', eq⟩ := values x x' y edge h
    exact eq.symm ▸ hy'
  · intro h
    obtain_dep ⟨y₀, _, hx⟩ := left.function.2.1 x
      (hk.1.1.input_mem_of_pairMember edge)
    obtain_dep ⟨y', hy', eq⟩ := values x x' y₀ edge hx
    have ey := (fn0_function_l (ZF.modelsKP Z) right.function).1.2 x' y' y hy' h
    exact (eq.trans ey) ▸ hx

theoremₛ js_order_zero_singleton_projection_stage_collapse_l
    {ω μ K₀ X R L F U H G p C q N c d T W : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hU : FilterZF.Base_d (ℳ := M) μ U)
    (hV : FilterZF.Base_d (ℳ := M) data.D data.V)
    (push : Js_order_zero_singleton_pushforward_d μ data.D data.π U data.V)
    (stageH : Js_order_zero_stage_d Z μ U X R c H p C T)
    (ultra : Sf_ultra_d X μ U)
    (readG : ∀ h, M.mem h G ↔ M.mem h X ∧ Fn0_d data.D X h)
    (modelG : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) data.D X data.V R d G q N W) :
    ∃ k j Y F₀ E,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k H G ∧
      (∀ g h, M.PairMember (kp_pair_l (ZF.modelsKP Z)) g h k ↔ M.mem g H ∧ M.mem h G ∧
        (∀ s x, Rd_entry_d s x h ↔
          ∃ y, Rd_entry_d s y data.π ∧ Rd_entry_d y x g)) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j C N ∧ Rp_lift_d (kp_pair_l (ZF.modelsKP Z)) k p q j ∧
      (∀ B B' A A', M.PairMember (kp_pair_l (ZF.modelsKP Z)) B A j → M.PairMember (kp_pair_l (ZF.modelsKP Z)) B' A' j →
        (M.PairMember (kp_pair_l (ZF.modelsKP Z)) B B' T ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) A A' W)) ∧
      Wc_iso_d C T Y F₀ ∧ Wc_iso_d N W Y E ∧
      Wf_rel_d N W ∧ Wc_ext_d N W ∧
      (∀ B A y, Rd_entry_d B A j → Rd_entry_d B y F₀ →
        ∃ y', Rd_entry_d A y' E ∧ y = y') ∧
      (∀ x f, M.mem f H → Rs_const_d μ x f →
        ∃ h b d y,
          M.mem h G ∧ M.mem h X ∧ Fn0_d data.D X h ∧
          Rs_const_d data.D x h ∧
          M.mem b C ∧ M.mem d N ∧ M.mem y Y ∧
          Rd_entry_d f b p ∧ Rd_entry_d h d q ∧
          Rd_entry_d b d j ∧ Rd_entry_d b y F₀ ∧ Rd_entry_d d y E) := by
  have extensional :=
    js_order_zero_stage_extensional_l Z owner owner.cardinal_mem stageH ultra
  obtain_dep ⟨Y, F₀, collapse⟩ :=
    wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) stageH.wellFounded extensional
  obtain_dep ⟨k, j, hk, kread, hj, lift, relation⟩ :=
    js_order_zero_singleton_projection_quotient_bijection_l Z owner data hU hV push
      stageH.functions readG stageH.model modelG
  obtain_dep ⟨E, isoE, values⟩ :=
    js_wc_iso_transport_bijection_l Z hj
      (fun B B' A A' hBA hB'A' => relation B B' A A' hBA hB'A') collapse
  have wfE : Wf_rel_d N W := isoE.well_founded_l (ZF.modelsKP Z)
  have extE : Wc_ext_d N W := isoE.extensional_l Z.1
  refine ⟨k, j, Y, F₀, E, hk, kread, hj, lift, relation,
    collapse, isoE, wfE, extE, values, ?_⟩
  intro x f hfH hfconst
  obtain_dep ⟨h, hhG, hfh⟩ := hk.2.2 f hfH
  have hcomp := ((kread f h).mp hfh).2.2
  have hhXFn := (readG h).mp hhG
  have hhconst : Rs_const_d data.D x h := by
    intro s hs
    obtain_dep ⟨ξ, hξ, hsπ⟩ := data.projection.2.2 s hs
    exact (hcomp s x).mpr ⟨ξ, hsπ, hfconst ξ hξ⟩
  obtain_dep ⟨b, hbC, hfb⟩ := stageH.model.map.projection.2.2 f hfH
  obtain_dep ⟨d, hdN, hhd⟩ := modelG.map.projection.2.2 h hhG
  have hbd : Rd_entry_d b d j := lift f h b d hfh hfb hhd
  obtain_dep ⟨y, hyY, hby⟩ := collapse.function.2.1 b hbC
  obtain_dep ⟨y', hdy', hy⟩ := values b d y hbd hby
  subst y'
  exact ⟨h, b, d, y, hhG, hhXFn.1, hhXFn.2, hhconst,
    hbC, hdN, hyY, hfb, hhd, hbd, hby, hdy'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
