import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSelectedDerived
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import YesMetaZFC.SetTheory.Collapse.RelationIso


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_order_zero_native_step_d
    (ω μ L X R F q D W e j a p C T : M.Domain) : Type u where
  k : M.Domain
  bijection : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C D
  relation : ∀ x y x' y',
    Rd_entry_d x x' k → Rd_entry_d y y' k →
      (Rd_entry_d x y T ↔ Rd_entry_d x' y' W)
  representative : ∀ f b, Rd_entry_d f b p →
    ∃ h H, M.mem h X ∧ Fn0_d D X h ∧
      (∀ ξ x, M.mem ξ μ → Rd_entry_d ξ x f →
        ∀ s, M.mem s D → Rd_entry_d s x h) ∧
      Ep_repr_d q a h H ∧ Rd_entry_d b H k

include Z in
theoremₛ js_order_zero_wc_entry_value_unique_l
    {C T a y z : M.Domain}
    (hw : Wf_rel_d C T)
    (hy : Wc_value_d C T a y)
    (hz : Wc_value_d C T a z) : y = z := by
  have hy₀ : Wc_value_d C T a y := hy
  obtain_dep ⟨F, graphF, haF⟩ := hy
  have ha : M.mem a C := (graphF.2 a y haF).1
  let ρ : Env M 2 := (⟨fun _ => C, fun _ => C⟩ : Env M 1).push T
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.forallE
    (.imp (wc_value_m (.bound 4) (.bound 3) (.bound 2) .newest)
      (.imp (wc_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1))
        (Formula.extensionalEq .newest (.bound 1))))) }
  have sat a : φ.denote ρ a ↔ ∀ y z,
      Wc_value_d C T a y → Wc_value_d C T a z → y = z := by
    simp only [φ, schema_eval, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      wc_value_sat_l (ZF.modelsKP Z).1, Formula.satisfies_extensionalEq_iff_eq (ZF.modelsKP Z).1]
    constructor
    · intro h y z hy hz
      apply h z y
      · change Wc_value_d C T a y
        exact hy
      · change Wc_value_d C T a z
        exact hz
    · intro h value value_1 hnew hold
      change Wc_value_d C T a value_1 at hnew
      change Wc_value_d C T a value at hold
      change value_1 = value
      exact h value_1 value hnew hold
  have all : φ.denote ρ a :=
    wf_rel_ind_sep_l (ZF.separates_l Z) hw φ ρ (fun a ha ih => by
      apply (sat a).mpr
      intro y z hvalY hvalZ
      apply Z.1.eq_of_same_members y z
      intro v
      constructor
      · intro hvy
        obtain_dep ⟨b, hb, hba, hvalV⟩ :=
          (wc_value_equation_l (ZF.modelsKP Z).1 (ZF.separates_l Z) hw hvalY v).mp hvy
        obtain_dep ⟨w, hval⟩ := wc_value_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) hw hb
        obtain_dep ⟨H, graphH, hbH⟩ := hval
        have eq : v = w := (sat b).mp (ih b hb hba) v w
          hvalV ⟨H, graphH, hbH⟩
        have hwz : M.mem w z :=
          (wc_value_equation_l (ZF.modelsKP Z).1 (ZF.separates_l Z) hw hvalZ w).mpr
            ⟨b, hb, hba, ⟨H, graphH, hbH⟩⟩
        exact eq ▸ hwz
      · intro hvz
        obtain_dep ⟨b, hb, hba, hvalV⟩ :=
          (wc_value_equation_l (ZF.modelsKP Z).1 (ZF.separates_l Z) hw hvalZ v).mp hvz
        obtain_dep ⟨w, hval⟩ := wc_value_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) hw hb
        obtain_dep ⟨H, graphH, hbH⟩ := hval
        have eq : v = w := (sat b).mp (ih b hb hba) v w
          hvalV ⟨H, graphH, hbH⟩
        have hwy : M.mem w y :=
          (wc_value_equation_l (ZF.modelsKP Z).1 (ZF.separates_l Z) hw hvalY w).mpr
            ⟨b, hb, hba, ⟨H, graphH, hbH⟩⟩
        exact eq ▸ hwy) a ha
  exact (sat a).mp all y z hy₀ hz

theoremₛ js_order_zero_wc_graph_comp_l
    {C T D W Y k e F : M.Domain}
    (hk : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C D)
    (he : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Y)
    (trans : M.TransitiveSet Y)
    (hF : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (hcomp : ∀ x y, Rd_entry_d x y F ↔ M.mem x C ∧
      ∃ x', Rd_entry_d x x' k ∧ Rd_entry_d x' y e)
    (graph : Wc_graph_d D W e)
    (rel : ∀ x y x' y', Rd_entry_d x x' k → Rd_entry_d y y' k →
      (Rd_entry_d x y T ↔ Rd_entry_d x' y' W)) :
    Wc_graph_d C T F := by
  refine ⟨hF.1, fun x y hxy => ?_⟩
  obtain_dep ⟨hxC, x', hxx', hx'y⟩ := (hcomp x y).mp hxy
  have hyY : M.mem y Y := he.1.1.output_mem_of_pairMember hx'y
  refine ⟨hxC, ?_, ?_⟩
  · intro v hvC hvx
    obtain_dep ⟨d, hdD, hdvPM⟩ := hk.1.1.2.2 v hvC
    have hdv : Rd_entry_d v d k := by
      obtain_dep ⟨p, hpk, hpm⟩ := hdvPM
      exact ⟨p, hpk, hpm⟩
    have hdx' : Rd_entry_d d x' W := (rel v x d x' hdv hxx').mp hvx
    have hstep := graph.2 x' y hx'y
    obtain_dep ⟨yv, hyv⟩ := hstep.2.1 d hdD hdx'
    exact ⟨yv, (hcomp v yv).mpr ⟨hvC, d, hdv, hyv⟩⟩
  · intro v
    constructor
    · intro hvy
      have hvY : M.mem v Y := trans y hyY v hvy
      obtain_dep ⟨d, hdD, hdvPM⟩ := he.2 v hvY
      have hdv : Rd_entry_d d v e := by
        obtain_dep ⟨p, hpk, hpm⟩ := hdvPM
        exact ⟨p, hpk, hpm⟩
      have hdx' : Rd_entry_d d x' W :=
        (Wc_graph_d.member_l graph (fn0_of_function_l (ZF.modelsKP Z) he.1.1) he.1.2 hdv hx'y).mpr hvy
      obtain_dep ⟨a, haC, hadPM⟩ := hk.2 d hdD
      have had : Rd_entry_d a d k := by
        obtain_dep ⟨p, hpk, hpm⟩ := hadPM
        exact ⟨p, hpk, hpm⟩
      have hax : Rd_entry_d a x T := (rel a x d x' had hxx').mpr hdx'
      exact ⟨a, haC, hax, (hcomp a v).mpr ⟨haC, d, had, hdv⟩⟩
    · rintro ⟨a, haC, hax, hav⟩
      obtain_dep ⟨_, d, had, hdv⟩ := (hcomp a v).mp hav
      have hdx' : Rd_entry_d d x' W := (rel a x d x' had hxx').mp hax
      exact (Wc_graph_d.member_l graph (fn0_of_function_l (ZF.modelsKP Z) he.1.1) he.1.2 hdv hx'y).mp hdx'

noncomputable def js_order_zero_native_certificate_l
    {μ U X Y₀ Y F : M.Domain}
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y₀)
    (trans : M.TransitiveSet Y)
    (fn : Fn0_d cert.C Y F)
    (graph : Wc_graph_d cert.C cert.T F) :
    Js_order_zero_selected_ultrapower_d Z μ U X Y := by
  have haC : M.mem cert.a cert.C := (cert.collapse_function.bound_l cert.identity_value).1
  have hvalue : Rd_entry_d cert.a μ F := by
    obtain_dep ⟨y, hy, hay⟩ := fn.2.1 cert.a haC
    have yμ : y = μ := js_order_zero_wc_entry_value_unique_l Z cert.stage.wellFounded
      ⟨F, graph, hay⟩ ⟨cert.F, cert.graph, cert.identity_value⟩
    exact yμ ▸ hay
  exact ⟨cert.E, cert.c, cert.G, cert.p, cert.C, cert.T, cert.stage, cert.ultra,
    cert.id, cert.identity, cert.a, F, cert.ida, trans, fn, graph, hvalue⟩

theoremₛ js_order_zero_selected_native_realizer_l
    {ω μ K L X R F J O Z₀ A p T V q D W Y₀ Y B₀ j a n i e U : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y₀)
    (family : Em_source_d ω μ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J O Z₀ A p T V)
    (limit : Di_limit_d A p T V q D W)
    (constants : Ep_constants_d X q i)
    (comp : It_comp_d i e j)
    (hn : M.mem n ω) (haJ : M.mem a J) (ha : Fn0_d n L a)
    (space : Ep_space_d μ n D)
    (collapse : Wc_graph_d D W e)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Y)
    (trans : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B₀ j)
    (native : Js_order_zero_native_step_d Z ω μ L X R F q D W e j a cert.p cert.C cert.T) :
    ∃ cert' : Js_order_zero_selected_ultrapower_d Z μ U X Y,
      cert'.p = cert.p ∧
        Js_order_zero_selected_realizer_d μ X cert'.p cert'.F Y j := by
  have hjFrom : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, hj⟩ := emb
    exact hj.1.1
  obtainₛ F, hF, hcomp := ⟪e ∘ native.k⟫ via native.bijection.1.1, bij.1.1
  have hFn : Fn0_d cert.C Y F := fn0_of_function_l (ZF.modelsKP Z) hF
  have graphF : Wc_graph_d cert.C cert.T F :=
    js_order_zero_wc_graph_comp_l Z native.bijection bij trans hF.1 hcomp collapse native.relation
  let cert' := js_order_zero_native_certificate_l Z cert trans hFn graphF
  have constantNode (x b : M.Domain) (hx : M.mem x X)
      (hb : Js_order_zero_constant_at_d μ cert.p x b) :
      ∃ H h, Rd_entry_d b H native.k ∧ Ep_repr_d q a h H ∧
        M.mem h X ∧ Fn0_d D X h ∧ Rs_const_d D x h ∧
        ∀ y, Rd_entry_d H y e ↔ Rd_entry_d x y j := by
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
    have image (y : M.Domain) (hxy : Rd_entry_d x y j) :
        ∃ g H', M.mem g X ∧ Fn0_d D X g ∧ Rs_const_d D x g ∧
          Ep_repr_d q a g H' ∧ Rd_entry_d H' y e := by
      obtain_dep ⟨g, hgX, hgFn, hgconst, hvalue⟩ :=
        ep_value_constant_l Z owner family system limit constants comp hn haJ ha space hx hxy
      obtain_dep ⟨H', hrep', hH'y⟩ := hvalue
      exact ⟨g, H', hgX, hgFn, hgconst, hrep', hH'y⟩
    have same (g : M.Domain) (hgFn : Fn0_d D X g) (hgconst : Rs_const_d D x g) : h = g := by
      refine hhFn.ext_l Z.1 hgFn fun s hs => ?_
      exact ⟨x, hhconst s hs, hgconst s hs⟩
    have nodeEq (g H' : M.Domain) (hgFn : Fn0_d D X g)
        (hgconst : Rs_const_d D x g) (hrep' : Ep_repr_d q a g H') : H = H' := by
      have hg : h = g := same g hgFn hgconst
      subst g
      exact ep_repr_constant_l Z owner family system limit hhFn hgFn hhconst hgconst hrep hrep'
    obtain_dep ⟨y₀, _, hxy₀⟩ := hjFrom.2.2 x hx
    obtain_dep ⟨g₀, H₀, _, hg₀Fn, hg₀const, hrep₀, hH₀y₀⟩ := image y₀ hxy₀
    have hHH₀ : H = H₀ := nodeEq g₀ H₀ hg₀Fn hg₀const hrep₀
    refine ⟨H, h, hbH, hrep, hhX, hhFn, hhconst, ?_⟩
    intro y
    constructor
    · intro hHy
      have hy : y = y₀ :=
        bij.1.1.1.2 H y y₀ hHy (hHH₀ ▸ hH₀y₀)
      exact hy ▸ hxy₀
    · intro hxy
      obtain_dep ⟨g, H', _, hgFn, hgconst, hrep', hH'y⟩ := image y hxy
      have hHH' : H = H' := nodeEq g H' hgFn hgconst hrep'
      exact hHH' ▸ hH'y
  refine ⟨cert', rfl, ?_⟩
  change Js_order_zero_selected_realizer_d μ X cert.p F Y j
  intro x z
  constructor
  · intro hxz
    have hxX : M.mem x X := hjFrom.input_mem_of_pairMember hxz
    obtain ⟨constant, hconstant⟩ := js_order_zero_const_exists_l Z owner owner.cardinal_mem hxX
    obtain_dep ⟨b, hb, hcb⟩ := cert.stage.model.map.projection.2.2 constant.graph
      ((cert.stage.functions constant.graph).mpr ⟨constant.member, constant.function⟩)
    have hbconst : Js_order_zero_constant_at_d μ cert.p x b :=
      ⟨constant.graph, hcb, hconstant⟩
    obtain_dep ⟨H, h, hbH, hrep, hhX, hhFn, hhconst, hiff⟩ :=
      constantNode x b hxX hbconst
    have hHz : Rd_entry_d H z e := (hiff z).mpr hxz
    exact ⟨hxX, b, hbconst,
      (hcomp b z).mpr ⟨hb, H, hbH, hHz⟩⟩
  · rintro ⟨hxX, b, hbconst, hbz⟩
    obtain_dep ⟨H, h, hbH, hrep, hhX, hhFn, hhconst, hiff⟩ :=
      constantNode x b hxX hbconst
    obtain_dep ⟨_, H', hbH', hH'z⟩ := (hcomp b z).mp hbz
    have hH'H : H' = H :=
      native.bijection.1.1.1.2 b H' H hbH' hbH
    exact (hiff z).mp (hH'H ▸ hH'z)

theoremₛ js_collapsing_selected_order_zero_native_derived_filter_l
    {ω ν δ X R rows row μ F₀ F U K L J O Z₀ A p T V q D W Y₀ Y B₀ j a n i e : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F₀ U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y₀)
    (family : Em_source_d ω μ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J O Z₀ A p T V)
    (limit : Di_limit_d A p T V q D W)
    (constants : Ep_constants_d X q i)
    (comp : It_comp_d i e j)
    (hn : M.mem n ω) (haJ : M.mem a J) (ha : Fn0_d n L a)
    (space : Ep_space_d μ n D)
    (collapse : Wc_graph_d D W e)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Y)
    (trans : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B₀ j)
    (native : Js_order_zero_native_step_d Z ω μ L X R F q D W e j a cert.p cert.C cert.T) :
    Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) j μ μ U := by
  obtain_dep ⟨_, _, _, _, _, normal, _⟩ := selected
  have hU : M.mem U X := normal.2.1
  obtain_dep ⟨cert', _, realizer⟩ :=
    js_order_zero_selected_native_realizer_l Z owner cert family system limit constants comp
      hn haJ ha space collapse bij trans emb native
  exact js_order_zero_selected_derived_filter_l Z owner cert' hU emb realizer

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
