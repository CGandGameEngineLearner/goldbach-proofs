import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSelectedDerived


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_order_zero_measured_truncation_l
    {ω μ K X R U A f zero : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (ultra : Sf_ultra_d X μ U)
    (hU : M.mem U X) (hA : M.mem A U)
    (hfX : M.mem f X) (hf : Fn0_d μ X f)
    (hzero : ∀ z, ¬ M.mem z zero)
    (hbounded : ∀ ξ x, M.mem ξ A → Rd_entry_d ξ x f → M.mem x μ) :
    ∃ g, M.mem g X ∧ Fn0_d μ μ g ∧
      (∀ ξ, M.mem ξ μ → ∀ x, Rd_entry_d ξ x g ↔
        (M.mem ξ A ∧ Rd_entry_d ξ x f) ∨ (¬ M.mem ξ A ∧ x = zero)) ∧
      Rp_eq_d X U f g := by
  obtain_dep ⟨c, model⟩ := owner.code
  have hAX : M.mem A X := owner.transitive U hU A hA
  have hzeroω : M.mem zero ω := owner.omega.empty_mem_l Z.1 hzero
  have hzeroμ : M.mem zero μ := owner.below zero hzeroω
  have hzeroX : M.mem zero X := owner.transitive μ owner.cardinal_mem zero hzeroμ
  let ρ : Env M 3 :=
    ⟨Fin.cases f (Fin.cases A (fun _ => zero)), fun _ => μ⟩
  let φ : BinarySchema 3 := { code := closedₛ
    (.disj (.conj (.mem (.bound 1) (.bound 3))
        (rd_entry0_m (.bound 1) .newest (.bound 2)))
      (.conj (.neg (.mem (.bound 1) (.bound 3)))
        (Formula.extensionalEq .newest (.bound 4)))) }
  have δ : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .disj (.conj (.mem _ _) (rd_entry0_delta_l ..))
      (.conj (.neg (.mem _ _)) (.atom _ _ _))
  have sat ξ x : φ.denote ρ ξ x ↔
      (M.mem ξ A ∧ Rd_entry_d ξ x f) ∨ (¬ M.mem ξ A ∧ x = zero) := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have params : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hfX (Fin.cases hAX (fun _ => hzeroX))
  have total ξ (hξ : M.mem ξ μ) : ∃ x, M.mem x μ ∧ φ.denote ρ ξ x := by
    by_cases hξA : M.mem ξ A
    · obtain_dep ⟨x, _, hξx⟩ := hf.2.1 ξ hξ
      exact ⟨x, hbounded ξ x hξA hξx, (sat ξ x).mpr (Or.inl ⟨hξA, hξx⟩)⟩
    · exact ⟨zero, hzeroμ, (sat ξ zero).mpr (Or.inr ⟨hξA, rfl⟩)⟩
  obtain_dep ⟨g, hgX, hg, select⟩ := sc_uniform_source_l Z owner.omega owner.transitive
    model owner.theory φ δ ρ params owner.cardinal_mem owner.cardinal_mem total
  have read : ∀ ξ, M.mem ξ μ → ∀ x, Rd_entry_d ξ x g ↔
      (M.mem ξ A ∧ Rd_entry_d ξ x f) ∨ (¬ M.mem ξ A ∧ x = zero) := by
    intro ξ hξ x
    constructor
    · intro hξx
      exact (sat ξ x).mp (select ξ x hξx)
    · intro h
      obtain_dep ⟨y, _, hξy⟩ := hg.2.1 ξ hξ
      have hy := (sat ξ y).mp (select ξ y hξy)
      rcases h with ⟨hξA, hξxf⟩ | ⟨hξA, hxzero⟩
      · rcases hy with ⟨_, hξyf⟩ | ⟨hn, _⟩
        · have hyx : y = x :=
            (fn0_function_l (ZF.modelsKP Z) hf).1.2 ξ y x hξyf hξxf
          exact hyx ▸ hξy
        · exact (hn hξA).elim
      · rcases hy with ⟨hξA', _⟩ | ⟨_, hyzero⟩
        · exact (hξA hξA').elim
        · exact (hyzero.trans hxzero.symm) ▸ hξy
  refine ⟨g, hgX, hg, read, ?_⟩
  refine ⟨A, hA, fun ξ hξ => ?_⟩
  have hξμ := ultra.base.bounds A hA ξ hξ
  obtain_dep ⟨x, _, hξx⟩ := hf.2.1 ξ hξμ
  exact ⟨x, (hf.bound_l hξx).2, hξx,
    (read ξ hξμ x).mpr (Or.inl ⟨hξ, hξx⟩)⟩

theoremₛ js_order_zero_selected_seed_coordinate_l
    {ω μ K X R U Y j : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j) :
    ∃ c μ', M.mem c cert.C ∧
      Js_order_zero_constant_at_d μ cert.p μ c ∧
      Rd_entry_d c μ' cert.F ∧ Rd_entry_d μ μ' j := by
  obtain_dep ⟨fμ, hfμ⟩ :=
    js_order_zero_const_exists_l Z owner owner.cardinal_mem owner.cardinal_mem
  have hfμG : M.mem fμ.graph cert.G :=
    (cert.stage.functions fμ.graph).mpr ⟨fμ.member, fμ.function⟩
  obtain_dep ⟨c, hc, hfc⟩ := cert.stage.model.map.projection.2.2 fμ.graph hfμG
  have hrow : Js_order_zero_constant_at_d μ cert.p μ c := ⟨fμ.graph, hfc, hfμ⟩
  obtain_dep ⟨μ', _hμ'Y, hcμ'⟩ := cert.collapse_function.2.1 c hc
  exact ⟨c, μ', hc, hrow, hcμ',
    (realizer μ μ').mpr ⟨owner.cardinal_mem, c, hrow, hcμ'⟩⟩

theoremₛ js_order_zero_selected_seed_row_l
    {μ X U Y j μ' : M.Domain}
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hjμ : Rd_entry_d μ μ' j) :
    ∃ c, M.mem c cert.C ∧
      Js_order_zero_constant_at_d μ cert.p μ c ∧
      Rd_entry_d c μ' cert.F := by
  obtain_dep ⟨_hμX, c, hrow, hcμ'⟩ := (realizer μ μ').mp hjμ
  exact ⟨c, (cert.collapse_function.bound_l hcμ').1, hrow, hcμ'⟩

theoremₛ js_order_zero_measured_bound_l
    {ω μ K X R U Y μ' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    {c b y : M.Domain}
    (hcμ : Js_order_zero_constant_at_d μ cert.p μ c)
    (hcμ' : Rd_entry_d c μ' cert.F)
    (hb : M.mem b cert.C) (hby : Rd_entry_d b y cert.F)
    (hy : M.mem y μ') :
    ∃ A f₀, M.mem A U ∧ M.mem f₀ X ∧ Fn0_d μ X f₀ ∧
      Rd_entry_d f₀ b cert.p ∧
      ∀ ξ x, M.mem ξ A → Rd_entry_d ξ x f₀ → M.mem x μ := by
  have ext := js_order_zero_stage_extensional_l Z owner owner.cardinal_mem
    cert.stage cert.ultra
  have inj : ∀ a b z, Rd_entry_d a z cert.F → Rd_entry_d b z cert.F → a = b := by
    intro a b z ha hb
    exact wc_value_injective_l (ZF.modelsKP Z) (ZF.separates_l Z) cert.stage.wellFounded ext
      (cert.collapse_function.bound_l ha).1 (cert.collapse_function.bound_l hb).1
      ⟨cert.F, cert.graph, ha⟩ ⟨cert.F, cert.graph, hb⟩
  have hbc : Rd_entry_d b c cert.T :=
    (cert.graph.member_l cert.collapse_function inj hby hcμ').mpr hy
  obtain_dep ⟨f₀, hf₀b⟩ := (cert.stage.model.map.range b).mp hb
  have hf₀G := cert.stage.model.map.projection.input_mem_of_pairMember hf₀b
  obtain_dep ⟨hf₀X, hf₀⟩ := (cert.stage.functions f₀).mp hf₀G
  let rep : Js_order_zero_rep_m X μ := ⟨f₀, hf₀X, hf₀⟩
  obtain_dep ⟨fμ, hfμc, hfμconst⟩ := hcμ
  have hfμG := cert.stage.model.map.projection.input_mem_of_pairMember hfμc
  obtain_dep ⟨hfμX, hfμfn⟩ := (cert.stage.functions fμ).mp hfμG
  let constRep : Js_order_zero_rep_m X μ := ⟨fμ, hfμX, hfμfn⟩
  have hmem : Js_order_zero_mem_d X μ U rep constRep :=
    (cert.stage.entry_mem_l Z (f := rep) (g := constRep) hf₀b hfμc).mp hbc
  obtain_dep ⟨A, hAU, point⟩ := hmem
  refine ⟨A, f₀, hAU, hf₀X, hf₀, hf₀b, ?_⟩
  intro ξ x hξ hξx
  have hξμ := cert.ultra.base.bounds A hAU ξ hξ
  obtain_dep ⟨u, v, hξu, hξv, huv⟩ := point ξ hξ
  have hvμ : v = μ :=
    (fn0_function_l (ZF.modelsKP Z) hfμfn).1.2 ξ v μ hξv (hfμconst ξ hξμ)
  have hux : u = x := (fn0_function_l (ZF.modelsKP Z) hf₀).1.2 ξ u x hξu hξx
  exact hux ▸ (hvμ ▸ huv)

theoremₛ js_order_zero_measured_coordinate_l
    {ω μ K X R U Y j μ' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hU : M.mem U X)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hjμ : Rd_entry_d μ μ' j)
    {b y : M.Domain}
    (hb : M.mem b cert.C) (hby : Rd_entry_d b y cert.F)
    (hy : M.mem y μ') :
    ∃ A zero f₀ g,
      M.mem A U ∧ M.mem zero μ ∧ (∀ z, ¬ M.mem z zero) ∧
      M.mem f₀ X ∧ Fn0_d μ X f₀ ∧ Rd_entry_d f₀ b cert.p ∧
      M.mem g X ∧ Fn0_d μ μ g ∧
      (∀ ξ, M.mem ξ μ → ∀ x, Rd_entry_d ξ x g ↔
        (M.mem ξ A ∧ Rd_entry_d ξ x f₀) ∨ (¬ M.mem ξ A ∧ x = zero)) ∧
      Rp_eq_d X U f₀ g ∧ Rd_entry_d g b cert.p ∧ Rd_entry_d b y cert.F := by
  obtain_dep ⟨c, _hc, hcμ, hcμ'⟩ :=
    js_order_zero_selected_seed_row_l Z cert realizer hjμ
  obtain_dep ⟨A, f₀, hAU, hf₀X, hf₀, hf₀b, hbound⟩ :=
    js_order_zero_measured_bound_l Z owner cert hcμ hcμ' hb hby hy
  obtain_dep ⟨zero, hzero, hzeroω⟩ := owner.omega.1.1
  have hzeroμ : M.mem zero μ := owner.below zero hzeroω
  obtain_dep ⟨g, hgX, hg, read, heq⟩ :=
    js_order_zero_measured_truncation_l Z owner cert.ultra hU hAU hf₀X hf₀ hzero hbound
  have hgFnX : Fn0_d μ X g := hg.mono_target_l (owner.transitive μ owner.cardinal_mem)
  have hgG : M.mem g cert.G := (cert.stage.functions g).mpr ⟨hgX, hgFnX⟩
  obtain_dep ⟨b', hb', hgb'⟩ := cert.stage.model.map.projection.2.2 g hgG
  have hb'b : b' = b :=
    ((rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 cert.ultra.base cert.stage.model.map hf₀b hgb').mpr heq).symm
  have hgb : Rd_entry_d g b cert.p := hb'b ▸ hgb'
  exact ⟨A, zero, f₀, g, hAU, hzeroμ, hzero, hf₀X, hf₀, hf₀b,
    hgX, hg, read, heq, hgb, hby⟩

theoremₛ js_order_zero_measured_coordinate_of_target_l
    {ω μ K X R U Y j μ' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hU : M.mem U X)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (onto : ∀ y, M.mem y Y → ∃ b, M.mem b cert.C ∧ Rd_entry_d b y cert.F)
    (hjμ : Rd_entry_d μ μ' j)
    {y : M.Domain} (hy : M.mem y μ') :
    ∃ A zero f₀ g b,
      M.mem b cert.C ∧ Rd_entry_d b y cert.F ∧
      M.mem A U ∧ M.mem zero μ ∧ (∀ z, ¬ M.mem z zero) ∧
      M.mem f₀ X ∧ Fn0_d μ X f₀ ∧ Rd_entry_d f₀ b cert.p ∧
      M.mem g X ∧ Fn0_d μ μ g ∧
      (∀ ξ, M.mem ξ μ → ∀ x, Rd_entry_d ξ x g ↔
        (M.mem ξ A ∧ Rd_entry_d ξ x f₀) ∨ (¬ M.mem ξ A ∧ x = zero)) ∧
      Rp_eq_d X U f₀ g ∧ Rd_entry_d g b cert.p := by
  obtain_dep ⟨c, _hc, _hcμ, hcμ'⟩ :=
    js_order_zero_selected_seed_row_l Z cert realizer hjμ
  have hμ'Y : M.mem μ' Y := (cert.collapse_function.bound_l hcμ').2
  have hyY : M.mem y Y := cert.transitive μ' hμ'Y y hy
  obtain_dep ⟨b, hb, hby⟩ := onto y hyY
  obtain_dep ⟨A, zero, f₀, g, hAU, hzeroμ, hzero, hf₀X, hf₀, hf₀b,
    hgX, hg, read, heq, hgb, _⟩ :=
    js_order_zero_measured_coordinate_l Z owner hU cert realizer hjμ hb hby hy
  exact ⟨A, zero, f₀, g, b, hb, hby, hAU, hzeroμ, hzero, hf₀X, hf₀, hf₀b,
    hgX, hg, read, heq, hgb⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
