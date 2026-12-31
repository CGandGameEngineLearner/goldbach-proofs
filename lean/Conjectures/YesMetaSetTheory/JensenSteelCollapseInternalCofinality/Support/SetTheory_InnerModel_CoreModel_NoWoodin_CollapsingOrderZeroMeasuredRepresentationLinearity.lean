import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredTargetTuple


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_order_zero_measured_common_extension_l
    {ω μ K X R μ' U p F C n a γ zero : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U p F C n a γ zero)
    {k : M.Domain} (hkX : M.mem k X) (hk : Fn0_d data.common X k) :
    ∃ f, M.mem f X ∧ Fn0_d μ X f ∧ Rp_eq_d X U f k ∧
      ∀ ξ, M.mem ξ μ → ∀ x, Rd_entry_d ξ x f ↔
        (M.mem ξ data.common ∧ Rd_entry_d ξ x k) ∨
        (¬ M.mem ξ data.common ∧ x = zero) := by
  obtain_dep ⟨c, code⟩ := owner.code
  obtain_dep ⟨D, hDX, rangeD⟩ :=
    sc_range_source_l Z owner.omega owner.transitive code owner.theory hkX
  have hkD : Fn0_d data.common D k :=
    hk.retarget_l fun i x hix => (rangeD x).mpr ⟨i, hix⟩
  have hzeroX : M.mem zero X :=
    owner.transitive μ owner.cardinal_mem zero data.zero_mem
  obtain_dep ⟨P, hP, hPair⟩ :=
    (owner.algebra_l (ZF.modelsKP Z)).pair zero zero hzeroX hzeroX
  obtain_dep ⟨Q, hQ, hQPair⟩ :=
    (owner.algebra_l (ZF.modelsKP Z)).pair D P hDX hP
  obtain_dep ⟨B, hB, hUnion⟩ := (owner.algebra_l (ZF.modelsKP Z)).union Q hQ
  have hDsubB : M.MemberSubset D B :=
    fun x hx => (hUnion x).mpr ⟨D, (hQPair D).mpr (Or.inl rfl), hx⟩
  have hPsubB : M.MemberSubset P B :=
    fun x hx => (hUnion x).mpr ⟨P, (hQPair P).mpr (Or.inr rfl), hx⟩
  have hzeroB : M.mem zero B :=
    hPsubB zero ((hPair zero).mpr (Or.inl rfl))
  have hkB : Fn0_d data.common B k := hkD.mono_target_l hDsubB

  let ρ : Env M 3 :=
    ⟨Fin.cases k (Fin.cases data.common (fun _ => zero)), fun _ => data.common⟩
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
      (M.mem ξ data.common ∧ Rd_entry_d ξ x k) ∨
        (¬ M.mem ξ data.common ∧ x = zero) := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have params : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hkX (Fin.cases data.common_mem (fun _ => hzeroX))
  have total ξ (hξ : M.mem ξ μ) : ∃ x, M.mem x B ∧ φ.denote ρ ξ x := by
    by_cases hξc : M.mem ξ data.common
    · obtain_dep ⟨x, _, hξxk⟩ := hk.2.1 ξ hξc
      exact ⟨x, (hkB.bound_l hξxk).2,
        (sat ξ x).mpr (Or.inl ⟨hξc, hξxk⟩)⟩
    · exact ⟨zero, hzeroB, (sat ξ zero).mpr (Or.inr ⟨hξc, rfl⟩)⟩
  obtain_dep ⟨f, hfX, hfB, select⟩ :=
    sc_uniform_source_l Z owner.omega owner.transitive code owner.theory
      φ δ ρ params owner.cardinal_mem hB total
  have read : ∀ ξ, M.mem ξ μ → ∀ x, Rd_entry_d ξ x f ↔
      (M.mem ξ data.common ∧ Rd_entry_d ξ x k) ∨
        (¬ M.mem ξ data.common ∧ x = zero) := by
    intro ξ hξ x
    constructor
    · intro hξxf
      exact (sat ξ x).mp (select ξ x hξxf)
    · intro h
      obtain_dep ⟨y, _, hξy⟩ := hfB.2.1 ξ hξ
      have hy := (sat ξ y).mp (select ξ y hξy)
      rcases h with ⟨hξc, hξxk⟩ | ⟨hξc, hxzero⟩
      · rcases hy with ⟨_, hξyk⟩ | ⟨hn, _⟩
        · have hyx : y = x :=
            (fn0_function_l (ZF.modelsKP Z) hk).1.2 ξ y x hξyk hξxk
          exact hyx ▸ hξy
        · exact (hn hξc).elim
      · rcases hy with ⟨hξc', _⟩ | ⟨_, hyzero⟩
        · exact (hξc hξc').elim
        · exact (hyzero.trans hxzero.symm) ▸ hξy
  have hf : Fn0_d μ X f := hfB.mono_target_l (owner.transitive B hB)
  refine ⟨f, hfX, hf, ?_, read⟩
  refine ⟨data.common, data.common_ultra, ?_⟩
  intro ξ hξ
  obtain_dep ⟨x, _, hξxk⟩ := hk.2.1 ξ hξ
  have hξμ := ((data.common_read ξ).mp hξ).1
  exact ⟨x, owner.transitive B hB x (hkB.bound_l hξxk).2,
    (read ξ hξμ x).mpr (Or.inl ⟨hξ, hξxk⟩), hξxk⟩

theoremₛ js_order_zero_measured_original_composition_l
    {ω μ K X R n E h : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hn : M.mem n ω)
    (target : Ep_space_d μ n E)
    {μ' U p F C a γ zero : M.Domain}
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U p F C n a γ zero)
    (hhX : M.mem h X) (hh : Fn0_d E X h)
    {r k : M.Domain}
    (hrX : M.mem r X) (hr : Fn0_d data.common E r)
    (hrread : ∀ s u, Rd_entry_d s u r ↔ M.mem s data.common ∧
      Js_order_zero_coordinate_tuple_d n data.range μ E data.restricted s u)
    (hcomp : Cp0_d data.common E X r h k) :
    ∃ C₀ r₀ k₀, M.mem C₀ X ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C₀ data.originals ∧
      M.mem r₀ X ∧ Fn0_d data.common E r₀ ∧
      (∀ s u, Rd_entry_d s u r₀ ↔ M.mem s data.common ∧
        Js_order_zero_coordinate_tuple_d n C₀ μ E data.originals s u) ∧
      M.mem k₀ X ∧ Fn0_d data.common X k₀ ∧
      Cp0_d data.common E X r₀ h k₀ ∧ r = r₀ ∧ k = k₀ := by
  obtain_dep ⟨c, code⟩ := source.code
  obtain_dep ⟨C₀, hC₀X, rangeC₀⟩ :=
    sc_range_source_l Z source.omega source.transitive code source.theory
      data.originals_mem
  have readsOriginal (s u : M.Domain) : Rd_entry_d s u r ↔ M.mem s data.common ∧
      Js_order_zero_coordinate_tuple_d n C₀ μ E data.originals s u := by
    rw [hrread]
    apply and_congr_right
    intro hs
    refine and_congr_right (fun _ => ?_)
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    obtain_dep ⟨g, hgRange, hig⟩ := data.restricted_fn.2.1 i hi
    obtain_dep ⟨β, A, f₀, full, y, hib, hiA, hif₀, hifull, hy, hiy, hby,
      rep, hgFn, hgRead, hagree⟩ := data.coordinate i hi g hig
    have evalEq (x : M.Domain) : Rd_entry_d s x g ↔ Rd_entry_d s x f₀ :=
      (hgRead s x).trans ((and_iff_right hs).trans (hagree s x hs))
    have f₀Range := (rangeC₀ f₀).mpr ⟨i, hif₀⟩
    constructor
    · rintro ⟨x, hx, ⟨g', _, hig', hxg'⟩, hix⟩
      have eq : g' = g := (fn0_function_l (ZF.modelsKP Z) data.restricted_fn).1.2 i g' g hig' hig
      exact ⟨x, hx, ⟨f₀, f₀Range, hif₀, (evalEq x).mp (eq ▸ hxg')⟩, hix⟩
    · rintro ⟨x, hx, ⟨f', _, hif', hxf'⟩, hix⟩
      have eq : f' = f₀ := (fn0_function_l (ZF.modelsKP Z) data.originals_fn).1.2 i f' f₀ hif' hif₀
      exact ⟨x, hx, ⟨g, hgRange, hig, (evalEq x).mpr (eq ▸ hxf')⟩, hix⟩
  obtain_dep ⟨k₀, hk₀, hcomp₀⟩ :=
    sc_compose_l Z source.omega source.transitive code source.theory
      data.common_mem (source.space_mem_l Z hn target) hrX hhX hr hh
  have hkk₀ : k = k₀ := cp0_unique_l Z.1 hr hh hcomp hcomp₀
  exact ⟨C₀, r, k₀, hC₀X, rangeC₀, hrX, hr, readsOriginal,
    hk₀.1, hcomp₀.1, hcomp₀, rfl, hkk₀⟩

theoremₛ js_order_zero_measured_representation_quotient_l
    {ω μ K X R n E h : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hn : M.mem n ω)
    (target : Ep_space_d μ n E)
    {μ' U Y p F C a γ zero : M.Domain}
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U p F C n a γ zero)
    (hhX : M.mem h X) (hh : Fn0_d E X h)
    {r k : M.Domain}
    (hrX : M.mem r X) (hr : Fn0_d data.common E r)
    (hrread : ∀ s u, Rd_entry_d s u r ↔ M.mem s data.common ∧
      Js_order_zero_coordinate_tuple_d n data.range μ E data.restricted s u)
    (hkX : M.mem k X) (hk : Fn0_d data.common X k)
    (hcomp : Cp0_d data.common E X r h k) :
    ∃ C₀ r₀ k₀ f g b y,
      M.mem C₀ X ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C₀ data.originals ∧
      M.mem r₀ X ∧ Fn0_d data.common E r₀ ∧
      (∀ s u, Rd_entry_d s u r₀ ↔ M.mem s data.common ∧
        Js_order_zero_coordinate_tuple_d n C₀ μ E data.originals s u) ∧
      M.mem k₀ X ∧ Fn0_d data.common X k₀ ∧
      Cp0_d data.common E X r₀ h k₀ ∧ r = r₀ ∧ k = k₀ ∧
      M.mem f X ∧ Fn0_d μ X f ∧ Rp_eq_d X U f k ∧
      M.mem g X ∧ Fn0_d μ X g ∧ Rp_eq_d X U g k₀ ∧
      Rp_eq_d X U f g ∧
      Rd_entry_d f b cert.p ∧ Rd_entry_d g b cert.p ∧
      M.mem b cert.C ∧ Rd_entry_d b y cert.F ∧ M.mem y Y := by
  obtain_dep ⟨C₀, r₀, k₀, hC₀X, rangeC₀, hr₀X, hr₀, hr₀read,
    hk₀X, hk₀, hcomp₀, hrr₀, hkk₀⟩ :=
    js_order_zero_measured_original_composition_l Z source hn target data hhX hh
      hrX hr hrread hcomp
  obtain_dep ⟨f, hfX, hf, hfk, hfread⟩ :=
    js_order_zero_measured_common_extension_l Z source data hkX hk
  obtain_dep ⟨g, hgX, hg, hgk₀, hgread⟩ :=
    js_order_zero_measured_common_extension_l Z source data hk₀X hk₀
  have hfg : Rp_eq_d X U f g := by
    refine ⟨data.common, data.common_ultra, ?_⟩
    intro ξ hξ
    obtain_dep ⟨x, _, hξxk⟩ := hk.2.1 ξ hξ
    have hξμ := ((data.common_read ξ).mp hξ).1
    have hfξx : Rd_entry_d ξ x f :=
      (hfread ξ hξμ x).mpr (Or.inl ⟨hξ, hξxk⟩)
    have hξxk₀ : Rd_entry_d ξ x k₀ := by
      rw [← hkk₀]
      exact hξxk
    have hgξx : Rd_entry_d ξ x g :=
      (hgread ξ hξμ x).mpr (Or.inl ⟨hξ, hξxk₀⟩)
    exact ⟨x, (hk.bound_l hξxk).2, hfξx, hgξx⟩
  have hfG : M.mem f cert.G :=
    (cert.stage.functions f).mpr ⟨hfX, hf⟩
  have hgG : M.mem g cert.G :=
    (cert.stage.functions g).mpr ⟨hgX, hg⟩
  obtain_dep ⟨b, hb, hfb⟩ := cert.stage.model.map.projection.2.2 f hfG
  obtain_dep ⟨b', hb', hgb'⟩ := cert.stage.model.map.projection.2.2 g hgG
  have hbb' : b = b' :=
    (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 cert.ultra.base cert.stage.model.map hfb hgb').mpr hfg
  subst b'
  obtain_dep ⟨y, hy, hby⟩ := cert.collapse_function.2.1 b hb
  obtain_dep ⟨y', hy', hby'⟩ := cert.collapse_function.2.1 b hb'
  have hyy' : y = y' :=
    (fn0_function_l (ZF.modelsKP Z) cert.collapse_function).1.2 b y y' hby hby'
  subst y'
  exact ⟨C₀, r₀, k₀, f, g, b, y, hC₀X, rangeC₀, hr₀X, hr₀, hr₀read,
    hk₀X, hk₀, hcomp₀, hrr₀, hkk₀, hfX, hf, hfk, hgX, hg, hgk₀, hfg,
    hfb, hgb', hb, hby, hy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
