import YesMetaZFC.SetTheory.LargeCardinal.Extender.SeedCollapse
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceComposition
import YesMetaZFC.Model.SetTheory.Source.FinitePartial


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_order_zero_coordinate_value_d / js_order_zero_coordinate_value_m
    (C f s i x) in M satisfies js_order_zero_coordinate_value_read_l :=
  ⟪∃ g ∈ C, rd_entry0_sat_l(i, g, f) ∧ rd_entry0_sat_l(s, x, g)⟫

theoremₛ js_order_zero_coordinate_value_sat_l (hE : Extensional M) {d}
    (ρ : Env M d) (C f s i val : Term d) :
    Formula.satisfies ρ (js_order_zero_coordinate_value_m C f s i val) ↔
      ∃ g, M.mem g (C.eval ρ) ∧
        Rd_entry_d (i.eval ρ) g (f.eval ρ) ∧ Rd_entry_d (s.eval ρ) (val.eval ρ) g := by
  simpa only [Js_order_zero_coordinate_value_d] using
    js_order_zero_coordinate_value_read_l hE ρ C f s i val

theoremₛ js_order_zero_coordinate_value_delta_l {d}
    (C f s i x : Term d) : (js_order_zero_coordinate_value_m C f s i x).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

set_predicate Js_order_zero_coordinate_tuple_d / js_order_zero_coordinate_tuple_m
    (n C κ E f s u) in M satisfies js_order_zero_coordinate_tuple_read_l :=
  ⟪u ∈ E ∧ ∀ i ∈ n, ∃ x ∈ κ,
      Js_order_zero_coordinate_value_d(C, f, s, i, x) ∧ rd_entry0_sat_l(i, x, u)⟫

theoremₛ js_order_zero_coordinate_tuple_sat_l (hE : Extensional M) {d}
    (ρ : Env M d) (n C κ E f s tuple : Term d) :
    Formula.satisfies ρ (js_order_zero_coordinate_tuple_m n C κ E f s tuple) ↔
      M.mem (tuple.eval ρ) (E.eval ρ) ∧ ∀ i, M.mem i (n.eval ρ) →
        ∃ x, M.mem x (κ.eval ρ) ∧
          (∃ g, M.mem g (C.eval ρ) ∧
            Rd_entry_d i g (f.eval ρ) ∧ Rd_entry_d (s.eval ρ) x g) ∧
          Rd_entry_d i x (tuple.eval ρ) := by
  simpa only [Js_order_zero_coordinate_tuple_d, Js_order_zero_coordinate_value_d] using
    js_order_zero_coordinate_tuple_read_l hE ρ n C κ E f s tuple

theoremₛ js_order_zero_coordinate_tuple_delta_l {d}
    (n C κ E f s u : Term d) : (js_order_zero_coordinate_tuple_m n C κ E f s u).IsDelta0 :=
  .conj (.mem _ _) (.forallMem _ (.existsMem _ (.conj
    (js_order_zero_coordinate_value_delta_l ..) (rd_entry0_delta_l ..))))

theoremₛ js_order_zero_source_coordinate_tuple_l
    {ω κ K X R n A E C f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hn : M.mem n ω)
    (hA : M.mem A X)
    (hE : Ep_space_d κ n E)
    (hC : M.mem C X)
    (hf : M.mem f X)
    (hff : Fn0_d n C f)
    (hcoord : ∀ i, M.mem i n → ∀ g, Rd_entry_d i g f → Fn0_d A κ g) :
    ∃ r, M.mem r X ∧ Fn0_d A E r ∧
      ∀ s u, Rd_entry_d s u r ↔ M.mem s A ∧
        Js_order_zero_coordinate_tuple_d n C κ E f s u := by
  obtain_dep ⟨c, code⟩ := source.code
  have hEX : M.mem E X := source.space_mem_l Z hn hE
  let ρ : Env M 6 := ⟨Fin.cases f (Fin.cases n (Fin.cases A (Fin.cases C
    (Fin.cases κ (fun _ => E))))), fun _ => E⟩
  let φ : BinarySchema 6 := { code := closedₛ
    (js_order_zero_coordinate_tuple_m (.bound 3) (.bound 5) (.bound 6) (.bound 7)
      (.bound 2) (.bound 1) .newest) }
  have sat s u : φ.denote ρ s u ↔
      Js_order_zero_coordinate_tuple_d n C κ E f s u :=
    readₛ js_order_zero_coordinate_tuple_sat_l Z.1 ..
  have hρ : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hf (Fin.cases (source.transitive ω source.omega_mem n hn)
      (Fin.cases hA (Fin.cases hC (Fin.cases source.cardinal_mem (fun _ => hEX)))))
  obtain_dep ⟨r, hrX, hr, select⟩ := sc_uniform_source_l Z source.omega source.transitive
    code source.theory φ (by
      simp only [schema_read, φ]
      exact js_order_zero_coordinate_tuple_delta_l ..) ρ hρ hA hEX (by
      intro s hs
      obtainₛ u, hu, uread :=
        ⟪i ∈ n ↦ x ∈ κ | x ∈ κ ∧ Js_order_zero_coordinate_value_d(C, f, s, i, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
      case total =>
        intro i hi
        obtain_dep ⟨g, hgC, hig⟩ := hff.2.1 i hi
        have hg := hcoord i hi g hig
        obtain_dep ⟨x, hx, hsx⟩ := hg.2.1 s hs
        exact ⟨x, hx, g, hgC, hig, hsx⟩
      case unique =>
        intro i hi x y hx hy
        obtain_dep ⟨g, hgC, hig, hxg⟩ := hx.2
        obtain_dep ⟨g', hg'C, hig', hyg⟩ := hy.2
        have hgg' : g = g' := (fn0_function_l (ZF.modelsKP Z) hff).1.2 i g g' hig hig'
        subst g'
        exact ((fn0_function_l (ZF.modelsKP Z) (hcoord i hi g hig)).1.2 s y x hyg hxg).symm
      have huFn : Fn0_d n κ u := fn0_of_function_l (ZF.modelsKP Z) hu
      have huE : M.mem u E := (hE u).mpr huFn
      refine ⟨u, huE, (sat s u).mpr ⟨huE, ?_⟩⟩
      intro i hi
      obtain_dep ⟨x, hx, hix⟩ := huFn.2.1 i hi
      exact ⟨x, hx, ((uread i x).mp hix).2.2, hix⟩)
  have tuple_eq {s u v : M.Domain}
      (hu : Js_order_zero_coordinate_tuple_d n C κ E f s u)
      (hv : Js_order_zero_coordinate_tuple_d n C κ E f s v) : u = v := by
    apply Fn0_d.ext_l Z.1 ((hE u).mp hu.1) ((hE v).mp hv.1)
    intro i hi
    obtain_dep ⟨x, _, xu, hix⟩ := hu.2 i hi
    obtain_dep ⟨y, _, yv, hiy⟩ := hv.2 i hi
    obtain_dep ⟨g, _, hig, hsx⟩ := xu
    obtain_dep ⟨g', _, hig', hsy⟩ := yv
    have hgg' : g = g' := (fn0_function_l (ZF.modelsKP Z) hff).1.2 i g g' hig hig'
    subst g'
    have hxy : x = y := (fn0_function_l (ZF.modelsKP Z) (hcoord i hi g hig)).1.2 s x y hsx hsy
    exact ⟨x, hix, hxy.symm ▸ hiy⟩
  refine ⟨r, hrX, hr, fun s u => ?_⟩
  constructor
  · intro hsu
    exact ⟨(hr.bound_l hsu).1, (sat s u).mp (select s u hsu)⟩
  · rintro ⟨hs, htu⟩
    obtain_dep ⟨v, hv, hrv⟩ := hr.2.1 s hs
    have htv := (sat s v).mp (select s v hrv)
    have huv : u = v := tuple_eq htu htv
    subst v
    exact hrv

theoremₛ js_order_zero_source_coordinate_family_l
    {ω κ K X R L n μ G a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hn : M.mem n ω)
    (space : Ep_space_d κ n μ)
    (ha : Fn0_d n L a)
    (hG : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d μ X g) :
    ∃ f C, M.mem f X ∧ M.mem C X ∧ Fn0_d n C f ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C f ∧
      (∀ i, M.mem i n → ∀ g, Rd_entry_d i g f → Ep_coord_d κ μ i g) ∧
      (∀ i α, Rd_entry_d i α a → ∃ g, Rd_entry_d i g f ∧ Ep_coord_d κ μ i g) := by
  obtainₛ f, hf, spec :=
    ⟪i ∈ n ↦ g ∈ G | g ∈ G ∧ Ep_coord_d(κ, μ, i, g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨g, hgX, hg⟩ := source.coordinate_l Z hn space hi
    have hgμ : Fn0_d μ X g := hg.1.mono_target_l (source.transitive κ source.cardinal_mem)
    exact ⟨g, (hG g).mpr ⟨hgX, hgμ⟩, hg⟩
  case unique =>
    intro i hi g g' hg hg'
    apply Fn0_d.ext_l Z.1 hg.2.1 hg'.2.1
    intro s hs
    obtain_dep ⟨x, hx, hsx⟩ := hg.2.1.2.1 s hs
    exact ⟨x, hsx, (hg'.2.2 s x).mpr ⟨hs, ((hg.2.2 s x).mp hsx).2⟩⟩
  have hfFn : Fn0_d n G f := fn0_of_function_l (ZF.modelsKP Z) hf
  have hGsub : M.MemberSubset G X := fun g hg => ((hG g).mp hg).1
  have hfX : M.mem f X := sc_finite_function_l (ZF.modelsKP Z) source.omega source.transitive
    (source.algebra_l (ZF.modelsKP Z)).pair (source.algebra_l (ZF.modelsKP Z)).union source.omega_mem hGsub hn hfFn
  obtain_dep ⟨c, code⟩ := source.code
  obtain_dep ⟨C, hCX, range⟩ := sc_range_source_l Z source.omega source.transitive
    code source.theory hfX
  have hfC : Fn0_d n C f := hfFn.retarget_l fun i g hig => (range g).mpr ⟨i, hig⟩
  have coords : ∀ i, M.mem i n → ∀ g, Rd_entry_d i g f → Ep_coord_d κ μ i g := by
    intro i hi g hig
    exact ((spec i g).mp hig).2.2
  have support_read : ∀ i α, Rd_entry_d i α a →
      ∃ g, Rd_entry_d i g f ∧ Ep_coord_d κ μ i g := by
    intro i α hiα
    have hi := (ha.bound_l hiα).1
    obtain_dep ⟨g, hg, hig⟩ := hfFn.2.1 i hi
    exact ⟨g, hig, ((spec i g).mp hig).2.2⟩
  exact ⟨f, C, hfX, hCX, hfC, range, coords, support_read⟩

theoremₛ js_order_zero_finite_support_coordinate_tuple_l
    {ω κ K X R L n μ E G a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hn : M.mem n ω)
    (space : Ep_space_d κ n μ)
    (target : Ep_space_d κ n E)
    (ha : Fn0_d n L a)
    (hG : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d μ X g) :
    ∃ f C r, M.mem f X ∧ M.mem C X ∧ Fn0_d n C f ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C f ∧
      (∀ i, M.mem i n → ∀ g, Rd_entry_d i g f → Ep_coord_d κ μ i g) ∧
      (∀ i α, Rd_entry_d i α a → ∃ g, Rd_entry_d i g f ∧ Ep_coord_d κ μ i g) ∧
      M.mem r X ∧ Fn0_d μ E r ∧
      ∀ s u, Rd_entry_d s u r ↔ M.mem s μ ∧
        Js_order_zero_coordinate_tuple_d n C κ E f s u := by
  obtain_dep ⟨f, C, hfX, hCX, hfC, range, coords, support_read⟩ :=
    js_order_zero_source_coordinate_family_l Z source hn space ha hG
  obtain_dep ⟨r, hrX, hr, read⟩ := js_order_zero_source_coordinate_tuple_l Z source hn
    (source.space_mem_l Z hn space) target hCX hfX hfC (fun i hi g entry => (coords i hi g entry).1)
  exact ⟨f, C, r, hfX, hCX, hfC, range, coords, support_read, hrX, hr, read⟩

/-- Compose a finite-support representative with the tuple of representatives
on one common input domain inside the source. That domain can be the critical
ordinal of a single measure, independently of the support length. -/
theoremₛ js_order_zero_finite_support_coordinate_composition_l
    {ω κ K X R n A E C f h : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hn : M.mem n ω)
    (target : Ep_space_d κ n E)
    (hA : M.mem A X)
    (hC : M.mem C X)
    (hf : M.mem f X)
    (hff : Fn0_d n C f)
    (hcoord : ∀ i, M.mem i n → ∀ g, Rd_entry_d i g f → Fn0_d A κ g)
    (hhX : M.mem h X)
    (hh : Fn0_d E X h) :
    ∃ r k, M.mem r X ∧ Fn0_d A E r ∧
      (∀ s u, Rd_entry_d s u r ↔ M.mem s A ∧
        Js_order_zero_coordinate_tuple_d n C κ E f s u) ∧
      M.mem k X ∧ Fn0_d A X k ∧ Cp0_d A E X r h k ∧
      ∀ s x, Rd_entry_d s x k ↔ ∃ u, Rd_entry_d s u r ∧ Rd_entry_d u x h := by
  obtain_dep ⟨r, hrX, hr, read⟩ :=
    js_order_zero_source_coordinate_tuple_l Z source hn hA target hC hf hff hcoord
  obtain_dep ⟨c, code⟩ := source.code
  obtain_dep ⟨k, hk, comp⟩ := sc_compose_l Z source.omega source.transitive code source.theory
    hA (source.space_mem_l Z hn target) hrX hhX hr hh
  refine ⟨r, k, hrX, hr, read, hk.1, comp.1, comp, ?_⟩
  intro s x
  exact comp.entry_l hr hh

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
