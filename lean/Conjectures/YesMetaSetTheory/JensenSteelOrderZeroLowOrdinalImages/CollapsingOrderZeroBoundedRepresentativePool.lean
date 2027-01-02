import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorStability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ js_order_zero_prefix_contains_ordinals_l
    {P β G γ a b : M.Domain}
    (lb : M.IsLimitOrdinal β) (level : Ja_value_d P β G) (height : Ra_height_d γ G)
    (oγ : M.IsOrdinal γ) (aγ : M.mem a γ) (bγ : M.mem b γ) :
    ∃ τ T, M.mem τ β ∧ Ja_value_d P τ T ∧ M.mem a T ∧ M.mem b T := by
  let K := ZF.models_kpi_l Z
  have contains (r : M.Domain) (rγ : M.mem r γ) :
      ∃ τ, M.mem τ β ∧ ∃ T, Ja_value_d P τ T ∧ M.mem r T :=
    (ja_limit_l K lb level r).mp ((height r).mp rγ).1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oγ.mem aγ) (oγ.mem bγ) with eq | ab | ba
  · obtain_dep ⟨τ, τβ, T, low, aT⟩ := contains a aγ
    exact ⟨τ, T, τβ, low, aT, eq ▸ aT⟩
  · obtain_dep ⟨τ, τβ, T, low, bT⟩ := contains b bγ
    exact ⟨τ, T, τβ, low, ja_value_trans_l K low b bT a ab, bT⟩
  · obtain_dep ⟨τ, τβ, T, low, aT⟩ := contains a aγ
    exact ⟨τ, T, τβ, low, aT, ja_value_trans_l K low a aT b ba⟩

include Z in
private theoremₛ js_order_zero_prefix_limit_bound_l
    {P β G γ a b : M.Domain}
    (lb : M.IsLimitOrdinal β) (level : Ja_value_d P β G) (height : Ra_height_d γ G)
    (oγ : M.IsOrdinal γ) (aγ : M.mem a γ) (bγ : M.mem b γ) :
    ∃ δ, M.mem δ γ ∧ M.IsLimitOrdinal δ ∧ M.mem a δ ∧ M.mem b δ := by
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨τ, T, τβ, low, aT, bT⟩ :=
    js_order_zero_prefix_contains_ordinals_l Z lb level height oγ aγ bγ
  obtain_dep ⟨δ, δG, read⟩ := ja_ordinal_part_l Z lb.1 level (ja_value_mem_l K τβ low level)
  obtain_dep ⟨ξ, oξ, eqPart⟩ := KP.ordinal_part_l (ZF.modelsKP Z) (ja_value_trans_l K low)
  have eq := Z.1.eq_of_same_members δ ξ (fun x => (read x).trans (eqPart x).symm)
  have oδ : M.IsOrdinal δ := eq.symm ▸ oξ
  have aδ := (read a).mpr ⟨aT, oγ.mem aγ⟩
  have cl := (ja_value_closed_l K (lb.1.mem τβ) low).1
  refine ⟨δ, (height δ).mpr ⟨δG, oδ⟩, ⟨oδ, ⟨a, aδ⟩, ?_⟩, aδ,
    (read b).mpr ⟨bT, oγ.mem bγ⟩⟩
  intro x xδ
  obtain_dep ⟨y, oy, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (oδ.mem xδ)
  have yT := rd_succ_closed_l (ZF.modelsKP Z) cl ((read x).mp xδ).1 succ
  exact ⟨y, (read y).mpr ⟨yT, oy⟩, succ.predecessor_mem⟩

private theoremₛ js_order_zero_bounded_graph_descent_l
    {ω P α X τ T ρ δ a b f : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (level : Ja_value_d P α X)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) P α) (τa : M.mem τ α) (low : Ja_value_d P τ T)
    (ld : M.IsLimitOrdinal δ) (δT : M.mem δ T) (ρX : M.mem ρ X)
    (ρT : M.MemberSubset ρ T)
    (large : ∀ g, M.mem g X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g ρ δ)
    (fX : M.mem f X) (ad : M.MemberSubset a δ) (bd : M.MemberSubset b δ) (fn : Fn0_d a b f) :
    M.mem f T := by
  let K := ZF.models_kpi_l Z
  have ot := oa.mem τa
  obtain_dep ⟨Q, J, qT, jT, square, inj⟩ := ja_square_into_l Z hw ot low ld δT
  have bound : M.MemberSubset f Q := by
    intro p pf
    obtain_dep ⟨x, xa, y, yb, pair⟩ := fn.1 p pf
    exact (square p).mpr ⟨x, ad x xa, y, bd y yb, pair⟩
  exact ja_bounded_subset_of_ordinal_descent_l Z oa level ot low
    (ja_value_mono_l K (oa.transitive τ τa) low level) δT qT jT inj fX bound
    (fun C cX cd => ra_acceptable_initial_subset_l Z oa level acc τa low ld.1 δT
      ρX ρT (fun g gX => large g gX) cX cd)

variable (k : M.Models KP) in
private set_predicate Js_order_zero_prefix_injection_row_d / js_order_zero_prefix_injection_row_m
    (s γ δ i f) in M using k, k.1 :=
  ⟪∃ a ∈ γ, rd_entry0_sat_l(i, a, s) ∧ sc_index_sat_l(δ, a, f)⟫

private set_predicate Js_order_zero_prefix_union_code_d / js_order_zero_prefix_union_code_m
    (μ γ δ G s h x p) in M :=
  ⟪∃ i ∈ μ, ∃ a ∈ γ, ∃ f ∈ G, ∃ t ∈ δ, kpair0_sat_l(p, i, t) ∧
    rd_entry0_sat_l(i, a, s) ∧ x ∈ a ∧ rd_entry0_sat_l(i, f, h) ∧ rd_entry0_sat_l(x, t, f)⟫

private theoremₛ js_order_zero_prefix_union_code_delta_l {n : Nat} (μ γ δ G s h x p : Term n) :
    (js_order_zero_prefix_union_code_m μ γ δ G s h x p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (.mem ..) <|
      .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

/-- A bounded pool of injections on the ranges of the original cofinal
sequence gives an injection on its union in the same source. -/
private theoremₛ js_order_zero_cofinal_union_injection_l
    {ω P α X μ γ δ G s : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (level : Ja_value_d P α X)
    (μX : M.mem μ X) (γX : M.mem γ X) (δX : M.mem δ X) (gX : M.mem G X) (sX : M.mem s X)
    (ld : M.IsLimitOrdinal δ) (μδ : M.MemberSubset μ δ) (cofinal : Js_cofinal_map_d s μ γ)
    (indexed : ∀ a, M.mem a γ → ∃ f, M.mem f G ∧ Sc_index_d δ a f) :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f γ δ := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ js_order_zero_prefix_injection_row_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (sc_index_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases s (Fin.cases γ (fun _ => δ)), fun _ => δ⟩
  have row i f : φ.toBinarySchema.denote ρ f i ↔ ∃ a, M.mem a γ ∧
      Rd_entry_d i a s ∧ Sc_index_d δ a f :=
    readₛ js_order_zero_prefix_injection_row_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨h, hX, hf, select⟩ := ja_uniform_l Z oa level μX gX φ ρ
    (Fin.cases sX (Fin.cases γX (fun _ => δX))) (by
      intro i iμ
      obtain_dep ⟨a, aγ, ia⟩ := cofinal.1.2.1 i iμ
      obtain_dep ⟨f, fG, idx⟩ := indexed a aγ
      exact ⟨f, fG, (row i f).mpr ⟨a, aγ, ia, idx⟩⟩)
  have fn := fn0_function_l (ZF.modelsKP Z) hf
  have sf := fn0_function_l (ZF.modelsKP Z) cofinal.1
  have index i a f (ia : Rd_entry_d i a s) (ih : Rd_entry_d i f h) : Sc_index_d δ a f := by
    obtain_dep ⟨b, _, ib, idx⟩ := (row i f).mp (select i f ih)
    exact sf.1.2 i b a ib ia ▸ idx
  obtain_dep ⟨Q, J, qX, jX, square, inj⟩ := ja_square_into_l Z hw oa level ld δX
  let ψ : Delta0BinarySchema 6 := {
    code := closedₛ js_order_zero_prefix_union_code_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest (.bound 1)
    delta0 := deltaₛ js_order_zero_prefix_union_code_delta_l .. }
  let η : Env M 6 :=
    ⟨Fin.cases μ (Fin.cases γ (Fin.cases δ (Fin.cases G (Fin.cases s (fun _ => h))))),
      fun _ => h⟩
  have code x p : ψ.toBinarySchema.denote η p x ↔ Js_order_zero_prefix_union_code_d μ γ δ G s h x p :=
    readₛ js_order_zero_prefix_union_code_sat_l Z.1 ..
  obtain_dep ⟨e, eX, ef, labels⟩ := ja_uniform_l Z oa level γX qX ψ η
    (Fin.cases μX (Fin.cases γX (Fin.cases δX (Fin.cases gX (Fin.cases sX (fun _ => hX)))))) (by
      intro x xγ
      obtain_dep ⟨i, iμ, a, aγ, ia, xa⟩ := cofinal.2 x xγ
      obtain_dep ⟨f, fG, ih⟩ := hf.2.1 i iμ
      obtain_dep ⟨t, td, xt⟩ := (index i a f ia ih).total x xa
      obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i t
      exact ⟨p, (square p).mpr ⟨i, μδ i iμ, t, td, pair⟩,
        (code x p).mpr ⟨i, iμ, a, aγ, f, fG, t, td, pair, ia, xa, ih, xt⟩⟩)
  have oneToOne : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e γ Q := by
    refine ⟨fn0_function_l (ZF.modelsKP Z) ef, ?_⟩
    intro x y p xp yp
    obtain_dep ⟨i, _, a, _, f, _, t, td, pair, ia, xa, ih, xt⟩ := (code x p).mp (labels x p xp)
    obtain_dep ⟨j, _, b, _, g, _, v, _, tag, jb, yb, jh, yv⟩ := (code y p).mp (labels y p yp)
    obtain ⟨ij, tv⟩ := kpair_injective_l M pair tag
    subst j v
    have ab := sf.1.2 i a b ia jb
    have fg := fn.1.2 i f g ih jh
    subst b g
    exact (index i a f ia ih).injective x xa y yb t td xt yv
  exact ja_comp_inj_l Z oa level γX qX δX eX jX oneToOne inj

/-- For any fixed limit bound below the largest cardinal, some smaller
ordinal cannot be injected into that bound in the old source. -/
private theoremₛ js_order_zero_bounded_ordinal_not_small_l
    {ω P α X μ γ δ β G R K : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (oa : M.IsOrdinal α) (level : Ja_value_d P α X)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) P α) (ba : M.mem β α) (gX : M.mem G X)
    (lb : M.IsLimitOrdinal β) (low : Ja_value_d P β G) (height : Ra_height_d γ G)
    (largest : Js_phalanx_largest_cardinal_d Z X γ) (inside : Js_internal_cofinality_d X μ γ)
    (ld : M.IsLimitOrdinal δ) (δγ : M.mem δ γ) (μδ : M.MemberSubset μ δ) :
    ∃ ρ, M.mem ρ γ ∧ ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ δ := by
  apply Classical.byContradiction
  intro absent
  have large := js_phalanx_no_small_injection_l Z owner largest.1 largest.2.1 largest.2.2.1
  have numbered a (aγ : M.mem a γ) : ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a δ := by
    exact Classical.byContradiction fun miss =>
      absent ⟨a, aγ, fun f fX inj => miss ⟨f, fX, inj⟩⟩
  obtain_dep ⟨s, sX, cs⟩ := inside.cofinal
  have δX := owner.transitive γ largest.2.1 δ δγ
  obtain_dep ⟨f, fX, inj⟩ := js_order_zero_cofinal_union_injection_l Z owner.omega oa level
    owner.cardinal_mem largest.2.1 δX gX sX ld μδ cs (by
      intro a aγ
      obtain_dep ⟨u, uX, uInj⟩ := numbered a aγ
      obtain_dep ⟨v, vγ, lv, av, δv⟩ := js_order_zero_prefix_limit_bound_l Z lb low height largest.1 aγ δγ
      have uG := js_order_zero_bounded_graph_descent_l Z owner.omega oa level acc ba low lv
        ((height v).mp vγ).1 largest.2.1 (fun x hx => ((height x).mp hx).1) (large v vγ) uX
        (lv.1.transitive a av) (lv.1.transitive δ δv) (fn0_of_function_l (ZF.modelsKP Z) uInj.1)
      exact ⟨u, uG, Sc_index_d.of_injection_l (ZF.modelsKP Z) ld.1 uInj⟩)
  exact large δ δγ f fX inj

/-- The old bounded representatives form an actual set of old size
strictly below the old largest cardinal. -/
theoremₛ js_order_zero_bounded_representative_pool_l
    {ω μ K X R P α γ a : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (oa : M.IsOrdinal α) (level : Ja_value_d P α X)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) P α) (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (aγ : M.mem a γ) :
    ∃ H θ h, M.mem H X ∧ M.mem θ γ ∧ M.mem h X ∧ Sc_index_d θ H h ∧
      ∀ f, M.mem f H ↔ M.mem f X ∧ Fn0_d μ a f := by
  let KpI := ZF.models_kpi_l Z
  obtain_dep ⟨β, G, βα, gX, low, height⟩ :=
    ja_en_prefix_layer_l Z owner.omega oa level inside.limit largest.2.1
  have ωγ : M.mem ω γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (owner.omega.isOrdinal (ZF.modelsKP Z)) inside.ordinal with eq | wμ | μw
    · exact eq.symm ▸ μγ
    · exact largest.1.transitive μ μγ ω wμ
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) μ (owner.below μ μw)).elim
  have lb := js_phalanx_cardinal_layer_limit_l Z owner.omega oa level (oa.mem βα) low height
    largest.2.1 ωγ (js_phalanx_no_small_injection_l Z owner largest.1 largest.2.1 largest.2.2.1)
  obtain_dep ⟨δ, δγ, ld, μδ, aδ⟩ := js_order_zero_prefix_limit_bound_l Z lb low height largest.1 μγ aγ
  obtain_dep ⟨ρ, ργ, large⟩ := js_order_zero_bounded_ordinal_not_small_l Z owner oa level acc βα gX
    lb low height largest inside ld δγ (ld.1.transitive μ μδ)
  obtain_dep ⟨τ, T, τβ, small, δT, ρT⟩ :=
    js_order_zero_prefix_contains_ordinals_l Z lb low height largest.1 δγ ργ
  have tG := ja_value_mem_l KpI τβ small low
  have trans := ja_value_trans_l KpI small
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ fn0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ fn0_delta_l .. }
  let η : Env M 2 := ⟨Fin.cases μ (fun _ => a), fun _ => a⟩
  have sat f : φ.toUnarySchema.denote η f ↔ Fn0_d μ a f := readₛ fn0_sat_l Z.1 ..
  obtain_dep ⟨H, hG, read⟩ := ja_separation_l Z lb.1 low tG φ η
    (Fin.cases ((height μ).mp μγ).1 (fun _ => ((height a).mp aγ).1))
  have gSub := ja_value_mono_l KpI (oa.transitive β βα) low level
  have pool f : M.mem f H ↔ M.mem f X ∧ Fn0_d μ a f := by
    refine ((read f).trans (and_congr_right fun _ => sat f)).trans ⟨?_, ?_⟩
    · exact fun ⟨fT, fn⟩ => ⟨gSub f (ja_value_trans_l KpI low T tG f fT), fn⟩
    · rintro ⟨fX, fn⟩
      have fT := js_order_zero_bounded_graph_descent_l Z owner.omega oa level acc
        (oa.transitive β βα τ τβ) small ld δT (owner.transitive γ largest.2.1 ρ ργ)
        (trans ρ ρT) large fX (ld.1.transitive μ μδ) (ld.1.transitive a aδ) fn
      exact ⟨fT, fn⟩
  obtain_dep ⟨θ, h, θγ, hG', inj⟩ := ja_limit_set_small_l Z owner.omega lb low height hG
  exact ⟨H, θ, h, gSub H hG, θγ, gSub h hG',
    Sc_index_d.of_injection_l (ZF.modelsKP Z) (largest.1.mem θγ) inj, pool⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
