import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorStability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (k : M.Models KP) in
private set_predicate Js_order_zero_source_injection_row_d / js_order_zero_source_injection_row_m
    (s γ a i f) in M using k, k.1 :=
  ⟪∃ b ∈ γ, rd_entry0_sat_l(i, b, s) ∧ sc_index_sat_l(a, b, f)⟫

private set_predicate Js_order_zero_source_union_code_d / js_order_zero_source_union_code_m
    (μ γ a G s h x p) in M :=
  ⟪∃ i ∈ μ, ∃ b ∈ γ, ∃ f ∈ G, ∃ t ∈ a, kpair0_sat_l(p, i, t) ∧
    rd_entry0_sat_l(i, b, s) ∧ x ∈ b ∧ rd_entry0_sat_l(i, f, h) ∧ rd_entry0_sat_l(x, t, f)⟫

private theoremₛ js_order_zero_source_union_code_delta_l {n : Nat} (μ γ a G s h x p : Term n) :
    (js_order_zero_source_union_code_m μ γ a G s h x p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (.mem ..) <|
      .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

/-- Choose an injection on each cofinal range. The first coordinate of each
pair records the row used to assign its second coordinate. -/
private theoremₛ js_order_zero_source_union_injection_l
    {P α X μ γ a G Q s : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d P α X)
    (μX : M.mem μ X) (γX : M.mem γ X) (aX : M.mem a X) (gX : M.mem G X)
    (qX : M.mem Q X) (sX : M.mem s X) (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q μ a)
    (cofinal : Js_cofinal_map_d s μ γ)
    (indexed : ∀ b, M.mem b γ → ∃ f, M.mem f G ∧ Sc_index_d a b f) :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f γ Q := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ js_order_zero_source_injection_row_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (sc_index_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases s (Fin.cases γ (fun _ => a)), fun _ => a⟩
  have row i f : φ.toBinarySchema.denote ρ f i ↔ ∃ b, M.mem b γ ∧
      Rd_entry_d i b s ∧ Sc_index_d a b f :=
    readₛ js_order_zero_source_injection_row_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨h, hX, hf, select⟩ := ja_uniform_l Z oa level μX gX φ ρ
    (Fin.cases sX (Fin.cases γX (fun _ => aX))) (by
      intro i iμ
      obtain_dep ⟨b, bγ, ib⟩ := cofinal.1.2.1 i iμ
      obtain_dep ⟨f, fG, idx⟩ := indexed b bγ
      exact ⟨f, fG, (row i f).mpr ⟨b, bγ, ib, idx⟩⟩)
  have fn := fn0_function_l (ZF.modelsKP Z) hf
  have sf := fn0_function_l (ZF.modelsKP Z) cofinal.1
  have index i b f (ib : Rd_entry_d i b s) (ih : Rd_entry_d i f h) : Sc_index_d a b f := by
    obtain_dep ⟨c, _, ic, idx⟩ := (row i f).mp (select i f ih)
    exact sf.1.2 i c b ic ib ▸ idx
  let ψ : Delta0BinarySchema 6 := {
    code := closedₛ js_order_zero_source_union_code_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest (.bound 1)
    delta0 := deltaₛ js_order_zero_source_union_code_delta_l .. }
  let η : Env M 6 :=
    ⟨Fin.cases μ (Fin.cases γ (Fin.cases a (Fin.cases G (Fin.cases s (fun _ => h))))), fun _ => h⟩
  have code x p : ψ.toBinarySchema.denote η p x ↔ Js_order_zero_source_union_code_d μ γ a G s h x p :=
    readₛ js_order_zero_source_union_code_sat_l Z.1 ..
  obtain_dep ⟨e, eX, ef, labels⟩ := ja_uniform_l Z oa level γX qX ψ η
    (Fin.cases μX (Fin.cases γX (Fin.cases aX (Fin.cases gX (Fin.cases sX (fun _ => hX)))))) (by
      intro x xγ
      obtain_dep ⟨i, iμ, b, bγ, ib, xb⟩ := cofinal.2 x xγ
      obtain_dep ⟨f, fG, ih⟩ := hf.2.1 i iμ
      obtain_dep ⟨t, ta, xt⟩ := (index i b f ib ih).total x xb
      obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total i t
      exact ⟨p, (product p).mpr ⟨i, iμ, t, ta, tag⟩,
        (code x p).mpr ⟨i, iμ, b, bγ, f, fG, t, ta, tag, ib, xb, ih, xt⟩⟩)
  refine ⟨e, eX, fn0_function_l (ZF.modelsKP Z) ef, ?_⟩
  intro x y p xp yp
  obtain_dep ⟨i, _, b, _, f, _, t, ta, tag, ib, xb, ih, xt⟩ := (code x p).mp (labels x p xp)
  obtain_dep ⟨j, _, c, _, g, _, v, _, tag', jc, yc, jh, yv⟩ := (code y p).mp (labels y p yp)
  obtain ⟨ij, tv⟩ := kpair_injective_l M tag tag'
  subst j v
  have bc := sf.1.2 i b c ib jc
  have fg := fn.1.2 i f g ih jh
  subst c g
  exact (index i b f ib ih).injective x xb y yc t ta xt yv

/-- Below an old largest cardinal of internal cofinality `μ < γ`, each
ordinal `a < γ` has a domain strictly below `γ` that admits no old
injection into `a`. -/
theoremₛ js_order_zero_source_ordinal_obstruction_l
    {ω μ K X R P α γ a : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (oa : M.IsOrdinal α) (level : Ja_value_d P α X)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) P α) (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (aγ : M.mem a γ) :
    ∃ ρ, M.mem ρ γ ∧ ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ a := by
  let Ki := ZF.models_kpi_l Z
  have large := js_phalanx_no_small_injection_l Z owner largest.1 largest.2.1 largest.2.2.1
  obtain_dep ⟨β, G, βα, gX, low, height⟩ :=
    ja_en_prefix_layer_l Z owner.omega oa level inside.limit largest.2.1
  have ωγ : M.mem ω γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (owner.omega.isOrdinal (ZF.modelsKP Z)) inside.ordinal with eq | wμ | μw
    · exact eq.symm ▸ μγ
    · exact largest.1.transitive μ μγ ω wμ
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) μ (owner.below μ μw)).elim
  have ob := oa.mem βα
  have lb := js_phalanx_cardinal_layer_limit_l Z owner.omega oa level ob low height largest.2.1 ωγ large
  have included := ja_value_mono_l Ki (oa.transitive β βα) low level
  have closed := (ja_value_closed_l Ki ob low).1
  have aG := ((height a).mp aγ).1
  have numberedProduct b (bγ : M.mem b γ) :
      ∃ Q θ e, M.mem Q G ∧ M.mem θ γ ∧ M.mem e G ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q b a ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e Q θ := by
    obtain_dep ⟨Q, qG, product⟩ := ja_prod_l (ZF.modelsKP Z) closed ((height b).mp bγ).1 aG
    obtain_dep ⟨θ, e, θγ, eG, index⟩ := ja_limit_set_small_l Z owner.omega lb low height qG
    exact ⟨Q, θ, e, qG, θγ, eG, product, index⟩
  have descend b f (bγ : M.mem b γ) (fX : M.mem f X) (fn : Fn0_d b a f) : M.mem f G := by
    obtain_dep ⟨Q, θ, e, qG, θγ, eG, product, index⟩ := numberedProduct b bγ
    have θG := ((height θ).mp θγ).1
    have bound : M.MemberSubset f Q := by
      intro p pf
      obtain_dep ⟨x, xb, y, ya, tag⟩ := fn.1 p pf
      exact (product p).mpr ⟨x, xb, y, ya, tag⟩
    exact ja_bounded_subset_of_ordinal_descent_l Z oa level ob low included θG qG eG index fX bound
      (fun C cX sub => ra_acceptable_initial_subset_l Z oa level acc βα low (largest.1.mem θγ)
        θG largest.2.1 (fun x xγ => ((height x).mp xγ).1) (large θ θγ) cX sub)
  apply Classical.byContradiction
  intro absent
  have indexed b (bγ : M.mem b γ) : ∃ f, M.mem f G ∧ Sc_index_d a b f := by
    obtain_dep ⟨f, fX, inj⟩ : ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f b a :=
      Classical.byContradiction fun miss => absent ⟨b, bγ, fun g gX inj => miss ⟨g, gX, inj⟩⟩
    exact ⟨f, descend b f bγ fX (fn0_of_function_l (ZF.modelsKP Z) inj.1),
      Sc_index_d.of_injection_l (ZF.modelsKP Z) (largest.1.mem aγ) inj⟩
  obtain_dep ⟨Q, θ, e, qG, θγ, eG, product, index⟩ := numberedProduct μ μγ
  obtain_dep ⟨s, sX, cs⟩ := inside.cofinal
  obtain_dep ⟨f, fX, inj⟩ := js_order_zero_source_union_injection_l Z oa level owner.cardinal_mem
    largest.2.1 (included a aG) gX (included Q qG) sX product cs indexed
  obtain_dep ⟨g, gX, contradiction⟩ := ja_comp_inj_l Z oa level largest.2.1 (included Q qG)
    (included θ ((height θ).mp θγ).1) fX (included e eG) inj index
  exact large θ θγ g gX contradiction

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
