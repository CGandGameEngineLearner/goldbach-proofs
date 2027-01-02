import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CollapsingOrderZeroRetainedOrdinalImages
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroOldMeasureResidency


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_order_zero_short_preimage_mem_l (Z : M.Models ZF)
    {A α C f E D : M.Domain} (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (fC : M.mem f C) (eC : M.mem E C)
    (dec : ∀ x, M.mem x D ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f) : M.mem D C := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨T, tC, tt, ft⟩ := ja_transitive_enclosure_l Z hC fC
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases E (fun _ => f), fun _ => f⟩
  have cut x : ψ.toUnarySchema.denote η x ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y f := by
    simp only [ψ, schema_read, Formula.satisfies_existsMem_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨U, hU, us⟩ := ja_separation_l Z oa hC tC ψ η (Fin.cases eC (fun _ => fC))
  have eq : U = D := by
    apply Z.1.eq_of_same_members
    intro x
    rw [us x,cut x,dec x]
    exact and_iff_right_of_imp fun ⟨_,_,xy⟩ => (rd_entry_transitive_l tt ft xy).1
  exact eq ▸ hU

/-- A target graph of ordinals below the critical point can be coded using
the image of the original square numbering. Decode the same code in the
source using the selected collapse's seed subset readback. -/
private theoremₛ js_order_zero_short_seed_graph_source_l
    {ω μ K X R U Y S E β c d j k a f : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X) (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E β X)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (theoryY : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y S) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (limμ : M.IsLimitOrdinal μ) (aμ : M.mem a μ)
    (fY : M.mem f Y) (fn : Fn0_d a μ f) : M.mem f X := by
  have trY := collapse.transitive
  have μY := (collapse.function.bound_l cert.identity_value).2
  obtain_dep ⟨Q, e, QX, eX, square, index⟩ :=
    ja_square_into_l Z owner.omega oβ sourceLevel limμ owner.cardinal_mem
  obtain_dep ⟨e', e'Y, ee'⟩ := map.1.1.2.2 e eX
  have fixed p (pQ : M.mem p Q) : Rd_entry_d p p j := by
    obtain_dep ⟨i, iμ, y, yμ, pair⟩ := (square p).mp pQ
    exact map.fixed_pair_l Z owner.omega owner.transitive trY mx my
      (owner.transitive Q QX p pQ) pair (crit.fixed i iμ) (crit.fixed y yμ)
  have bound p (pf : M.mem p f) : M.mem p Q := by
    obtain_dep ⟨i, ia, y, yμ, pair⟩ := fn.1 p pf
    exact (square p).mpr ⟨i, limμ.1.transitive a aμ i ia, y, yμ, pair⟩
  have edge p ξ (pQ : M.mem p Q) (ξμ : M.mem ξ μ) :
      Rd_entry_d p ξ e ↔ Rd_entry_d p ξ e' :=
    map.entry_l Z owner.omega owner.transitive trY mx my (fixed p pQ) (crit.fixed ξ ξμ) ee'
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)) }
  let ρ : Env M 2 := ⟨Fin.cases e' (fun _ => f), fun _ => f⟩
  have encode ξ : φ.denote ρ ξ ↔ ∃ p, M.mem p f ∧ Rd_entry_d p ξ e' := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨C, CY, code⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega trY my theoryY φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (rd_entry0_delta_l ..))
    ρ (Fin.cases e'Y (fun _ => fY)) μY
  have read ξ : M.mem ξ C ↔ M.mem ξ μ ∧ ∃ p, M.mem p f ∧ Rd_entry_d p ξ e' :=
    (code ξ).trans (and_congr_right fun _ => encode ξ)
  have CX := js_order_zero_selected_seed_subset_source_l Z owner cert collapse realizer crit hU CY
    (fun ξ ξC => ((read ξ).mp ξC).1)
  apply js_order_zero_short_preimage_mem_l Z oβ sourceLevel eX CX
  intro p
  constructor
  · intro pf
    have pQ := bound p pf
    obtain_dep ⟨ξ, ξμ, pξ⟩ := index.1.2.2 p pQ
    exact ⟨ξ, (read ξ).mpr ⟨ξμ, p, pf, (edge p ξ pQ ξμ).mp pξ⟩, pξ⟩
  · rintro ⟨ξ, ξC, pξ⟩
    obtain_dep ⟨ξμ, q, qf, qξ⟩ := (read ξ).mp ξC
    exact index.2 q p ξ ((edge q ξ (bound q qf) ξμ).mpr qξ) pξ ▸ qf

/-- A short cofinal graph into the critical point would read back into the
source. Its image would then be cofinal in the moved critical point with
all of its original values fixed. -/
private theoremₛ js_order_zero_no_short_seed_cofinal_l
    {ω μ K X R U Y S E β c d j k a f : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X) (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E β X)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (theoryY : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y S) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (limμ : M.IsLimitOrdinal μ) (aμ : M.mem a μ) (fY : M.mem f Y) :
    ¬ Js_cofinal_map_d f a μ := by
  intro cf
  have fX := js_order_zero_short_seed_graph_source_l Z owner cert collapse realizer hU
    oβ sourceLevel mx my map theoryY crit limμ aμ fY cf.1
  have trY := collapse.transitive
  obtain_dep ⟨f', _, ff'⟩ := map.1.1.2.2 f fX
  have cf' := (js_cofinal_graph_image_l Z owner.omega owner.transitive trY
    mx my map ff' (crit.fixed a aμ) crit.image).mp cf
  have μk : M.mem μ k := by
    have sub := map.ordinal_le_l Z owner.omega owner.transitive trY mx my crit.image crit.ordinal
    exact Structure.IsOrdinal.mem_of_properSubset Z.1 crit.ordinal crit.ordinal_image
      ⟨sub, fun h => crit.moved (Z.1.eq_of_same_members μ k h)⟩ (KP.difference_exists_d (ZF.modelsKP Z) μ k)
  obtain_dep ⟨i, ia, y, _, iy, μy⟩ := cf'.2 μ μk
  obtain_dep ⟨v, vμ, iv⟩ := cf.1.2.1 i ia
  have iμ := limμ.1.transitive a aμ i ia
  have iv' := (map.entry_l Z owner.omega owner.transitive trY mx my
    (crit.fixed i iμ) (crit.fixed v vμ) ff').mp iv
  have yv := (fn0_function_l (ZF.modelsKP Z) cf'.1).1.2 i y v iy iv'
  exact KP.mem_irrefl_d (ZF.modelsKP Z) μ (limμ.1.transitive v vμ μ (yv ▸ μy))

private set_predicate Js_order_zero_dominating_index_d /
    js_order_zero_dominating_index_m (γ f g i k) in M :=
  ⟪∃ x ∈ γ, ∃ y ∈ γ, rd_entry0_sat_l(i, x, f) ∧ rd_entry0_sat_l(k, y, g) ∧ x ∈ y⟫

/-- Pointwise domination by a cofinal graph with bounded proper prefixes
turns a second cofinal graph into a cofinal index graph in the same model. -/
private theoremₛ js_order_zero_cofinal_seed_indices_l
    {ω c Y S μ γ a f g : M.Domain}
    (hw : M.IsOmega ω) (trY : M.TransitiveSet Y) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) c Y S)
    (theoryY : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y S)
    (aY : M.mem a Y) (μY : M.mem μ Y) (γY : M.mem γ Y)
    (fY : M.mem f Y) (gY : M.mem g Y) (limμ : M.IsLimitOrdinal μ) (oγ : M.IsOrdinal γ)
    (cf : Js_cofinal_map_d f a γ) (cg : Js_cofinal_map_d g μ γ)
    (bounded : ∀ b, M.mem b μ → ∃ w, M.mem w γ ∧
      ∀ k y, M.mem k b → Rd_entry_d k y g → M.mem y w) :
    ∃ h, M.mem h Y ∧ Js_cofinal_map_d h a μ := by
  let φ : BinarySchema 3 := {
    code := closedₛ (js_order_zero_dominating_index_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest) }
  let ρ : Env M 3 := ⟨Fin.cases γ (Fin.cases f (fun _ => g)), fun _ => g⟩
  have read i k : φ.denote ρ i k ↔ Js_order_zero_dominating_index_d γ f g i k :=
    readₛ js_order_zero_dominating_index_sat_l Z.1 ..
  obtain_dep ⟨h, hY, hh, chosen⟩ := sc_uniform_source_l Z hw trY my theoryY φ
    (by
      simp only [schema_read, φ, js_order_zero_dominating_index_m]
      exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (.mem ..)))))
    ρ (Fin.cases γY (Fin.cases fY (fun _ => gY))) aY μY (by
      intro i ia
      obtain_dep ⟨x, xγ, ix⟩ := cf.1.2.1 i ia
      obtain_dep ⟨k, kμ, y, yγ, ky, xy⟩ := cg.2 x xγ
      exact ⟨k, kμ, (read i k).mpr ⟨x, xγ, y, yγ, ix, ky, xy⟩⟩)
  refine ⟨h, hY, hh, ?_⟩
  intro b bμ
  obtain_dep ⟨d, dμ, bd⟩ := limμ.2.2 b bμ
  obtain_dep ⟨w, wγ, bound⟩ := bounded d dμ
  obtain_dep ⟨i, ia, v, _, iv, wv⟩ := cf.2 w wγ
  obtain_dep ⟨k, kμ, ik⟩ := hh.2.1 i ia
  obtain_dep ⟨x, _, y, yγ, ix, ky, xy⟩ := (read i k).mp (chosen i k ik)
  have xv := (fn0_function_l (ZF.modelsKP Z) cf.1).1.2 i x v ix iv
  have wy := (oγ.mem yγ).transitive v (xv ▸ xy) w wv
  have no (kd : M.mem k d) : False :=
    KP.mem_irrefl_d (ZF.modelsKP Z) w ((oγ.mem wγ).transitive y (bound k y kd ky) w wy)
  have bk : M.mem b k := by
    rcases limμ.1.compare_eq_l Z.1 kμ dμ with eq | kd | dk
    · exact eq.symm ▸ bd
    · exact (no kd).elim
    · exact (limμ.1.mem kμ).transitive d dk b bd
  exact ⟨i, ia, k, kμ, ik, bk⟩

/-- The actual passive cut has least internal cofinal domain equal to the
old critical point, with the ambient cofinality inherited from the original
largest cardinal. The source's numbered pool supplies the low images of
this selected ultrapower. -/
theoremₛ js_order_zero_omega_prefix_cofinality_from_source_l
    {ω Ω μ K K' X R U Y S E₀ E₁ β α b B c d L F j k γ Γ τ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X) (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (sourceAcc : Ra_acceptable_d (ZF.modelsKP Z) E₀ β)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (oα : M.IsOrdinal α) (full : Ja_value_d E₁ α Y)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) E₁ α) (ΩY : M.mem Ω Y)
    (ba : M.mem b α) (level : Ja_value_d E₁ b B) (height : Ra_height_d Ω B)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k) (image : Rd_entry_d γ Γ j)
    (largest : Js_phalanx_largest_cardinal_d Z X γ)
    (inside : Js_internal_cofinality_d X μ γ) (μγ : M.mem μ γ) (γΩ : M.mem γ Ω)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ γ) :
    ∃ s t g, M.mem s X ∧ Js_cofinal_map_d s μ γ ∧ Rd_entry_d s t j ∧
      M.mem g B ∧ Js_cofinal_map_d g μ γ ∧
      (∀ i y, Rd_entry_d i y g ↔ M.mem i μ ∧ Rd_entry_d i y t) ∧
      Js_internal_cofinality_d B μ γ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ := by
  have map := actual.elementary_l Z mx.1 my.1
  have lowImages := js_order_zero_low_ordinal_images_l Z owner cert collapse realizer mx my actual hU
    oβ sourceLevel sourceAcc largest inside μγ
  obtain_dep ⟨s, t, g, sX, cs, st, gB, cg, restrict, bounded⟩ :=
    js_order_zero_omega_prefix_cofinal_graph_l Z owner.omega card oα full acc ΩY
      ba level height owner.transitive mx my map owner.theory target.theory
      crit image inside μγ γΩ lowImages
  have γX := map.1.1.input_mem_of_pairMember image
  have limμ := js_source_shortest_domain_limit_l Z owner.omega owner.transitive mx
    owner.theory γX inside
  have μΩ := card.1.transitive γ γΩ μ μγ
  have μY := (collapse.function.bound_l cert.identity_value).2
  have γY := collapse.transitive Ω ΩY γ γΩ
  have sub : M.MemberSubset B Y :=
    ja_value_mono_l (ZF.models_kpi_l Z) (oα.transitive b ba) level full
  have insideB : Js_internal_cofinality_d B μ γ := by
    refine ⟨inside.ordinal, ((height μ).mp μΩ).1, inside.limit, ⟨g, gB, cg⟩, ?_⟩
    intro a f aμ fB cf
    obtain_dep ⟨h, hY, ch⟩ := js_order_zero_cofinal_seed_indices_l Z owner.omega
      collapse.transitive my target.theory (collapse.transitive μ μY a aμ) μY γY
      (sub f fB) (sub g gB) limμ inside.limit.1 cf cg bounded
    exact js_order_zero_no_short_seed_cofinal_l Z owner cert collapse realizer hU
      oβ sourceLevel mx my map target.theory crit limμ aμ hY ch
  obtain_dep ⟨σ, hσ⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z limμ
  have same := js_cofinal_map_ambient_cofinality_eq_l Z limμ inside.limit.1 cg
    (fun a aμ => (bounded a aμ).imp fun h hh =>
      ⟨hh.1, fun i y ia iy => Or.inr (hh.2 i y ia iy)⟩) σ τ hσ ambient
  exact ⟨s, t, g, sX, cs, st, gB, cg, restrict, insideB, same ▸ hσ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
