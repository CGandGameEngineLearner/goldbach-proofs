import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroInternalMeasureSelection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKeyOrder


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Read both pairs from the original extender graph. Each quantified
coordinate lies in a member of the corresponding Kuratowski pair. -/
private set_predicate Js_order_zero_extender_column_functional_d /
    js_order_zero_extender_column_functional_m (G) in M :=
  ⟪∀ p ∈ G, ∀ q ∈ G, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ V ∈ t,
    ∀ v ∈ q, ∀ W ∈ v, kpair0_sat_l(p, a, V) → kpair0_sat_l(q, a, W) → V = W⟫

private theorem js_order_zero_extender_column_functional_delta_l {n} (G : Term n) :
    (js_order_zero_extender_column_functional_m G).IsDelta0 := by
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  exact .imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..) (.atom _ _ _))

private theoremₛ js_order_zero_extender_column_functional_readback_l (ext : Extensional M) {G : M.Domain} :
    Js_order_zero_extender_column_functional_d G ↔
      ∀ a V W, Rd_entry_d a V G → Rd_entry_d a W G → V = W := by
  constructor
  · intro functional a V W hV hW
    obtain_dep ⟨p, hp, hpG⟩ := hV
    obtain_dep ⟨q, hq, hqG⟩ := hW
    obtain_dep ⟨s, hsp, has⟩ := (kpair_union_l M hp a).mpr (Or.inl rfl)
    obtain_dep ⟨t, htp, hVt⟩ := (kpair_union_l M hp V).mpr (Or.inr rfl)
    obtain_dep ⟨v, hvq, hWv⟩ := (kpair_union_l M hq W).mpr (Or.inr rfl)
    exact ext.eq_of_same_members V W
      (functional p hpG q hqG s hsp a has t htp V hVt v hvq W hWv hp hq)
  · intro functional p hpG q hqG s _ a _ t _ V _ v _ W _ hp hq
    have equal := functional a V W ⟨p, hp, hpG⟩ ⟨q, hq, hqG⟩
    exact fun x => equal ▸ Iff.rfl

/-- The actual target extender family supplies the single-valuedness of the
original extender column on a measure-one set in the selected ultrapower. -/
theoremₛ js_order_zero_extender_column_functional_large_set_l
    {ω μ K X R U Y ℓ fF F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (hFG : M.mem fF cert.G)
    (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (family : Em_source_d ω μ ℓ Y F) :
    ∃ B, M.mem B U ∧ M.mem B X ∧ M.MemberSubset B μ ∧
      ∀ ξ G, M.mem ξ B → Rd_entry_d ξ G fF →
        ∀ a V W, Rd_entry_d a V G → Rd_entry_d a W G → V = W := by
  obtain_dep ⟨_, sourceCode⟩ := owner.code
  have relChange (f g : M.Domain) :
      Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U cert.E f g ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g := by
    constructor
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A, hAU, fun ξ hξ => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hfx, hgy, hxy⟩ := hA ξ hξ
      exact ⟨x, hx, y, hy, hfx, hgy,
        (sourceCode.2 x y).mpr ⟨hx, hy, ((cert.stage.membership x y).mp hxy).2.2⟩⟩
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A, hAU, fun ξ hξ => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hfx, hgy, hxy⟩ := hA ξ hξ
      exact ⟨x, hx, y, hy, hfx, hgy,
        (cert.stage.membership x y).mpr ⟨hx, hy, ((sourceCode.2 x y).mp hxy).2.2⟩⟩
  have modelR : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) μ X U R cert.c cert.G cert.p cert.C cert.T := {
    map := cert.stage.model.map
    code := cert.stage.model.code
    relation := by
      intro f g B E hf hg
      exact (cert.stage.model.relation f g B E hf hg).trans (relChange f g) }
  obtain_dep ⟨d, S, targetModel, readS⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨μ, (cert.collapse_function.bound_l cert.identity_value).2⟩
  have targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S := ⟨targetModel, readS⟩
  have collapseMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cert.c d cert.C Y cert.F :=
    js_order_zero_measured_collapse_smap_l Z owner.omega
      cert.stage.model.code targetModel readS collapse
  let φ : Formula 1 1 := js_order_zero_extender_column_functional_m .newest
  have hφ : φ.FreeClosed :=
    js_order_zero_extender_column_functional_m_freeClosed _ rfl
  let env (G : M.Domain) : Env M 1 := ⟨fun _ => G, fun _ => G⟩
  have sat (G : M.Domain) : Formula.satisfies (env G) φ ↔
      Js_order_zero_extender_column_functional_d G :=
    js_order_zero_extender_column_functional_sat_l Z.1 (env G) .newest
  have targetSat : Formula.satisfies (env F) φ :=
    (sat F).mpr ((js_order_zero_extender_column_functional_readback_l Z.1).mpr family.function)
  have los := (rs_delta_image_l Z owner.omega owner.transitive sourceCode
    owner.theory (Sc_collection_d.uniform_l (kp_pair_l (ZF.modelsKP Z)) owner.collection owner.cardinal_small)
    owner.cardinal_mem cert.ultra cert.stage.functions modelR cert.transitive
    targetCode collapseMap φ hφ
    (js_order_zero_extender_column_functional_delta_l .newest)
    (fun _ => fF) (fun _ => hFG) (env F) (fun _ => FValue)).mp targetSat
  obtain_dep ⟨B, hBX, hBU, hBμ, holds⟩ := los
  refine ⟨B, hBU, hBX, hBμ, ?_⟩
  intro ξ G hξ hG
  exact (js_order_zero_extender_column_functional_readback_l Z.1).mp
    ((sat G).mp (holds ξ hξ (env G) (fun _ => hG)))

/-- Select the measure in the original extender graph on the common
measure-one domain for archive membership, the triple tag, and functionality. -/
theoremₛ js_order_zero_total_row_measure_graph_from_archive_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ b, Rd_entry_d frow b cert.p ∧ Rd_entry_d b row cert.F)
    (νValue : ∃ b, Rd_entry_d fν b cert.p ∧ Rd_entry_d b ν cert.F)
    (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (rowMem : M.mem row A) (targetTag : Rd_triple_d row ν μ F)
    (family : Em_source_d ω μ ℓ Y F)
    (sourceReadback : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀) :
    ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      (∀ z, ¬ M.mem z zero) ∧
      Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph := by
  obtain_dep ⟨C, hCU, _, _, archive⟩ :=
    js_order_zero_total_row_image_archive_large_set_l Z owner cert collapse realizer hU
      archiveEdge rowMem hrowG hνG hFG rowValue νValue FValue targetTag
  obtain_dep ⟨B, hBU, _, _, functional⟩ :=
    js_order_zero_extender_column_functional_large_set_l Z owner cert collapse hFG FValue family
  obtain_dep ⟨D, hDU, hDC, hDB⟩ := cert.ultra.base.meet C B hCU hBU
  have hDX := owner.transitive U hU D hDU
  have hDμ := cert.ultra.base.bounds D hDU
  /- Supply the existing separation theorem with the functional rows of the
     original archive. This set is used only in the proof of separation. -/
  obtainₛ A₁, read := ⟪r ∈ A₀ | ∃ v ξ G, rd_triple0_sat_l(r, v, ξ, G) ∧
    Js_order_zero_extender_column_functional_d(G)⟫ via Z
  have readA₁ r : M.mem r A₁ ↔ M.mem r A₀ ∧ ∃ v ξ G,
      Rd_triple_d r v ξ G ∧ Js_order_zero_extender_column_functional_d G := read r
  have archive₁ ξ (hξ : M.mem ξ D) r v G
      (hr : Rd_entry_d ξ r frow) (hv : Rd_entry_d ξ v fν) (hG : Rd_entry_d ξ G fF) :
      M.mem r A₁ ∧ Rd_triple_d r v ξ G := by
    obtain ⟨hrA₀, tag⟩ := archive ξ (hDC ξ hξ) r v G hr hv hG
    have unique := functional ξ G (hDB ξ hξ) hG
    exact ⟨(readA₁ r).mpr ⟨hrA₀, v, ξ, G, tag,
      (js_order_zero_extender_column_functional_readback_l Z.1).mpr unique⟩, tag⟩
  have readback₁ : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₁ := by
    intro ξ r v G hr tag
    exact sourceReadback ξ r v G ((readA₁ r).mp hr).1 tag
  have functional₁ ξ r v G (hr : M.mem r A₁) (tag : Rd_triple_d r v ξ G) :
      ∀ a V W, Rd_entry_d a V G → Rd_entry_d a W G → V = W := by
    obtain_dep ⟨_, w, η, H, tag', unique⟩ := (readA₁ r).mp hr
    have eq : H = G := (rd_triple_injective_l tag' tag).2.2
    exact (js_order_zero_extender_column_functional_readback_l Z.1).mp (eq ▸ unique)
  obtain_dep ⟨hfFX, hFFn⟩ := (cert.stage.functions fF).mp hFG
  obtain_dep ⟨zero, graph, empty, selected⟩ :=
    js_order_zero_source_measure_graph_on_l Z owner hDX hDμ
      ((cert.stage.functions frow).mp hrowG).2 ((cert.stage.functions fν).mp hνG).2
      hFFn hfFX archive₁ readback₁ functional₁
  refine ⟨D, zero, graph, hDU, hDX, hDμ, empty,
    selected.member, selected.function, selected.edges, ?_⟩
  intro ξ V hV
  obtain_dep ⟨r, v, G, L, hr, hv, hG, hA₁, tag, hξL, data, hdata⟩ := selected.source ξ V hV
  exact ⟨r, v, G, L, hr, hv, hG, ((readA₁ r).mp hA₁).1, tag, hξL, data, hdata⟩

/-- Read the selected source graph at a point of its own measure-one domain
and apply the source obstruction to its original archive row and measure. -/
theoremₛ js_order_zero_total_row_measure_from_archive_excludes_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ b, Rd_entry_d frow b cert.p ∧ Rd_entry_d b row cert.F)
    (νValue : ∃ b, Rd_entry_d fν b cert.p ∧ Rd_entry_d b ν cert.F)
    (FValue : ∃ b, Rd_entry_d fF b cert.p ∧ Rd_entry_d b F cert.F)
    (rowMem : M.mem row A) (targetTag : Rd_triple_d row ν μ F)
    (family : Em_source_d ω μ ℓ Y F)
    (sourceReadback : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀)
    (avoid : ∀ D graph ξ r v G L a V, M.mem D U → M.mem D X → M.mem graph X →
      Fn0_d D X graph → M.mem ξ D → M.mem ξ μ → Rd_entry_d ξ V graph →
      M.mem r A₀ → Rd_triple_d r v ξ G → M.mem ξ L →
      Ei_d ω L a → Rd_entry_d a V G → False) : False := by
  obtain_dep ⟨D, _, graph, hDU, hDX, hDμ, _, selection⟩ :=
    js_order_zero_total_row_measure_graph_from_archive_l Z owner cert collapse realizer hU
      archiveEdge hrowG hνG hFG rowValue νValue FValue rowMem targetTag family sourceReadback
  obtain_dep ⟨ξ, hξD⟩ := cert.ultra.proper D hDU
  obtain_dep ⟨V, _, hV⟩ := selection.function.2.1 ξ hξD
  obtain_dep ⟨r, v, G, L, _, _, _, hr, tag, hξL, data, hVEq⟩ := selection.source ξ V hV
  exact avoid D graph ξ r v G L data.a V hDU hDX selection.member selection.function
    hξD (hDμ ξ hξD) hV hr tag hξL data.index (hVEq ▸ data.measure)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
