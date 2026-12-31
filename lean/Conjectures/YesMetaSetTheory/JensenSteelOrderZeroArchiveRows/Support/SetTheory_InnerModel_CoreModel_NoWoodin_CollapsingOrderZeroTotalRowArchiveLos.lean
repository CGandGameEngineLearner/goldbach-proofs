import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTotalRowCoordinateTransfer


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A represented row in the image of the archive has archive membership
on a measure-one set. The constant representative is for the archive itself. -/
theoremₛ js_order_zero_row_mem_image_archive_large_set_l
    {μ X U Y A₀ A j row frow b : M.Domain}
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (archiveEdge : Rd_entry_d A₀ A j) (rowMem : M.mem row A)
    (hrowG : M.mem frow cert.G) (hb : Rd_entry_d frow b cert.p)
    (hrow : Rd_entry_d b row cert.F) :
    ∃ B, M.mem B U ∧
      ∀ ξ r, M.mem ξ B → Rd_entry_d ξ r frow → M.mem r A₀ := by
  obtain_dep ⟨_, a, ⟨fA, hfa, constant⟩, hA⟩ :=
    (realizer A₀ A).mp archiveEdge
  have harchiveG := cert.stage.model.map.projection.input_mem_of_pairMember hfa
  obtain_dep ⟨hfAX, hfAFn⟩ := (cert.stage.functions fA).mp harchiveG
  obtain_dep ⟨hfrowX, hfrowFn⟩ := (cert.stage.functions frow).mp hrowG
  let rowRep : Js_order_zero_rep_m X μ := ⟨frow, hfrowX, hfrowFn⟩
  let archiveRep : Js_order_zero_rep_m X μ := ⟨fA, hfAX, hfAFn⟩
  obtain_dep ⟨hbC, hrowY⟩ := collapse.function.bound_l hrow
  obtain_dep ⟨haC, hAY⟩ := collapse.function.bound_l hA
  have rel := (collapse.member b hbC a haC row hrowY A hAY hrow hA).mpr rowMem
  obtain_dep ⟨B, hBU, point⟩ :=
    (cert.stage.entry_mem_l Z (f := rowRep) (g := archiveRep) hb hfa).mp rel
  refine ⟨B, hBU, ?_⟩
  intro ξ r hξ hr
  obtain_dep ⟨r', a', hr', ha', member⟩ := point ξ hξ
  have sameRow := (fn0_function_l (ZF.modelsKP Z) hfrowFn).1.2 ξ r' r hr' hr
  have hξμ := cert.ultra.base.bounds B hBU ξ hξ
  have sameArchive := (fn0_function_l (ZF.modelsKP Z) hfAFn).1.2 ξ a' A₀ ha' (constant ξ hξμ)
  subst r'
  subst a'
  exact member

/-- The actual three coordinates and archive membership hold on a single
measure-one set. The critical label is read through the identity representative. -/
theoremₛ js_order_zero_total_row_image_archive_large_set_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j) (rowMem : M.mem row A)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, Rd_entry_d frow B cert.p ∧ Rd_entry_d B row cert.F)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (targetTag : Rd_triple_d row ν μ F) :
    ∃ D, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      ∀ ξ, M.mem ξ D → ∀ r v g,
        Rd_entry_d ξ r frow → Rd_entry_d ξ v fν → Rd_entry_d ξ g fF →
        M.mem r A₀ ∧ Rd_triple_d r v ξ g := by
  obtain_dep ⟨C, hCU, _, _, triple⟩ :=
    js_order_zero_total_row_coordinate_large_set_l Z owner cert collapse
      hrowG hνG hFG rowValue νValue FValue targetTag
  obtain_dep ⟨b, hb, hrow⟩ := rowValue
  obtain_dep ⟨B, hBU, member⟩ :=
    js_order_zero_row_mem_image_archive_large_set_l Z cert collapse realizer
      archiveEdge rowMem hrowG hb hrow
  obtain_dep ⟨D, hDU, hDC, hDB⟩ := cert.ultra.base.meet C B hCU hBU
  refine ⟨D, hDU, owner.transitive U hU D hDU,
    cert.ultra.base.bounds D hDU, ?_⟩
  intro ξ hξ r v g hr hv hg
  exact ⟨member ξ r (hDB ξ hξ) hr, triple ξ (hDC ξ hξ) r v g hr hv hg⟩

/-- A source archive with measure-small diagonal support cannot supply a total
target row with the order-zero seed as its critical label. -/
theoremₛ js_order_zero_total_row_image_archive_excludes_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F good : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j) (rowMem : M.mem row A)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, Rd_entry_d frow B cert.p ∧ Rd_entry_d B row cert.F)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (targetTag : Rd_triple_d row ν μ F)
    (goodMem : M.mem good U)
    (avoid : ∀ ξ, M.mem ξ good → ∀ r v g, M.mem r A₀ → ¬ Rd_triple_d r v ξ g) :
    False := by
  obtain_dep ⟨D, hDU, _, _, read⟩ :=
    js_order_zero_total_row_image_archive_large_set_l Z owner cert collapse realizer hU
      archiveEdge rowMem hrowG hνG hFG rowValue νValue FValue targetTag
  obtain_dep ⟨E, hEU, hED, hEg⟩ := cert.ultra.base.meet D good hDU goodMem
  obtain_dep ⟨ξ, hξ⟩ := cert.ultra.proper E hEU
  have hξμ := cert.ultra.base.bounds E hEU ξ hξ
  obtain_dep ⟨r, _, hr⟩ := ((cert.stage.functions frow).mp hrowG).2.2.1 ξ hξμ
  obtain_dep ⟨v, _, hv⟩ := ((cert.stage.functions fν).mp hνG).2.2.1 ξ hξμ
  obtain_dep ⟨g, _, hg⟩ := ((cert.stage.functions fF).mp hFG).2.2.1 ξ hξμ
  obtain_dep ⟨rMem, triple⟩ := read ξ (hED ξ hξ) r v g hr hv hg
  exact avoid ξ (hEg ξ hξ) r v g rMem triple

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
