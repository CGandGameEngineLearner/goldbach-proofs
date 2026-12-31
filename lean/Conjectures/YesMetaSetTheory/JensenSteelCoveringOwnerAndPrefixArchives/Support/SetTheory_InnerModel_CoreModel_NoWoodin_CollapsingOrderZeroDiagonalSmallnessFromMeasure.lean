import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroDiagonalArchiveObstruction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTotalRowArchiveLos


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- An ordinal cannot be a Kuratowski row code. The outer pair is nonempty,
    while neither of its members is empty. -/
private theorem js_order_zero_archive_row_nonordinal_l
    {p a b c empty : M.Domain}
    (isEmpty : ∀ x, ¬ M.mem x empty)
    (tag : Rd_triple_d p a b c) : ¬ M.IsOrdinal p := by
  intro ordinal
  obtain_dep ⟨_, _, outer⟩ := tag
  obtain_dep ⟨singleton, doubleton, singletonRead, doubletonRead, pairRead⟩ := outer
  have singletonMem : M.mem singleton p := (pairRead singleton).mpr (Or.inl rfl)
  have emptyMem := ordinal.empty_mem_of_nonempty (ZF.modelsKP Z) ⟨singleton, singletonMem⟩ isEmpty
  rcases (pairRead empty).mp emptyMem with eq | eq
  · exact isEmpty a (eq.symm ▸ (singletonRead a).mpr rfl)
  · exact isEmpty a (eq.symm ▸ (doubletonRead a).mpr (Or.inl rfl))

/-- A measure-large diagonal forces a degenerate actual source archive row:
the row code and the critical-point coordinate are both the same source
point.  This is the unconditional consequence of the existing archive
large-set theorem. -/
theoremₛ js_order_zero_large_diagonal_degenerate_archive_row_l
    {ω μ K X R U Y A₀ A j f fν fF row ν F D : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j) (rowMem : M.mem row A)
    (hfG : M.mem f cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, Rd_entry_d f B cert.p ∧ Rd_entry_d B row cert.F)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (targetTag : Rd_triple_d row ν μ F)
    (hDlarge : M.mem D U)
    (hDread : ∀ ξ, M.mem ξ D ↔ M.mem ξ μ ∧ Rd_entry_d ξ ξ f) :
    ∃ ξ v g, M.mem ξ D ∧ M.mem ξ A₀ ∧
      Rd_entry_d ξ v fν ∧ Rd_entry_d ξ g fF ∧ Rd_triple_d ξ v ξ g := by
  obtain_dep ⟨C, hCU, _hCX, _hCμ, read⟩ :=
    js_order_zero_total_row_image_archive_large_set_l Z owner cert collapse realizer hU
      archiveEdge rowMem hfG hνG hFG rowValue νValue FValue targetTag
  obtain_dep ⟨E, hEU, hEC, hED⟩ := cert.ultra.base.meet C D hCU hDlarge
  obtain_dep ⟨ξ, hξ⟩ := cert.ultra.proper E hEU
  have hξC : M.mem ξ C := hEC ξ hξ
  have hξD : M.mem ξ D := hED ξ hξ
  have hξμ : M.mem ξ μ := cert.ultra.base.bounds C hCU ξ hξC
  have hdiag : Rd_entry_d ξ ξ f := ((hDread ξ).mp hξD).2
  obtain_dep ⟨v, _hvX, hξv⟩ := ((cert.stage.functions fν).mp hνG).2.2.1 ξ hξμ
  obtain_dep ⟨g, _hgX, hξg⟩ := ((cert.stage.functions fF).mp hFG).2.2.1 ξ hξμ
  obtain_dep ⟨hξA₀, triple⟩ := read ξ hξC ξ v g hdiag hξv hξg
  exact ⟨ξ, v, g, hξD, hξA₀, hξv, hξg, triple⟩

/-- The diagonal of the row-code representative is small: a measure-one
diagonal would identify an ordinal with an actual triple code. -/
theoremₛ js_order_zero_archive_code_diagonal_small_l
    {ω μ K X R U Y A₀ A j f fν fF row ν F D : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (μOrdinal : M.IsOrdinal μ)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j) (rowMem : M.mem row A)
    (hfG : M.mem f cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, Rd_entry_d f B cert.p ∧ Rd_entry_d B row cert.F)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (targetTag : Rd_triple_d row ν μ F)
    (hDread : ∀ ξ, M.mem ξ D ↔ M.mem ξ μ ∧ Rd_entry_d ξ ξ f) :
    ¬ M.mem D U := by
  intro hDU
  obtain_dep ⟨ξ, v, g, hξD, _, _, _, triple⟩ :=
    js_order_zero_large_diagonal_degenerate_archive_row_l Z owner cert collapse realizer hU
      archiveEdge rowMem hfG hνG hFG rowValue νValue FValue targetTag hDU hDread
  obtain_dep ⟨empty, isEmpty, _⟩ := owner.omega.1.1
  have ξμ := ((hDread ξ).mp hξD).1
  exact js_order_zero_archive_row_nonordinal_l Z isEmpty triple (μOrdinal.mem ξμ)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
