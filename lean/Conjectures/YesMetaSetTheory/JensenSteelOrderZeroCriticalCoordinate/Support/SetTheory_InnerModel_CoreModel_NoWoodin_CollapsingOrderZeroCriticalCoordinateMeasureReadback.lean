import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTotalRowArchiveLos
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSupport


/-! # Critical-coordinate measure readback for an order-zero total row

The large-set producer is the existing total-row Łoś transfer through the
selected quotient.  This leaf strengthens its source-side output: the critical
coordinate is an ordinal in the old source, and a pointwise source-row certificate
reads the original index and measure slice of each source extender.  The certificate
is deliberately pointwise; no source-internal uniform selection graph is asserted.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Pointwise source-side readback.  For each actual source row with critical
coordinate `ξ`, the old source owns the singleton support, its original index,
and the measure slice of that row's extender.  This is not a uniform graph in `X`. -/
def Js_order_zero_pointwise_source_measure_readback_d
    (I : kpair_convention_l.Interpretation M) (ω X A₀ : M.Domain) : Prop :=
  ∀ ξ row ν G, M.mem row A₀ → Rd_triple_d row ν ξ G →
    ∃ ℓ, M.mem ξ ℓ ∧
      Nonempty (Js_order_zero_singleton_coordinate_data_d I ω ξ ℓ X G)

/-- A total target row whose critical coordinate is `[id]` has actual old-source
rows with critical coordinate `ξ` on a measure-large set.  The row and all three
coordinates are read through the same representatives, so they belong to `X`.
The pointwise certificate then reads the measure slice of each source extender. -/
theoremₛ js_order_zero_total_row_source_critical_large_set_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (μOrdinal : M.IsOrdinal μ)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, Rd_entry_d frow B cert.p ∧ Rd_entry_d B row cert.F)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (rowMem : M.mem row A) (targetTag : Rd_triple_d row ν μ F)
    (sourceReadback : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀) :
    ∃ D, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      ∀ ξ, M.mem ξ D → ∃ r v G ℓ,
        M.IsOrdinal ξ ∧ M.mem ξ X ∧
        M.mem r A₀ ∧ M.mem r X ∧ M.mem v X ∧ M.mem G X ∧
        Rd_triple_d r v ξ G ∧ M.mem ξ ℓ ∧
        Nonempty (Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω ξ ℓ X G) := by
  obtain_dep ⟨D, hDU, hDX, hDμ, read⟩ :=
    js_order_zero_total_row_image_archive_large_set_l Z owner cert collapse realizer hU
      archiveEdge rowMem hrowG hνG hFG rowValue νValue FValue targetTag
  have hrowFn : Fn0_d μ X frow := ((cert.stage.functions frow).mp hrowG).2
  have hνFn : Fn0_d μ X fν := ((cert.stage.functions fν).mp hνG).2
  have hFFn : Fn0_d μ X fF := ((cert.stage.functions fF).mp hFG).2
  refine ⟨D, hDU, hDX, hDμ, ?_⟩
  intro ξ hξ
  have hξμ := hDμ ξ hξ
  have hξX : M.mem ξ X := owner.transitive μ owner.cardinal_mem ξ hξμ
  have hξOrdinal : M.IsOrdinal ξ := μOrdinal.mem hξμ
  obtain_dep ⟨r, hrX, hr⟩ := hrowFn.2.1 ξ hξμ
  obtain_dep ⟨v, hvX, hv⟩ := hνFn.2.1 ξ hξμ
  obtain_dep ⟨G, hGX, hG⟩ := hFFn.2.1 ξ hξμ
  obtain_dep ⟨hrA₀, triple⟩ := read ξ hξ r v G hr hv hG
  obtain_dep ⟨ℓξ, hξℓ, hdata⟩ := sourceReadback ξ r v G hrA₀ triple
  exact ⟨r, v, G, ℓξ, hξOrdinal, hξX, hrA₀, hrX, hvX, hGX, triple, hξℓ, hdata⟩

/-- Read the actual original index and measure slice from the source rows above.
The edge `a → V` in `G` and the index certificate `Ei_d ω ℓ a` are fields of the
same singleton coordinate datum; no second row or second extender is chosen. -/
theoremₛ js_order_zero_total_row_source_measure_edge_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (μOrdinal : M.IsOrdinal μ)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, Rd_entry_d frow B cert.p ∧ Rd_entry_d B row cert.F)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (rowMem : M.mem row A) (targetTag : Rd_triple_d row ν μ F)
    (sourceReadback : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀) :
    ∃ D, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      ∀ ξ, M.mem ξ D → ∃ r v G ℓ a V,
        M.IsOrdinal ξ ∧ M.mem ξ X ∧
        M.mem r A₀ ∧ M.mem r X ∧ M.mem v X ∧ M.mem G X ∧
        Rd_triple_d r v ξ G ∧ M.mem ξ ℓ ∧
        Ei_d ω ℓ a ∧ Rd_entry_d a V G := by
  obtain_dep ⟨D, hDU, hDX, hDμ, read⟩ :=
    js_order_zero_total_row_source_critical_large_set_l Z owner μOrdinal cert collapse
      realizer hU archiveEdge hrowG hνG hFG rowValue νValue FValue rowMem targetTag sourceReadback
  refine ⟨D, hDU, hDX, hDμ, ?_⟩
  intro ξ hξ
  obtain_dep ⟨r, v, G, ℓ, _hξOrdinal, _hξX, hrA₀, _hrX, _hvX, _hGX,
    triple, hξℓ, hdata⟩ := read ξ hξ
  obtain_dep ⟨data⟩ := hdata
  exact ⟨r, v, G, ℓ, data.a, data.V, _hξOrdinal, _hξX, hrA₀, _hrX, _hvX, _hGX,
    triple, hξℓ, data.index, data.measure⟩

/-- Concrete order-zero consumer: any pointwise avoidance of the read-back
source measure edges excludes the original total row.  The large set and the
chosen source point come from the same selected ultrafilter. -/
theoremₛ js_order_zero_total_row_source_measure_excludes_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (μOrdinal : M.IsOrdinal μ)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : M.mem U X)
    (archiveEdge : Rd_entry_d A₀ A j)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, Rd_entry_d frow B cert.p ∧ Rd_entry_d B row cert.F)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (rowMem : M.mem row A) (targetTag : Rd_triple_d row ν μ F)
    (_family : Em_source_d ω μ ℓ X F)
    (sourceReadback : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀)
    (avoid : ∀ ξ r v G ℓ a V,
      M.mem ξ μ → M.mem r A₀ → Rd_triple_d r v ξ G →
      M.mem ξ ℓ → Ei_d ω ℓ a → Rd_entry_d a V G → False) :
    False := by
  obtain_dep ⟨D, hDU, _hDX, _hDμ, read⟩ :=
    js_order_zero_total_row_source_measure_edge_l Z owner μOrdinal cert collapse realizer hU
      archiveEdge hrowG hνG hFG rowValue νValue FValue rowMem targetTag sourceReadback
  obtain_dep ⟨ξ, hξ⟩ := cert.ultra.proper D hDU
  have hξμ := cert.ultra.base.bounds D hDU ξ hξ
  obtain_dep ⟨r, v, G, ℓ, a, V, _hξOrdinal, _hξX, hrA₀, _hrX, _hvX, _hGX,
    triple, hξℓ, index, measure⟩ := read ξ hξ
  exact avoid ξ r v G ℓ a V hξμ hrA₀ triple hξℓ index measure

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
