import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroCriticalCoordinateMeasureReadback
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredFiniteSupportRealization


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The singleton support code consists of the one pair with coordinates `0, ξ`. -/
def Js_order_zero_singleton_index_d (zero ξ a : M.Domain) : Prop :=
  (∃ p, M.mem p a ∧ KPair_d M p zero ξ) ∧
    ∀ p, M.mem p a → KPair_d M p zero ξ

include Z in
private theoremₛ js_order_zero_singleton_index_unique_l
    {zero ξ a b : M.Domain}
    (ha : Js_order_zero_singleton_index_d zero ξ a)
    (hb : Js_order_zero_singleton_index_d zero ξ b) : a = b := by
  obtain_dep ⟨p, hp, hpair⟩ := ha.1
  obtain_dep ⟨q, hq, hqpair⟩ := hb.1
  apply Z.1.eq_of_same_members a b
  intro t
  exact ⟨fun ht => kpair_unique_l M Z.1 hqpair (ha.2 t ht) ▸ hq,
    fun ht => kpair_unique_l M Z.1 hpair (hb.2 t ht) ▸ hp⟩

private theoremₛ js_order_zero_singleton_original_index_l
    {ω ξ ℓ X G zero : M.Domain} (hω : M.IsOmega ω)
    (empty : ∀ z, ¬ M.mem z zero)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω ξ ℓ X G) :
    Js_order_zero_singleton_index_d zero ξ data.a := by
  have oneOrdinal := (hω.isOrdinal (ZF.modelsKP Z)).mem data.one_mem
  have dataEmpty z (hz : M.mem z data.zero) : False := by
    have hzOne := oneOrdinal.transitive data.zero data.zero_mem z hz
    have hzEq := data.singleton z hzOne
    exact KP.mem_irrefl_d (ZF.modelsKP Z) data.zero (hzEq ▸ hz)
  have zeroEq : data.zero = zero := Z.1.eq_of_same_members _ _ fun z =>
    ⟨fun hz => (dataEmpty z hz).elim, fun hz => (empty z hz).elim⟩
  have hzeroξ : Rd_entry_d zero ξ data.a := zeroEq ▸ data.support_zero
  obtain_dep ⟨p, hpPair, hp⟩ := hzeroξ
  refine ⟨⟨p, hp, hpPair⟩, ?_⟩
  intro q hq
  obtain_dep ⟨i, hi, x, _, hpair⟩ := data.support.1 q hq
  have hiEq : i = zero := (data.singleton i hi).trans zeroEq
  subst i
  have hxEq : x = ξ :=
    (fn0_function_l (ZF.modelsKP Z) data.support).1.2 zero x ξ ⟨q, hpair, hq⟩ ⟨p, hpPair, hp⟩
  exact hxEq ▸ hpair

/-- Reading the original extender column and its canonical singleton edge
defines the source graph. Each output also carries the original archive row
and the pointwise support certificate from which the edge came. -/
structure Js_order_zero_internal_measure_graph_d
    (I : kpair_convention_l.Interpretation M) (zero ω X D A₀ frow fν fF graph : M.Domain) : Prop where
  member : M.mem graph X
  function : Fn0_d D X graph
  edges : ∀ ξ V, Rd_entry_d ξ V graph ↔
    M.mem ξ D ∧ ∃ G a, Rd_entry_d ξ G fF ∧
      Js_order_zero_singleton_index_d zero ξ a ∧ Rd_entry_d a V G
  source : ∀ ξ V, Rd_entry_d ξ V graph → ∃ r v G ℓ,
    Rd_entry_d ξ r frow ∧ Rd_entry_d ξ v fν ∧ Rd_entry_d ξ G fF ∧
    M.mem r A₀ ∧ Rd_triple_d r v ξ G ∧ M.mem ξ ℓ ∧
    ∃ data : Js_order_zero_singleton_coordinate_data_d I ω ξ ℓ X G, data.V = V

/-- Separate the functional relation on the given common domain. Three
unions of the extender column's value bound contain the arguments and values
of all the original extender edges used by the formula. -/
theoremₛ js_order_zero_source_measure_graph_on_l
    {ω μ K X R D A₀ frow fν fF : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hDX : M.mem D X) (hDμ : M.MemberSubset D μ)
    (hrowFn : Fn0_d μ X frow) (hνFn : Fn0_d μ X fν) (hFFn : Fn0_d μ X fF)
    (hfFX : M.mem fF X)
    (archive : ∀ ξ, M.mem ξ D → ∀ r v G,
      Rd_entry_d ξ r frow → Rd_entry_d ξ v fν → Rd_entry_d ξ G fF →
      M.mem r A₀ ∧ Rd_triple_d r v ξ G)
    (sourceReadback : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀)
    (measureFunctional : ∀ ξ r v G, M.mem r A₀ → Rd_triple_d r v ξ G →
      ∀ a V W, Rd_entry_d a V G → Rd_entry_d a W G → V = W) :
    ∃ zero graph, (∀ z, ¬ M.mem z zero) ∧
      Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph := by
  obtain_dep ⟨_, model⟩ := owner.code
  obtain_dep ⟨zero, empty, hzeroω⟩ := owner.omega.1.1
  have hzeroX := owner.transitive ω owner.omega_mem zero hzeroω
  obtain_dep ⟨C, hCX, boundC⟩ := js_source_value_envelope_l Z owner hfFX
  have hFFC : Fn0_d μ C fF := hFFn.retarget_l boundC
  obtain_dep ⟨column, restricted⟩ := res0_exists_l (ZF.modelsKP Z) fF D C
  have hcolumnX := js_order_zero_source_restriction_mem_l Z owner.omega owner.transitive
    model owner.theory hDX hCX hfFX restricted
  have columnRead ξ G : Rd_entry_d ξ G column ↔ M.mem ξ D ∧ Rd_entry_d ξ G fF :=
    (res0_restriction_l (ZF.modelsKP Z) hFFC restricted).2 ξ G
  have algebra := owner.algebra_l (ZF.modelsKP Z)
  obtain_dep ⟨T, hTX, readT⟩ := algebra.union C hCX
  obtain_dep ⟨P, hPX, readP⟩ := algebra.union T hTX
  obtain_dep ⟨B, hBX, readB⟩ := algebra.union P hPX
  have boundEdge {G a V : M.Domain} (hGC : M.mem G C) (measure : Rd_entry_d a V G) :
      M.mem a B ∧ M.mem V B := by
    obtain_dep ⟨p, hpair, hpG⟩ := measure
    have hpT := (readT p).mpr ⟨G, hGC, hpG⟩
    have contain x (hx : x = a ∨ x = V) : M.mem x B := by
      obtain_dep ⟨t, htp, hxt⟩ := (kpair_union_l M hpair x).mpr hx
      exact (readB x).mpr ⟨t, (readP t).mpr ⟨p, hpT, htp⟩, hxt⟩
    exact ⟨contain a (Or.inl rfl), contain V (Or.inr rfl)⟩
  have dataAt ξ (hξD : M.mem ξ D) G (hξG : Rd_entry_d ξ G fF) :
      ∃ r v ℓ, Rd_entry_d ξ r frow ∧ Rd_entry_d ξ v fν ∧
        M.mem r A₀ ∧ Rd_triple_d r v ξ G ∧ M.mem ξ ℓ ∧
        Nonempty (Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω ξ ℓ X G) := by
    obtain_dep ⟨r, _, hr⟩ := hrowFn.2.1 ξ (hDμ ξ hξD)
    obtain_dep ⟨v, _, hv⟩ := hνFn.2.1 ξ (hDμ ξ hξD)
    obtain_dep ⟨hrA₀, htag⟩ := archive ξ hξD r v G hr hv hξG
    obtain_dep ⟨ℓ, hξℓ, data⟩ := sourceReadback ξ r v G hrA₀ htag
    exact ⟨r, v, ℓ, hr, hv, hrA₀, htag, hξℓ, data⟩

  let ρ : Env M 4 := ⟨Fin.cases C (Fin.cases B (Fin.cases column (fun _ => zero))),
    fun _ => zero⟩
  let φ : BinarySchema 4 := { code := closedₛ
    (Formula.existsMem (.bound 2) (Formula.existsMem (.bound 4)
      (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 6))
        (.conj (rd_entry0_m .newest (.bound 2) (.bound 1))
          (.conj (Formula.existsMem .newest (kpair0_m .newest (.bound 8) (.bound 4)))
            (Formula.forallMem .newest (kpair0_m .newest (.bound 8) (.bound 4)))))))) }
  have delta : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.conj (.existsMem _ (kpair0_delta_l ..))
        (.forallMem _ (kpair0_delta_l ..))))))
  have sat ξ V : φ.denote ρ ξ V ↔ ∃ G, M.mem G C ∧ ∃ a, M.mem a B ∧
      Rd_entry_d ξ G column ∧ Rd_entry_d a V G ∧
        Js_order_zero_singleton_index_d zero ξ a := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, kpair0_sat_l Z.1, Js_order_zero_singleton_index_d]
    rfl
  have params : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hCX (Fin.cases hBX (Fin.cases hcolumnX (fun _ => hzeroX)))
  obtain_dep ⟨graph, hgX, rel, spec⟩ := sc_relation_source_l Z
    owner.omega owner.transitive model owner.theory φ delta ρ params hDX hBX
  have edges ξ V : Rd_entry_d ξ V graph ↔
      M.mem ξ D ∧ ∃ G a, Rd_entry_d ξ G fF ∧
        Js_order_zero_singleton_index_d zero ξ a ∧ Rd_entry_d a V G := by
    constructor
    · intro h
      obtain_dep ⟨hξD, _, form⟩ := (spec ξ V).mp h
      obtain_dep ⟨G, _, a, _, hcol, measure, canonical⟩ := (sat ξ V).mp form
      exact ⟨hξD, G, a, ((columnRead ξ G).mp hcol).2, canonical, measure⟩
    · rintro ⟨hξD, G, a, hξG, canonical, measure⟩
      have hGC := boundC ξ G hξG
      obtain ⟨haB, hVB⟩ := boundEdge hGC measure
      exact (spec ξ V).mpr ⟨hξD, hVB, (sat ξ V).mpr
        ⟨G, hGC, a, haB, (columnRead ξ G).mpr ⟨hξD, hξG⟩, measure, canonical⟩⟩
  have total ξ (hξD : M.mem ξ D) : ∃ V, M.mem V B ∧ Rd_entry_d ξ V graph := by
    obtain_dep ⟨G, _, hξG⟩ := hFFC.2.1 ξ (hDμ ξ hξD)
    obtain_dep ⟨_, _, _, _, _, _, _, _, ⟨data⟩⟩ := dataAt ξ hξD G hξG
    have canonical := js_order_zero_singleton_original_index_l Z owner.omega empty data
    have h := (edges ξ data.V).mpr ⟨hξD, G, data.a, hξG, canonical, data.measure⟩
    exact ⟨data.V, ((spec ξ data.V).mp h).2.1, h⟩
  have functional ξ V W (hV : Rd_entry_d ξ V graph) (hW : Rd_entry_d ξ W graph) :
      V = W := by
    obtain_dep ⟨hξD, G, a, hξG, ha, measure⟩ := (edges ξ V).mp hV
    obtain_dep ⟨_, H, b, hξH, hb, measure'⟩ := (edges ξ W).mp hW
    have hGH := (fn0_function_l (ZF.modelsKP Z) hFFn).1.2 ξ G H hξG hξH
    have hab := js_order_zero_singleton_index_unique_l Z ha hb
    subst H b
    obtain_dep ⟨r, v, _, _, _, hr, tag, _, _⟩ := dataAt ξ hξD G hξG
    exact measureFunctional ξ r v G hr tag a V W measure measure'
  have fn : Fn0_d D B graph := fn0_of_function_l (ZF.modelsKP Z)
    ⟨⟨rel, functional⟩, fun ξ => ⟨fun hξ => (total ξ hξ).imp (fun _ => And.right),
      fun ⟨V, hV⟩ => ((spec ξ V).mp hV).1⟩, total⟩
  refine ⟨zero, graph, empty, hgX, fn.mono_target_l (owner.transitive B hBX), edges, ?_⟩
  intro ξ V hV
  obtain_dep ⟨hξD, G, a, hξG, ha, measure⟩ := (edges ξ V).mp hV
  obtain_dep ⟨r, v, ℓ, hr, hv, hrA₀, tag, hξℓ, ⟨data⟩⟩ := dataAt ξ hξD G hξG
  have canonical := js_order_zero_singleton_original_index_l Z owner.omega empty data
  have haEq : a = data.a := js_order_zero_singleton_index_unique_l Z ha canonical
  subst a
  have hVEq := measureFunctional ξ r v G hrA₀ tag data.a data.V V data.measure measure
  exact ⟨r, v, G, ℓ, hr, hv, hξG, hrA₀, tag, hξℓ, data, hVEq⟩

/-- Apply the internal selection directly to the archive Łoś domain used in
the pointwise readback, keeping the original archive and representatives. -/
theoremₛ js_order_zero_total_row_source_measure_graph_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F : M.Domain}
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
    (sourceReadback : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀)
    (measureFunctional : ∀ ξ r v G, M.mem r A₀ → Rd_triple_d r v ξ G →
      ∀ a V W, Rd_entry_d a V G → Rd_entry_d a W G → V = W) :
    ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      (∀ z, ¬ M.mem z zero) ∧
      Js_order_zero_internal_measure_graph_d (kp_pair_l (ZF.modelsKP Z)) zero ω X D A₀ frow fν fF graph := by
  obtain_dep ⟨D, hDU, hDX, hDμ, archive⟩ :=
    js_order_zero_total_row_image_archive_large_set_l Z owner cert collapse realizer hU
      archiveEdge rowMem hrowG hνG hFG rowValue νValue FValue targetTag
  obtain_dep ⟨hfFX, hFFn⟩ := (cert.stage.functions fF).mp hFG
  obtain_dep ⟨zero, graph, empty, selection⟩ :=
    js_order_zero_source_measure_graph_on_l Z owner hDX hDμ
      ((cert.stage.functions frow).mp hrowG).2 ((cert.stage.functions fν).mp hνG).2
      hFFn hfFX archive sourceReadback measureFunctional
  exact ⟨D, zero, graph, hDU, hDX, hDμ, empty, selection⟩

/-- Consume the internally selected measure edge at a point of the same
ultrafilter-large domain. The source obstruction can inspect the graph as an
actual source set and applies to the original archive row read from it. -/
theoremₛ js_order_zero_total_row_internal_measure_excludes_l
    {ω μ K X R U Y A₀ A j frow fν fF row ν F : M.Domain}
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
    (sourceReadback : Js_order_zero_pointwise_source_measure_readback_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀)
    (measureFunctional : ∀ ξ r v G, M.mem r A₀ → Rd_triple_d r v ξ G →
      ∀ a V W, Rd_entry_d a V G → Rd_entry_d a W G → V = W)
    (avoid : ∀ D graph ξ r v G ℓ a V, M.mem D U → M.mem D X → M.mem graph X →
      Fn0_d D X graph → M.mem ξ D → M.mem ξ μ → Rd_entry_d ξ V graph →
      M.mem r A₀ → Rd_triple_d r v ξ G → M.mem ξ ℓ →
      Ei_d ω ℓ a → Rd_entry_d a V G → False) : False := by
  obtain_dep ⟨D, _, graph, hDU, hDX, hDμ, _, selection⟩ :=
    js_order_zero_total_row_source_measure_graph_l Z owner cert collapse realizer hU
      archiveEdge hrowG hνG hFG rowValue νValue FValue rowMem targetTag
      sourceReadback measureFunctional
  obtain_dep ⟨ξ, hξD⟩ := cert.ultra.proper D hDU
  obtain_dep ⟨V, _, hV⟩ := selection.function.2.1 ξ hξD
  obtain_dep ⟨r, v, G, ℓ, _, _, _, hr, tag, hξℓ, data, hVEq⟩ :=
    selection.source ξ V hV
  exact avoid D graph ξ r v G ℓ data.a V hDU hDX selection.member selection.function
    hξD (hDμ ξ hξD) hV hr tag hξℓ data.index (hVEq ▸ data.measure)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
