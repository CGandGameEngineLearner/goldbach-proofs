import YesMetaZFC.Model.SetTheory.ReducedPower.DeltaImage
import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTruncatedRowProvenance


/-! # Total-row coordinate transfer through the actual order-zero quotient

The producer uses bounded Łoś for the genuine target triple.  Its critical
coordinate is represented by the identity class at the seed, so a source point
`ξ` is read back as the source label `ξ`, not as a constant preimage of `μ`.
The later provenance theorem consumes a targeted actual row edge; it does not
assert pointwise image coverage of the truncated sequence. -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Transfer the three coordinates of an actual total row through the selected
quotient and its bounded collapse.  The conclusion is a measure-large set on
which every choice of source coordinate values gives a genuine source triple
whose critical label is the same source point. -/
theoremₛ js_order_zero_total_row_coordinate_large_set_l
    {ω μ K X R U Y frow fν fF row ν F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G)
    (hFG : M.mem fF cert.G)
    (rowValue : ∃ B, Rd_entry_d frow B cert.p ∧ Rd_entry_d B row cert.F)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (targetTag : Rd_triple_d row ν μ F) :
    ∃ A, M.mem A U ∧ M.mem A X ∧ M.MemberSubset A μ ∧
      ∀ ξ, M.mem ξ A → ∀ r v g,
        Rd_entry_d ξ r frow → Rd_entry_d ξ v fν → Rd_entry_d ξ g fF →
        Rd_triple_d r v ξ g := by
  obtain_dep ⟨c, sourceCode⟩ := owner.code
  have relChange (f g : M.Domain) :
      Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U cert.E f g ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g := by
    constructor
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A, hAU, fun ξ hξ => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hfx, hgy, hxy⟩ := hA ξ hξ
      exact ⟨x, hx, y, hy, hfx, hgy,
        (sourceCode.2 x y).mpr ⟨hx, hy,
          ((cert.stage.membership x y).mp hxy).2.2⟩⟩
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A, hAU, fun ξ hξ => ?_⟩
      obtain_dep ⟨x, hx, y, hy, hfx, hgy, hxy⟩ := hA ξ hξ
      exact ⟨x, hx, y, hy, hfx, hgy,
        (cert.stage.membership x y).mpr ⟨hx, hy,
          ((sourceCode.2 x y).mp hxy).2.2⟩⟩
  have modelR : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) μ X U R cert.c cert.G cert.p cert.C cert.T := {
    map := cert.stage.model.map
    code := cert.stage.model.code
    relation := by
      intro f g B E hf hg
      exact (cert.stage.model.relation f g B E hf hg).trans (relChange f g)
  }
  obtain_dep ⟨d, S, targetModel, readS⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨μ, (cert.collapse_function.bound_l cert.identity_value).2⟩
  have targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S := ⟨targetModel, readS⟩
  have collapseMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cert.c d cert.C Y cert.F :=
    js_order_zero_measured_collapse_smap_l Z owner.omega
      cert.stage.model.code targetModel readS collapse
  let φ : Formula 1 4 :=
    rd_triple0_m .newest (.bound 1) (.bound 2) (.bound 3)
  have hφ : φ.FreeClosed := by
    simp -implicitDefEqProofs [φ, rd_triple0_m]
    exact ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,
      kpair0_m_freeClosed _ _ _ rfl rfl rfl⟩
  let f : Fin 4 → M.Domain :=
    Fin.cases frow (Fin.cases fν (Fin.cases cert.id.graph (fun _ => fF)))
  let ρ : Env M 4 :=
    ⟨Fin.cases row (Fin.cases ν (Fin.cases μ (fun _ => F))), fun _ => row⟩
  have hidG : M.mem cert.id.graph cert.G :=
    (cert.stage.functions cert.id.graph).mpr ⟨cert.id.member, cert.id.function⟩
  have hf : ∀ i, M.mem (f i) cert.G :=
    Fin.cases hrowG (Fin.cases hνG (Fin.cases hidG (fun _ => hFG)))
  have values : ∀ i, ∃ B, Rd_entry_d (f i) B cert.p ∧
      Rd_entry_d B (ρ.bound i) cert.F :=
    Fin.cases rowValue (Fin.cases νValue
      (Fin.cases ⟨cert.a, cert.ida, cert.identity_value⟩ (fun _ => FValue)))
  have targetSat : Formula.satisfies ρ φ :=
    (rd_triple0_sat_l Z.1 ρ .newest (.bound 1) (.bound 2) (.bound 3)).mpr targetTag
  have los := (rs_delta_image_l Z owner.omega owner.transitive sourceCode
    owner.theory (Sc_collection_d.uniform_l (kp_pair_l (ZF.modelsKP Z)) owner.collection owner.cardinal_small)
    owner.cardinal_mem cert.ultra cert.stage.functions modelR cert.transitive
    targetCode collapseMap φ hφ
    (rd_triple0_delta_l .newest (.bound 1) (.bound 2) (.bound 3))
    f hf ρ values).mp targetSat
  obtain_dep ⟨A, hAX, hAU, hAμ, hholds⟩ := los
  refine ⟨A, hAU, hAX, hAμ, ?_⟩
  intro ξ hξA r v g hξr hξv hξg
  have hξμ := hAμ ξ hξA
  let η : Env M 4 :=
    ⟨Fin.cases r (Fin.cases v (Fin.cases ξ (fun _ => g))), fun _ => r⟩
  have hentries : ∀ i, Rd_entry_d ξ (η.bound i) (f i) :=
    Fin.cases hξr (Fin.cases hξv
      (Fin.cases (cert.identity ξ hξμ) (fun _ => hξg)))
  have hsat := hholds ξ hξA η hentries
  exact (rd_triple0_sat_l Z.1 η .newest (.bound 1) (.bound 2) (.bound 3)).mp hsat

/-- Conditional provenance for one actual target row.  The targeted row edge
is supplied here; producing that edge from the genuine Ω-truncation remains a
separate obligation. -/
theoremₛ js_order_zero_total_row_provenance_of_actual_row_edge_l
    {ω μ K X R U Y A₀ j row₀ fν fF row ν F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hμ : M.IsOrdinal μ) (hrow₀ : M.mem row₀ A₀)
    (rowImage : Rd_entry_d row₀ row j)
    (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (targetTag : Rd_triple_d row ν μ F) :
    Js_order_zero_actual_row_provenance_d A₀ j row := by
  obtain_dep ⟨_hrowX, Brow, hrowConst, hBrow⟩ :=
    (realizer row₀ row).mp rowImage
  obtain_dep ⟨frow, hfrowB, hfrowConst⟩ := hrowConst
  have hfrowG : M.mem frow cert.G :=
    cert.stage.model.map.projection.input_mem_of_pairMember hfrowB
  obtain_dep ⟨A, hAU, _hAX, hAμ, hholds⟩ :=
    js_order_zero_total_row_coordinate_large_set_l Z owner cert collapse
      hfrowG hνG hFG ⟨Brow, hfrowB, hBrow⟩ νValue FValue targetTag
  have hνFn : Fn0_d μ X fν := ((cert.stage.functions fν).mp hνG).2
  have hFFn : Fn0_d μ X fF := ((cert.stage.functions fF).mp hFG).2
  obtain_dep ⟨ξ, hξ⟩ := cert.ultra.proper A hAU
  have hξμ := hAμ ξ hξ
  obtain_dep ⟨v, _hvX, hξv⟩ := hνFn.2.1 ξ hξμ
  obtain_dep ⟨g, _hgX, hξg⟩ := hFFn.2.1 ξ hξμ
  have hξrow₀ := hfrowConst ξ hξμ
  exact ⟨row₀, v, ξ, g, hrow₀,
    hholds ξ hξ row₀ v g hξrow₀ hξv hξg, hμ.mem hξμ, rowImage⟩

/-- The real 4.2(c) consumer of the conditional provenance producer. -/
theoremₛ js_order_zero_total_row_provenance_excludes_l
    {ω μ K X R U Y c d S A₀ j κ' L F₀ row₀ fν fF row ν F : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F₀ c d j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hμ : M.IsOrdinal μ) (hrow₀ : M.mem row₀ A₀)
    (hA₀X : ∀ row, M.mem row A₀ → M.mem row X)
    (rowImage : Rd_entry_d row₀ row j)
    (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (νValue : ∃ B, Rd_entry_d fν B cert.p ∧ Rd_entry_d B ν cert.F)
    (FValue : ∃ B, Rd_entry_d fF B cert.p ∧ Rd_entry_d B F cert.F)
    (targetTag : Rd_triple_d row ν μ F) : False := by
  exact js_order_zero_actual_row_provenance_excludes_l Z hω trX
    sourceCode targetCode actual crit hA₀X
    (js_order_zero_total_row_provenance_of_actual_row_edge_l Z owner cert collapse
      realizer hμ hrow₀ rowImage hνG hFG νValue FValue targetTag)
    targetTag

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
