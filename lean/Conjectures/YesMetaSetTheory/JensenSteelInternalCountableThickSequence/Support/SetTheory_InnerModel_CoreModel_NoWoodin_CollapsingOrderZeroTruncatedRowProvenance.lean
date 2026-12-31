import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredCoordinateFunctor
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableWeaselSelection


/-! # Targeted provenance for an actual Ω-truncated total row

This draft proves the seed-label quotient readback and consumes a targeted
source-row provenance certificate in the genuine 4.2(c) exclusion.  It does not
assert pointwise image coverage of the whole truncated sequence. -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Source provenance for one actual target row, not for the whole sequence. -/
def Js_order_zero_actual_row_provenance_d
    (A₀ j row : M.Domain) : Prop :=
  ∃ row₀ ν₀ ρ₀ G₀,
    M.mem row₀ A₀ ∧ Rd_triple_d row₀ ν₀ ρ₀ G₀ ∧
      M.IsOrdinal ρ₀ ∧ Rd_entry_d row₀ row j

/-- The remaining producer: every actual total witness has targeted provenance. -/
def Js_order_zero_actual_total_row_provenance_d
    (ω Y A₀ A j κ : M.Domain) : Prop :=
  ∀ ν row ℓ F, M.mem row A → Rd_triple_d row ν κ F →
    Em_source_d ω κ ℓ Y F →
    Js_order_zero_actual_row_provenance_d A₀ j row

/-- The label representative is the identity class at the seed, and the
corresponding original coordinate is the identity on a measure-large set. -/
def Js_order_zero_seed_label_readback_d
    (μ X U G p F C a b : M.Domain) : Prop :=
  ∃ f B f₀,
    M.mem a C ∧
    Rd_entry_d a μ F ∧ b = a ∧
    M.mem f G ∧ Fn0_d μ X f ∧
    (∀ ξ, M.mem ξ μ → Rd_entry_d ξ ξ f) ∧
    Rd_entry_d f a p ∧
    M.mem B U ∧ M.mem f₀ X ∧ Fn0_d μ X f₀ ∧
    (∀ ξ, M.mem ξ B → Rd_entry_d ξ ξ f₀) ∧
    Rp_eq_d X U f₀ f

/-- Read an actual target coordinate labelled by the measure through the same
selected quotient.  The finite-support data supplies the original coordinate;
the meet with `data.common` is the measure-large set on which it is the identity. -/
theoremₛ js_order_zero_measured_seed_coordinate_readback_l
    {ω μ K X R U Y μ' n a γ zero i b : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U cert.p cert.F cert.C n a γ zero)
    (ha : Fn0_d n cert.C a)
    (hi : M.mem i n) (hib : Rd_entry_d i b a) (hiμ : Rd_entry_d i μ γ) :
    ∃ f₀, Rd_entry_d i f₀ data.originals ∧
      (∃ B, M.mem B U ∧ M.MemberSubset B data.common ∧
        ∀ ξ, M.mem ξ B → Rd_entry_d ξ ξ f₀) ∧
      Js_order_zero_seed_label_readback_d μ X U cert.G cert.p cert.F cert.C cert.a b := by
  obtain_dep ⟨g, _full, hig, _hfullb, hbμ, _hgRead⟩ :=
    js_order_zero_measured_coordinate_target_realized_l Z cert data ha data.values_fn hi hib hiμ
  have ext := js_order_zero_stage_extensional_l Z owner owner.cardinal_mem cert.stage cert.ultra
  have hbSeed : b = cert.a :=
    wc_value_injective_l (ZF.modelsKP Z) (ZF.separates_l Z) cert.stage.wellFounded ext
      (cert.collapse_function.bound_l hbμ).1 (cert.collapse_function.bound_l cert.identity_value).1
      ⟨cert.F, cert.graph, hbμ⟩ ⟨cert.F, cert.graph, cert.identity_value⟩
  obtain_dep ⟨β, A, f₀, r, y, hβ, _hiA, hif₀, _hir, _hy, _hiy, _hby,
    hdata, _hgFn, _hgReadRep, _hagree⟩ := data.coordinate i hi g hig
  have hβb : β = b := (fn0_function_l (ZF.modelsKP Z) ha).1.2 i β b hβ hib
  subst β
  obtain_dep ⟨_hAU, _hzeroμ, _hrX, _hrFn, hf₀X, hf₀Fn, hf₀b,
    _hread, _heq, _hrb⟩ := hdata
  have hf₀id : Rp_eq_d X U f₀ cert.id.graph :=
    (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 cert.ultra.base cert.stage.model.map hf₀b cert.ida).mp hbSeed
  have equalOnMeasure := hf₀id
  obtain_dep ⟨Aeq, hAeq, hAgree⟩ := equalOnMeasure
  obtain_dep ⟨B, hBU, hBeq, hBcommon⟩ :=
    cert.ultra.base.meet Aeq data.common hAeq data.common_ultra
  have diagonals : ∀ ξ, M.mem ξ B → Rd_entry_d ξ ξ f₀ := by
    intro ξ hξB
    obtain_dep ⟨x, _, h₀, hid⟩ := hAgree ξ (hBeq ξ hξB)
    have hξμ := cert.ultra.base.bounds B hBU ξ hξB
    have hx : x = ξ := (fn0_function_l (ZF.modelsKP Z) cert.id.function).1.2 ξ x ξ hid (cert.identity ξ hξμ)
    exact hx ▸ h₀
  have haC : M.mem cert.a cert.C :=
    (cert.collapse_function.bound_l cert.identity_value).1
  have hidG : M.mem cert.id.graph cert.G :=
    (cert.stage.functions cert.id.graph).mpr ⟨cert.id.member, cert.id.function⟩
  exact ⟨f₀, hif₀, ⟨B, hBU, hBcommon, diagonals⟩, cert.id.graph, B, f₀,
    haC, cert.identity_value, hbSeed, hidG, cert.id.function, cert.identity, cert.ida,
    hBU, hf₀X, hf₀Fn, diagonals, hf₀id⟩

/-- A pointwise diagonal exclusion on a measure-large part of the actual
original coordinate excludes the critical label in the target tuple. -/
theoremₛ js_order_zero_measured_coordinate_excludes_seed_l
    {ω μ K X R U Y μ' n a γ zero i b f : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (data : Js_order_zero_measured_finite_support_realization_d
      Z μ μ' X U cert.p cert.F cert.C n a γ zero)
    (ha : Fn0_d n cert.C a) (hi : M.mem i n) (hib : Rd_entry_d i b a)
    (hif : Rd_entry_d i f data.originals)
    (avoid : ∃ A, M.mem A U ∧ ∀ ξ, M.mem ξ A → ¬ Rd_entry_d ξ ξ f) :
    ¬ Rd_entry_d i μ γ := by
  intro hiμ
  obtain_dep ⟨f₀, hif₀, ⟨B, hBU, _hBcommon, diagonal⟩, _label⟩ :=
    js_order_zero_measured_seed_coordinate_readback_l Z owner cert data ha hi hib hiμ
  have same : f₀ = f := (fn0_function_l (ZF.modelsKP Z) data.originals_fn).1.2 i f₀ f hif₀ hif
  subst f₀
  obtain_dep ⟨A, hAU, noDiagonal⟩ := avoid
  obtain_dep ⟨C, hCU, hCA, hCB⟩ := cert.ultra.base.meet A B hAU hBU
  obtain_dep ⟨ξ, hξ⟩ := cert.ultra.proper C hCU
  exact noDiagonal ξ (hCA ξ hξ) (diagonal ξ (hCB ξ hξ))

/-- The actual 4.2(c) critical-point exclusion for one provenance certificate. -/
theoremₛ js_order_zero_actual_row_provenance_excludes_l
    {ω c d X R Y S A₀ j κ κ' L F row' ν' G' : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ')
    (hA₀X : ∀ row₀, M.mem row₀ A₀ → M.mem row₀ X)
    (provenance : Js_order_zero_actual_row_provenance_d A₀ j row')
    (targetTag : Rd_triple_d row' ν' κ G') : False := by
  have trY := actual.transitive_l Z targetCode.1
  have map := actual.elementary_l Z sourceCode.1 targetCode.1
  obtain_dep ⟨row₀, ν₀, ρ₀, G₀, hrow₀, sourceTag, ordTag, rowImage⟩ := provenance
  exact js_order_zero_triple_image_excludes_critical_l Z hω trX trY
    sourceCode targetCode map crit (hA₀X row₀ hrow₀)
    rowImage sourceTag ordTag targetTag

/-- Exclude every actual total witness once targeted provenance is supplied. -/
theoremₛ js_order_zero_actual_total_row_excludes_l
    {ω c d X R Y S A₀ A κ κ' L F j : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ')
    (hA₀X : ∀ row, M.mem row A₀ → M.mem row X)
    (provenance : Js_order_zero_actual_total_row_provenance_d ω Y A₀ A j κ) :
    ¬ Js_phalanx_sequence_total_d ω Y A κ := by
  rintro ⟨ν', row', ℓ', F', hrow', targetTag, family⟩
  exact js_order_zero_actual_row_provenance_excludes_l Z hω trX
    sourceCode targetCode actual crit hA₀X
    (provenance ν' row' ℓ' F' hrow' targetTag family) targetTag

/-- Package the targeted exclusion as the exact 4.2(c) predicate. -/
theoremₛ js_order_zero_actual_total_row_stable_at_l
    {ω Ω a α T Q G E Applied Degrees N L D Seq i c d X R Y S A₀ A K' γ κ κ' F j : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (sequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq)
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (targetSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ')
    (iRow : Rd_entry_d i d Q) (code : KPair_d M d Y S)
    (seqRow : Rd_entry_d i A Seq)
    (largest : Js_phalanx_largest_cardinal_d Z Y γ)
    (inside : Js_internal_cofinality_d Y κ γ)
    (hA₀X : ∀ row, M.mem row A₀ → M.mem row X)
    (provenance : Js_order_zero_actual_total_row_provenance_d ω Y A₀ A j κ) :
    Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq i := by
  have excluded := js_order_zero_actual_total_row_excludes_l Z hω trX
    sourceCode targetCode actual crit hA₀X provenance
  intro c' X' R' A' γ' θ iRow' code' seqRow' _ largest' inside'
  have cd : c' = d := tree.models.2 i c' d iRow' iRow
  subst c'
  obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M code' code
  have Aeq : A' = A := sequences.2 i A' A seqRow' seqRow
  subst A'
  have γeq : γ' = γ :=
    (Js_phalanx_largest_cardinal_d.unique_l Z targetSource largest largest').symm
  subst γ'
  have θeq : θ = κ := Js_internal_cofinality_d.unique_l Z inside' inside
  subst θ
  exact excluded


end YesMetaZFC.SetTheory.InnerModel.NoWoodin
