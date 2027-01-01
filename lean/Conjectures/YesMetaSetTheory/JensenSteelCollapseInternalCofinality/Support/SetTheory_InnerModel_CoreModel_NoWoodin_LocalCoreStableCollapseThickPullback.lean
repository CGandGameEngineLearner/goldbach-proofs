import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullEqualsDef
import YesMetaZFC.SetTheory.FunctionImage
import YesMetaZFC.SetTheory.Ideal.Club


/-! # 定值厚壳在同一坍塌逆图中的原像

取 `js_thick_collapsing_height_l` 给出的真实强厚种子 `Γ` 和同一逆图 `j`。
把 `Γ` 沿 `j` 拉回到 `Ω`，证明该原像仍在 `B` 中、无界，且其实际 `j` 像
恰好是 `Γ`。这一步只使用原载体的厚性、规范坍塌和高度，不输入 `B` 的厚性、
`τ ⊆ Def^B` 或同一坍塌的全初段固定性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

section Collapsing

variable (V : M.Models ZFC)

/-- 真实定值厚壳沿同一逆坍塌的原像精确等于 `Γ`，并在 `Ω` 中无界。 -/
theoremₛ js_thick_collapsing_seed_pullback_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q Γ H B F j e R',
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧ (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧ Ra_height_d Ω B ∧
      ∃ ΓB, M.MemberSubset ΓB Ω ∧ M.MemberSubset ΓB B ∧
        Oc_unbounded_d Ω ΓB ∧ Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ ∧
        (∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j) := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull,
    trace, trB, collapse, reverse, target, map, heightB, _unique⟩ :=
    js_thick_collapsing_height_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src largest
      model graph skolem labels rows
  have ΓΩ : M.MemberSubset Γ Ω := fun a ha => strong.1.1 a ha
  have ΓQ : M.MemberSubset Γ Q := by
    intro a ha
    exact (trace a (ΓΩ a ha)).mp (hull.1 a ha)
  have preimage {a : M.Domain} (haΓ : M.mem a Γ) :
      ∃ b, M.mem b Ω ∧ Rd_entry_d b a j := by
    have haΩ := ΓΩ a haΓ
    obtain_dep ⟨b, hbB, hF⟩ := collapse.function.2.1 a (ΓQ a haΓ)
    have hba : Rd_entry_d b a j := (reverse a b).mpr hF
    have oa : M.IsOrdinal a := regularΩ.isCardinal.1.mem haΩ
    have ob : M.IsOrdinal b :=
      (mc_value_ordinal_bound_l (ZF.models_kpi_l (ZFC.models_zf_l V)) oa
        (collapse.toMc_map_d.canonical_l (ZF.models_kpi_l (ZFC.models_zf_l V)) trB hF)).1
    exact ⟨b, (heightB b).mpr ⟨hbB, ob⟩, hba⟩
  obtainₛ ΓB, read := ⟪b ∈ Ω | ∃ a ∈ Γ, Rd_entry_d(b, a, j)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have ΓBΩ : M.MemberSubset ΓB Ω := fun b hb => ((read b).mp hb).1
  have ΓBB : M.MemberSubset ΓB B := fun b hb => ((heightB b).mp (ΓBΩ b hb)).1
  have image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ := by
    intro a
    constructor
    · intro haΓ
      obtain_dep ⟨b, hbΩ, hba⟩ := preimage haΓ
      exact ⟨b, (read b).mpr ⟨hbΩ, a, haΓ, hba⟩, hba⟩
    · rintro ⟨b, hbΓB, hba⟩
      obtain_dep ⟨a', ha'Γ, hba'⟩ := ((read b).mp hbΓB).2
      have same : a' = a := map.1.1.1.2 b a' a hba' hba
      exact same ▸ ha'Γ
  have unbounded : Oc_unbounded_d Ω ΓB := by
    intro β hβΩ
    have hβdata := (heightB β).mp hβΩ
    obtain_dep ⟨q, _hqX, hβq⟩ := map.1.1.2.2 β hβdata.1
    have hqQ : M.mem q Q := by
      have hqβ : Rd_entry_d q β F := (reverse q β).mp hβq
      exact (collapse.function.bound_l hqβ).1
    have oq : M.IsOrdinal q :=
      map.ordinal_l (ZFC.models_zf_l V) hω trB src.transitive target model hβq hβdata.2
    have hqΩ : M.mem q Ω := (height q).mpr ⟨((definition q).mp hqQ).1, oq⟩
    obtain_dep ⟨a, haΓ, hqa⟩ := strong.1.2.1 q hqΩ
    obtain_dep ⟨b, hbΩ, hba⟩ := preimage haΓ
    have ob : M.IsOrdinal b := ((heightB b).mp hbΩ).2
    have hβb : M.mem β b := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) hβdata.2 ob with same | hβb | hbβ
      · subst b
        have haq : a = q := map.1.1.1.2 β a q hba hβq
        exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) q (haq ▸ hqa)).elim
      · exact hβb
      · have haq : M.mem a q :=
          (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target model map hba hβq).mp hbβ
        have oa := regularΩ.isCardinal.1.mem (ΓΩ a haΓ)
        exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) a (oa.transitive q hqa a haq)).elim
    exact ⟨b, (read b).mpr ⟨hbΩ, a, haΓ, hba⟩, hβb⟩
  exact ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, ΓB, ΓBΩ, ΓBB, unbounded, image, read⟩

/-- 低序数捕获的正向生产步骤：每个 `β < Ω` 都有 `Γ` 中更高的逆像点。 -/
theoremₛ js_thick_collapsing_low_ordinal_witness_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ Q Γ B F j, Mc_iso_d Q B F ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.TransitiveSet B ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      ∀ β, M.mem β Ω → ∃ b a, M.mem b Ω ∧ M.mem a Γ ∧
        Rd_entry_d b a j ∧ M.mem β b := by
  obtain_dep ⟨_, Q, Γ, _, B, F, j, _, _, _, _, strong, _, _, _, trB, collapse, reverse, _, _, _,
    ΓB, ΓBΩ, _, unbounded, _, read⟩ :=
    js_thick_collapsing_seed_pullback_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src
      largest model graph skolem labels rows
  exact ⟨Q, Γ, B, F, j, collapse, strong, trB, reverse, fun β hβΩ => by
    obtain_dep ⟨b, hbΓB, hβb⟩ := unbounded β hβΩ
    obtain_dep ⟨a, haΓ, hba⟩ := ((read b).mp hbΓB).2
    exact ⟨b, a, ΓBΩ b hbΓB, haΓ, hba, hβb⟩⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
