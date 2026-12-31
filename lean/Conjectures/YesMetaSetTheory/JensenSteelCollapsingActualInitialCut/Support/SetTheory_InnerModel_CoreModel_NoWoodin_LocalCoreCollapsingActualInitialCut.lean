import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullEqualsDef
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootCofinalityStability


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section SequenceReadback

variable (Z : M.Models ZF)

theoremₛ js_local_core_critical_sequence_readback_l
    {ω c d X R Y S j κ κ' : M.Domain}
    (s t : M.Domain)
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ')
    (st : Rd_entry_d s t j) :
    ∀ i y, M.mem i κ → M.mem y κ →
      (Rd_entry_d i y t ↔ Rd_entry_d i y s) := by
  intro i y hi hy
  exact (map.entry_l Z hω tX tY source target
    (critical.fixed i hi) (critical.fixed y hy) st).symm

end SequenceReadback

section Collapsing

variable (V : M.Models ZFC)

private theoremₛ js_local_core_actual_initial_cut_dichotomy_l
    {ω Ω τ μ X c R e R' J Q B F j : M.Domain}
    (hω : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (oτ : M.IsOrdinal τ) (τΩ : M.mem τ Ω)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω J X R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j) (heightB : Ra_height_d Ω B)
    (trB : M.TransitiveSet B) (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) :
    ((∀ α, M.mem α τ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∨
      ∃ κ η image,
        M.mem κ τ ∧ M.mem κ η ∧
        Js_internal_cofinality_d X η μ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ η ∧
        (τ = η ∨ M.mem τ η) ∧ ¬ M.mem κ Q ∧
        (∀ α, M.mem α κ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∧
        Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B j κ image ∧ M.mem κ image ∧
        ∀ s t, Rd_entry_d s t j → ∀ i y, M.mem i κ → M.mem y κ →
          (Rd_entry_d i y t ↔ Rd_entry_d i y s)) := by
  have fixedOf (A : M.Domain) (oA : M.IsOrdinal A) (lower : M.MemberSubset A Q)
      (α : M.Domain) (hα : M.mem α A) :
      M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j := by
    have hαQ := lower α hα
    obtain_dep ⟨β, _, Fαβ⟩ := collapse.function.2.1 α hαQ
    have hαβ : α = β := mc_fixed_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l V))
      oA.transitive lower hα (collapse.toMc_map_d.canonical_l (ZF.models_kpi_l (ZFC.models_zf_l V)) trB Fαβ)
    have hFF : Rd_entry_d α α F := hαβ.symm ▸ Fαβ
    exact ⟨hαQ, hFF, (reverse α α).mpr hFF⟩
  by_cases all : M.MemberSubset τ Q
  · exact Or.inl (fixedOf τ oτ all)
  · right
    obtainₛ missing, read := ⟪α ∈ τ | ¬ α ∈ Q⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    have nonempty : ∃ α, M.mem α missing := by
      apply Classical.byContradiction
      intro h
      apply all
      intro α hατ
      apply Classical.byContradiction
      intro hαQ
      exact h ⟨α, (read α).mpr ⟨hατ, hαQ⟩⟩
    obtain_dep ⟨κ, hκD, least⟩ :=
      oτ.wellOrder.least missing (fun α hαD => ((read α).mp hαD).1) nonempty
    have hκτ : M.mem κ τ := ((read κ).mp hκD).1
    have hκQ : ¬ M.mem κ Q := ((read κ).mp hκD).2
    have oκ : M.IsOrdinal κ := oτ.mem hκτ
    have belowQ : M.MemberSubset κ Q := by
      intro α hακ
      apply Classical.byContradiction
      intro hαQ
      have hατ : M.mem α τ := oτ.transitive κ hκτ α hακ
      have hαD : M.mem α missing := (read α).mpr ⟨hατ, hαQ⟩
      rcases least α hαD with hκα | hκα
      · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) α ((hκα α).mp hακ)
      · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) α
          ((oτ.mem hατ).transitive κ hκα α hακ)
    have fixedBelow := fixedOf κ oκ belowQ
    have hκB := ((heightB κ).mp (oΩ.transitive τ τΩ κ hκτ)).1
    obtain_dep ⟨image, _, hκimage⟩ := map.1.1.2.2 κ hκB
    have oimage := map.ordinal_l (ZFC.models_zf_l V) hω trB src.transitive target model hκimage oκ
    have hFimage := (reverse image κ).mp hκimage
    have hκlt : M.mem κ image := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oκ oimage with eq | lt | gt
      · subst image
        exact (hκQ (collapse.function.bound_l hFimage).1).elim
      · exact lt
      · have hFfixed := (fixedBelow image gt).2.1
        have imageEq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) collapse.function).1.2
          image image κ hFfixed hFimage
        exact (hκQ (imageEq ▸ (fixedBelow image gt).1)).elim
    have crit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B j κ image :=
      ⟨oκ, hκB, oimage, hκimage,
        fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) κ (eq.symm ▸ hκlt),
        fun α hα => (fixedBelow α hα).2.2⟩
    obtain_dep ⟨η, inside, ambientη, τη, _⟩ :=
      js_local_core_source_largest_cofinality_l (ZFC.models_zf_l V) src largest ambient
    have hκη : M.mem κ η := by
      rcases τη with hτη | hτη
      · exact hτη ▸ hκτ
      · exact inside.ordinal.transitive τ hτη κ hκτ
    refine ⟨κ, η, image, hκτ, hκη, inside, ambientη, τη, hκQ, fixedBelow, crit, hκlt, ?_⟩
    intro s t hst
    exact js_local_core_critical_sequence_readback_l (ZFC.models_zf_l V) s t hω trB src.transitive
      target model map crit hst

theoremₛ js_local_core_collapsing_actual_initial_cut_l
    {ω Ω τ μ X allowed T D K base c R p C S T₀ D₀ K₀ J : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q Γ H B F j e R',
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧ (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧ Ra_height_d Ω B ∧
      (∀ B' F', M.TransitiveSet B' → Mc_iso_d Q B' F' → (B = B' ∧ F = F')) ∧
      H = Q ∧
      ((∀ α, M.mem α τ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∨
        ∃ κ η image,
          M.mem κ τ ∧ M.mem κ η ∧
          Js_internal_cofinality_d X η μ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ η ∧
          (τ = η ∨ M.mem τ η) ∧ ¬ M.mem κ Q ∧
          (∀ α, M.mem α κ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∧
          Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B j κ image ∧ M.mem κ image ∧
          ∀ s t, Rd_entry_d s t j → ∀ i y, M.mem i κ → M.mem y κ →
            (Rd_entry_d i y t ↔ Rd_entry_d i y s)) := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase,
    hull, trace, trB, collapse, reverse, target, map, heightB, unique, HQ⟩ :=
    js_thick_collapsing_hull_equals_def_l V hω regularΩ regularτ ωΩ τΩ height
      top baseThick src largest model graph skolem labels rows
  have cut := js_local_core_actual_initial_cut_dichotomy_l V hω regularΩ.isCardinal.1
    regularτ.isCardinal.1 τΩ src largest ambient model target map heightB trB collapse reverse
  exact ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull,
    trace, trB, collapse, reverse, target, map, heightB, unique, HQ, cut⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
