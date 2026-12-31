import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHeight

/-! # 坍缩 weasel 的定值厚壳

整个原高度上的序数迹把强厚种子送入同一个 `Def^W` 交。该交对同一张
Skolem 图封闭，因此厚壳最小性给出 `H = Def^W`。规范传递坍塌、逆图、
精确高度与唯一性直接沿用同一份高度定理的见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section Collapsing

variable (V : M.Models ZFC)

/-- 同一个强厚种子生成的原壳等于 `Def^W`，且保留原规范坍塌与精确高度。 -/
theoremₛ js_thick_collapsing_hull_equals_def_l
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
      (∀ B' F', M.TransitiveSet B' → Mc_iso_d Q B' F' → (B = B' ∧ F = F')) ∧
      H = Q := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique⟩ :=
    js_thick_collapsing_height_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src largest
      model graph skolem labels rows
  obtain_dep ⟨Q', definition', closedQ⟩ :=
    js_thick_def_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) (T := T) (U := U) graph
  have same := V.1.eq_of_same_members Q' Q (fun x => (definition' x).trans (definition x).symm)
  subst Q'
  have ΩX : M.MemberSubset Ω X := fun x hx => ((height x).mp hx).1
  have ΓU : M.mem Γ U := (spec Γ).mpr
    ⟨fun x hx => ΩX x (strong.1.1 x hx), Γ, strong, fun _ hx => hx⟩
  have ΓQ : M.MemberSubset Γ Q := by
    intro x hxΓ
    exact (trace x (strong.1.1 x hxΓ)).mp (hull.1 x hxΓ)
  have HsubQ : M.MemberSubset H Q := by
    intro x hxH
    exact hull.2.2.2 Q ΓQ closedQ x hxH
  have QsubH : M.MemberSubset Q H := by
    intro x hxQ
    exact ((definition x).mp hxQ).2 Γ ΓU H hull
  have HQ : H = Q := V.1.eq_of_same_members H Q (fun x => ⟨HsubQ x, QsubH x⟩)
  exact ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, HQ⟩

/-- 纸面 4.31 的直接消费者：定值壳的同一规范坍塌载体包含整个 `Ω`。 -/
theoremₛ js_thick_collapsing_hull_equals_def_contains_ordinals_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Γ H B F,
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧
      (∀ x, M.mem x H ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      M.TransitiveSet B ∧ Mc_iso_d H B F ∧ ∀ x, M.mem x Ω → M.mem x B := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, HQ⟩ :=
    js_thick_collapsing_hull_equals_def_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src
      largest model graph skolem labels rows
  exact ⟨U, Γ, H, B, F, spec, strong, Γbase, hull,
    fun x => HQ.symm ▸ definition x, trB, HQ.symm ▸ collapse,
    fun x xΩ => ((heightB x).mp xΩ).1⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
