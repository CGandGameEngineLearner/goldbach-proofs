import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHeight
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingTrace

/-! # 坍缩 weasel 的定值厚壳

在已有序数迹与规范坍塌高度上，补出两项明确的 Skolem 接口：较小壳中的编号
函数，以及二参数有限序列求值的实际图行。最小原像由原序数上的最小元定理选取。
随后 `H = Def^W`，同一规范坍塌具有高度 `Ω`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

/-- 在 `H ∩ γ` 中选取函数 `f` 对 `ξ` 的最小原像。 -/
theoremₛ js_thick_least_preimage_l (Z : M.Models ZF) {H γ f ξ : M.Domain}
    (hγ : M.IsOrdinal γ)
    (given : ∃ μ, M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f) :
    ∃ μ, M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f ∧
      ∀ ν, M.mem ν H → M.mem ν γ → Rd_entry_d ν ξ f → μ = ν ∨ M.mem μ ν := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ candidates, hCandidates := ⟪ν ∈ γ | ν ∈ H ∧ rd_entry0_sat_l(ν, ξ, f)⟫ using I
  obtain_dep ⟨μ, μH, μγ, hμ⟩ := given
  have hμc : M.mem μ candidates := (hCandidates μ).mpr ⟨μγ, μH, hμ⟩
  obtain_dep ⟨least, hLeastCand, hLeast⟩ :=
    hγ.least_eq_l Z.1 (fun ν hν => ((hCandidates ν).mp hν).1) ⟨μ, hμc⟩
  obtain_dep ⟨leastγ, leastH, hleast⟩ := (hCandidates least).mp hLeastCand
  refine ⟨least, leastH, leastγ, hleast, ?_⟩
  intro ν νH νγ hν
  exact hLeast ν ((hCandidates ν).mpr ⟨νγ, νH, hν⟩)

section Collapsing

variable (V : M.Models ZFC)

/-- 实际强厚壳等于 `Def^W`，并保留其规范传递坍塌与精确高度。

`skolemEval` 是函数与原像的求值在 Skolem 图中的实际行；`indexCover` 是每个壳中元素
在任意其他厚壳中的编号函数见证。两项接口均由调用处从原 `Ssk_d` 与最大基数
编号图提供；本定理只使用其实际图行和最小原像，不另取元层选择。 -/
theoremₛ js_thick_collapsing_defining_hull_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (skolemEval : ∀ f μ ξ, M.mem f X → M.mem μ X → Rd_entry_d μ ξ f →
      ∃ n s t b, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n X ∧ M.mem t T ∧
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes b t s ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b ξ K ∧ ∀ i v, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i v s → v = f ∨ v = μ)
    (indexCover : ∀ (U Q Γ H : M.Domain),
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) →
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) →
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H →
      (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) →
      ∀ ξ, M.mem ξ H → ∀ A, M.mem A U →
        ∃ H' f, Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H' ∧ M.mem f H' ∧
          ∃ μ, M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f) :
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
  have ΩX : M.MemberSubset Ω X := fun x hx => ((height x).mp hx).1
  have γΩ : M.mem γ Ω := (height γ).mpr ⟨largest.2.1, largest.1⟩
  have ΓU : M.mem Γ U := (spec Γ).mpr
    ⟨fun x hx => ΩX x (strong.1.1 x hx), Γ, strong, fun _ hx => hx⟩
  have cover := indexCover U Q Γ H spec definition strong hull trace
  have HsubQ : M.MemberSubset H Q := by
    intro ξ ξH
    refine (definition ξ).mpr ⟨hull.2.1 ξ ξH, ?_⟩
    intro A AU H' hull'
    obtain_dep ⟨H'', f, hull'', fH'', μ, μH, μγ, hμξ⟩ := cover ξ ξH A AU
    obtain_dep ⟨μ', μ'H, μ'γ, hμ'ξ, _⟩ :=
      js_thick_least_preimage_l (ZFC.models_zf_l V) largest.1 ⟨μ, μH, μγ, hμξ⟩
    have μ'Ω : M.mem μ' Ω := regularΩ.isCardinal.1.transitive γ γΩ μ' μ'γ
    have μ'Q : M.mem μ' Q := (trace μ' μ'Ω).mp μ'H
    have μ'H' : M.mem μ' H' := ((definition μ').mp μ'Q).2 A AU H' hull'
    have sameHull : H'' = H' := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 hull'' hull'
    have fH' : M.mem f H' := sameHull ▸ fH''
    have fX : M.mem f X := hull'.2.1 f fH'
    have μ'X : M.mem μ' X := hull'.2.1 μ' μ'H'
    obtain_dep ⟨n, s, t, b, hn, hs, ht, hb, hbξ, values⟩ :=
      skolemEval f μ' ξ fX μ'X hμ'ξ
    have hsH' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n H' := by
      refine ⟨hs.1, hs.2.1, ?_⟩
      intro i hi
      obtain_dep ⟨v, _, hiv⟩ := hs.2.2 i hi
      have hv := (values i v hiv).elim (fun eq => eq.symm ▸ fH')
        (fun eq => eq.symm ▸ μ'H')
      exact ⟨v, hv, hiv⟩
    exact hull'.2.2.1 ξ ⟨n, s, t, b, hn, hsH', ht, hb, hbξ⟩
  have QsubH : M.MemberSubset Q H := by
    intro x hx
    exact ((definition x).mp hx).2 Γ ΓU H hull
  have HQ : H = Q := V.1.eq_of_same_members H Q (fun x => ⟨HsubQ x, QsubH x⟩)
  exact ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, HQ⟩

/-- 纸面 4.31 的直接消费者：定值壳的规范坍塌载体包含整个 `Ω`。 -/
theoremₛ js_thick_collapsing_defining_hull_contains_ordinals_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (skolemEval : ∀ f μ ξ, M.mem f X → M.mem μ X → Rd_entry_d μ ξ f →
      ∃ n s t b, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n X ∧ M.mem t T ∧
        (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes b t s ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b ξ K ∧ ∀ i v, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i v s → v = f ∨ v = μ)
    (indexCover : ∀ (U Q Γ H : M.Domain),
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) →
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) →
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H →
      (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) →
      ∀ ξ, M.mem ξ H → ∀ A, M.mem A U →
        ∃ H' f, Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H' ∧ M.mem f H' ∧
          ∃ μ, M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f) :
    ∃ U Q B F, (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧ ∀ x, M.mem x Ω → M.mem x B := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, HQ⟩ :=
    js_thick_collapsing_defining_hull_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src
      largest model graph skolem labels rows skolemEval indexCover
  exact ⟨U, Q, B, F, definition, trB, collapse, fun x xΩ => ((heightB x).mp xΩ).1⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
