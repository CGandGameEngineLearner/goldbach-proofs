import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingWeaselDefiningHull

/-!
# 坍缩 weasel 定值厚壳的函数值捕获

本文只推进 Jensen–Steel 引理 4.31 坍缩分支的局部步骤：真实 Skolem 闭壳对
有界关系 `Rd_entry_d` 满足 Δ0 反射，因此函数枚举值可由壳中函数和原像读回。
随后消去现有 `js_thick_collapsing_defining_hull_l` 的 `skolemEval` 假设，
并把该捕获步骤实际用于 `H = Def^W` 的证明。

`indexCover` 仍保留为接口，但补回原文已有的函数形状 `Fn0_d γ X f`。
从原源数据构造这一枚举接口的工作不在本文件中声称完成。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section RelationCapture

variable (Z : M.Models ZF)

/-- 真实 Skolem 闭壳捕获函数在壳中原像处的值。

这里不假设该关系已经由运算图的一行给出。`Ssk_d` 与 `Fc_closed_d` 先给出
实际初等子结构，再对 Δ0 公式 `Rd_entry_d μ x f` 使用见证反射；函数性保证
反射值与原值相同。 -/
theoremₛ js_thick_hull_relation_mem_l
    {ω X T K A H c R p C S T₀ D₀ K₀ f μ ξ : M.Domain}
    (hω : M.IsOmega ω) (tr : M.TransitiveSet X)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A H)
    (fH : M.mem f H) (μH : M.mem μ H) (ξX : M.mem ξ X)
    (hξ : Rd_entry_d μ ξ f)
    (functional : ∀ y z, Rd_entry_d μ y f → Rd_entry_d μ z f → y = z) :
    M.mem ξ H := by
  have reduct : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T₀ K₀ H := by
    rintro x ⟨n, s, t, a, hn, hs, ht, ha, ax⟩
    exact hull.2.2.1 x ⟨n, s, t, a, hn, hs, labels t ht, ha, rows a x ax⟩
  obtain_dep ⟨d, S, sub, elem⟩ :=
    selem_of_skolem_l (kp_pair_l (ZF.modelsKP Z)) Z hω model.1 skolem.codes hull.2.1
      (skolem.point_mem_l (kp_pair_l (ZF.modelsKP Z)) Z hω model.1 reduct)
      (skolem.closed_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1 reduct)
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sub.target.2.1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2))
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env N 2 :=
    ⟨Fin.cases ⟨μ, μH⟩ (fun _ => ⟨f, fH⟩), fun _ => ⟨f, fH⟩⟩
  have read (y : M.Domain) :
      φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) y ↔
        Rd_entry_d μ y f := by
    apply (UnarySchema.read_open _ _ _ y).trans
    exact rd_entry0_sat_l Z.1 ..
  let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let η := image_env_l lift ρ
  have readLift (v : L.Domain) : φ.toUnarySchema.denote η v ↔
      φ.toUnarySchema.denote (image_env_l (N := M) Subtype.val ρ) v.val := by
    apply (UnarySchema.denote_iff _ η v).trans
    apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model tr φ.delta0 (η.push v)).trans
      (Formula.closed_env_l _ φ.toUnarySchema.code.closed
        (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨v, hv⟩ :=
    selem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z hω sub elem φ.toUnarySchema η ρ (fun _ => rfl)
      ⟨⟨ξ, ξX⟩, (readLift _).mpr ((read ξ).mpr hξ)⟩
  have hrel : Rd_entry_d μ v.val f := (read v.val).mp ((readLift _).mp hv)
  exact (functional v.val ξ hrel hξ) ▸ v.property

end RelationCapture

section Collapsing

variable (V : M.Models ZFC)

/-- 用实际枚举函数完成定值厚壳证明，不再需要 `skolemEval` 图行假设。

与 `js_thick_collapsing_defining_hull_l` 相比，`indexCover` 增加原文中的
函数形状 `Fn0_d γ X f`；这使得 `Rd_entry_d μ ξ f` 成为单值关系，并可用
`js_thick_hull_relation_mem_l` 直接在目标厚壳中读回 `ξ`。 -/
theoremₛ js_thick_collapsing_defining_hull_of_enumerator_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (indexCover : ∀ (U Q Γ H : M.Domain),
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) →
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) →
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H →
      (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) →
      ∀ ξ, M.mem ξ H → ∀ A, M.mem A U →
        ∃ H' f, Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H' ∧ M.mem f H' ∧ Fn0_d γ X f ∧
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
    obtain_dep ⟨H'', f, hull'', fH'', fFn, μ, μH, μγ, hμξ⟩ := cover ξ ξH A AU
    obtain_dep ⟨μ', μ'H, μ'γ, hμ'ξ, _⟩ :=
      js_thick_least_preimage_l (ZFC.models_zf_l V) largest.1 ⟨μ, μH, μγ, hμξ⟩
    have μ'Ω : M.mem μ' Ω := regularΩ.isCardinal.1.transitive γ γΩ μ' μ'γ
    have μ'Q : M.mem μ' Q := (trace μ' μ'Ω).mp μ'H
    have μ'H' : M.mem μ' H' := ((definition μ').mp μ'Q).2 A AU H' hull'
    have sameHull : H'' = H' := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 hull'' hull'
    have fH' : M.mem f H' := sameHull ▸ fH''
    have ξX : M.mem ξ X := hull.2.1 ξ ξH
    exact js_thick_hull_relation_mem_l (ZFC.models_zf_l V) hω src.transitive model skolem labels rows hull'
      fH' μ'H' ξX hμ'ξ
      (fun y z hy hz => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fFn).1.2 μ' y z hy hz)
  have QsubH : M.MemberSubset Q H := by
    intro x hx
    exact ((definition x).mp hx).2 Γ ΓU H hull
  have HQ : H = Q := V.1.eq_of_same_members H Q (fun x => ⟨HsubQ x, QsubH x⟩)
  exact ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, HQ⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
