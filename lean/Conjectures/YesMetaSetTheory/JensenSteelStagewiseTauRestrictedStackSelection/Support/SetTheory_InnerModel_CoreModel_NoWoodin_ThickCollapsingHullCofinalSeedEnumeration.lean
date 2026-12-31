import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullCanonicalEnumeration

/-!
# 坍缩 weasel 的强厚种子上界

目标厚集含有强厚种子，强厚种子在 Ω 中严格无界。因此在目标实际厚壳中
选择高于给定序数和最大基数的原序数 θ，并把第 100 轮的有界枚举实际用于
序数分支。随后把同一构造接入定值厚壳的全序数迹和规范坍塌高度。

非序数分支只给出条件化的真实编码／解码图读回。本文不声称已经构造覆盖
整个目标载体的规范 Jensen 编码，也不把每个目标厚壳中的单个见证当输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section Collapsing

variable (V : M.Models ZFC)

/-- 强厚种子的严格无界性给出目标厚集中高于两个原序数的共同上界。 -/
theoremₛ js_thick_target_seed_above_l
    {Ω τ X allowed A ξ γ : M.Domain}
    (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (thick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A)
    (ξΩ : M.mem ξ Ω) (γΩ : M.mem γ Ω) :
    ∃ θ, M.mem θ A ∧ M.mem θ Ω ∧ M.IsOrdinal θ ∧
      M.mem ξ θ ∧ M.mem γ θ := by
  obtain_dep ⟨_, C, strong, CA⟩ := thick
  obtain_dep ⟨α, αC, ξα⟩ := strong.1.2.1 ξ ξΩ
  obtain_dep ⟨β, βC, γβ⟩ := strong.1.2.1 γ γΩ
  have αΩ : M.mem α Ω := strong.1.1 α αC
  have βΩ : M.mem β Ω := strong.1.1 β βC
  have oα : M.IsOrdinal α := regularΩ.isCardinal.1.mem αΩ
  have oβ : M.IsOrdinal β := regularΩ.isCardinal.1.mem βΩ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oα oβ with eq | αβ | βα
  · refine ⟨α, CA α αC, αΩ, oα, ξα, ?_⟩
    simpa only [eq] using γβ
  · exact ⟨β, CA β βC, βΩ, oβ, oβ.transitive α αβ ξ ξα, γβ⟩
  · exact ⟨α, CA α αC, αΩ, oα, ξα, oα.transitive β βα γ γβ⟩

/-- 用目标厚集与原厚集的共同细壳消去第 100 轮枚举的指定 θ 上界。 -/
theoremₛ js_thick_collapsing_canonical_enumeration_of_thick_seed_l
    {ω Ω τ X allowed T D K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Q Γ H A H' ξ : M.Domain)
    (spec : ∀ B, M.mem B U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed B)
    (definition : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (AU : M.mem A U)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H')
    (trace : ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q))
    (ξΩ : M.mem ξ Ω) (ξH : M.mem ξ H) :
    ∃ θ f μ, M.mem θ A ∧ M.mem θ H' ∧ M.mem θ Ω ∧ M.IsOrdinal θ ∧
      M.mem ξ θ ∧ M.MemberSubset γ θ ∧
      M.mem f H' ∧ M.mem f H ∧ Fn0_d γ X f ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f γ θ ∧
      M.mem μ H' ∧ M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f ∧
      (∀ ν, M.mem ν γ → Rd_entry_d ν ξ f → μ = ν ∨ M.mem μ ν) ∧
      M.mem ξ H' := by
  have ΩX : M.MemberSubset Ω X := fun x hx => ((height x).mp hx).1
  have γΩ : M.mem γ Ω := (height γ).mpr ⟨largest.2.1, largest.1⟩
  have ΓU : M.mem Γ U := (spec Γ).mpr
    ⟨fun x hx => ΩX x (strong.1.1 x hx), Γ, strong, fun _ hx => hx⟩
  obtain_dep ⟨F, specF, filter, _, _⟩ :=
    js_thick_filter_exists_l V hω regularΩ regularτ ωΩ τΩ (fun _ h => h) ΩX top
  have equal := V.1.eq_of_same_members F U (fun B => (specF B).trans (spec B).symm)
  subst F
  obtain_dep ⟨B, BU, BΓ, BA⟩ := filter.2.2.2 Γ A ΓU AU
  obtain_dep ⟨_, Λ, Λstrong, ΛB⟩ := (spec B).mp BU
  have ΛΓ : M.MemberSubset Λ Γ := fun x hx => BΓ x (ΛB x hx)
  have ΛA : M.MemberSubset Λ A := fun x hx => BA x (ΛB x hx)
  have ΛX : M.MemberSubset Λ X := fun x hx => ΩX x (Λstrong.1.1 x hx)
  have ΛU : M.mem Λ U := (spec Λ).mpr ⟨ΛX, Λ, Λstrong, fun _ hx => hx⟩
  obtain_dep ⟨_, _, N, _, _, _, _, _, hullN⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph ΛX
  have NH' : M.MemberSubset N H' :=
    hullN.2.2.2 H' (fun x hx => hull'.1 x (ΛA x hx)) hull'.2.2.1
  obtain_dep ⟨θ, θΛ, θΩ, oθ, ξθ, γθ⟩ :=
    js_thick_target_seed_above_l V regularΩ ((spec Λ).mp ΛU) ξΩ γΩ
  have θN : M.mem θ N := hullN.1 θ θΛ
  have γSub : M.MemberSubset γ θ := oθ.transitive γ γθ
  obtain_dep ⟨f, μ, fN, fH, fFn, fBij, μN, μH, μγ, hμξ, minimal, ξN⟩ :=
    js_thick_collapsing_canonical_enumeration_l V hω regularΩ height src largest model
      skolem labels rows U Q Γ H Λ N θ ξ definition hull ΛU ΛΓ hullN trace
      θN oθ γSub ξH ξθ
  exact ⟨θ, f, μ, ΛA θ θΛ, NH' θ θN, θΩ, oθ, ξθ, γSub,
    NH' f fN, fH, fFn, fBij, NH' μ μN, μH, μγ, hμξ, minimal, NH' ξ ξN⟩

/-- 序数分支的实际枚举覆盖：每个目标厚壳都可由同一强厚种子读回 ξ。 -/
theoremₛ js_thick_collapsing_ordinal_index_cover_l
    {ω Ω τ X allowed T D K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Q Γ H : M.Domain)
    (spec : ∀ B, M.mem B U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed B)
    (definition : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (trace : ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q))
    (ξ : M.Domain) (ξΩ : M.mem ξ Ω) (ξH : M.mem ξ H)
    (A : M.Domain) (AU : M.mem A U) :
    ∃ H' f, Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H' ∧ M.mem f H' ∧ Fn0_d γ X f ∧
      ∃ μ, M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ ξ f := by
  have AX : M.MemberSubset A X := ((spec A).mp AU).1
  obtain_dep ⟨_, _, H', _, _, _, _, _, hull'⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph AX
  obtain_dep ⟨θ, f, μ, _, _, _, _, _, _, fH', _, fFn, _, _, μH, μγ, hμξ, _, _⟩ :=
    js_thick_collapsing_canonical_enumeration_of_thick_seed_l V hω regularΩ regularτ ωΩ τΩ
      height top src largest model graph skolem labels rows U Q Γ H A H' ξ spec definition
      hull strong AU hull' trace ξΩ ξH
  exact ⟨H', f, hull', fH', fFn, μ, μH, μγ, hμξ⟩

/-- 序数覆盖实际读回定值厚壳交：原壳中的每个原序数都属于交。 -/
theoremₛ js_thick_collapsing_defining_hull_ordinal_trace_l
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
      ∀ ξ, M.mem ξ Ω → M.mem ξ H → M.mem ξ Q := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique⟩ :=
    js_thick_collapsing_height_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src largest
      model graph skolem labels rows
  have γΩ : M.mem γ Ω := (height γ).mpr ⟨largest.2.1, largest.1⟩
  have HordinalSubQ : ∀ ξ, M.mem ξ Ω → M.mem ξ H → M.mem ξ Q := by
    intro ξ ξΩ ξH
    refine (definition ξ).mpr ⟨hull.2.1 ξ ξH, ?_⟩
    intro A AU H' hull'
    obtain_dep ⟨H'', f, hull'', fH'', fFn, μ, μH, μγ, hμξ⟩ :=
      js_thick_collapsing_ordinal_index_cover_l V hω regularΩ regularτ ωΩ τΩ height top src
        largest model graph skolem labels rows U Q Γ H spec definition hull strong trace ξ ξΩ ξH A AU
    have μΩ : M.mem μ Ω := regularΩ.isCardinal.1.transitive γ γΩ μ μγ
    have μQ : M.mem μ Q := (trace μ μΩ).mp μH
    have μH' : M.mem μ H' := ((definition μ).mp μQ).2 A AU H' hull'
    have sameHull : H'' = H' := fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 hull'' hull'
    have fH' : M.mem f H' := sameHull ▸ fH''
    have ξX : M.mem ξ X := hull.2.1 ξ ξH
    exact js_thick_hull_relation_mem_l (ZFC.models_zf_l V) hω src.transitive model skolem labels rows hull'
      fH' μH' ξX hμξ (fun y z hy hz => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fFn).1.2 μ y z hy hz)
  exact ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, HordinalSubQ⟩

/-- 全序数迹的直接消费者：正向由新枚举捕获，反向由厚壳交定义读回。 -/
theoremₛ js_thick_collapsing_ordinal_trace_iff_of_seed_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q Γ H, (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧
      ∀ ξ, M.mem ξ Ω → (M.mem ξ H ↔ M.mem ξ Q) := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, ordinalSubQ⟩ :=
    js_thick_collapsing_defining_hull_ordinal_trace_l V hω regularΩ regularτ ωΩ τΩ height top
      baseThick src largest model graph skolem labels rows
  refine ⟨U, Q, Γ, H, spec, definition, strong, hull, ?_⟩
  intro ξ ξΩ
  exact ⟨fun ξH => ordinalSubQ ξ ξΩ ξH, fun ξQ => (trace ξ ξΩ).mpr ξQ⟩

/-- 纸面 4.31 的序数消费者：规范坍塌载体包含整个 Ω。 -/
theoremₛ js_thick_collapsing_defining_hull_contains_ordinals_of_seed_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q B F, (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧ ∀ x, M.mem x Ω → M.mem x B := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, unique, _ordinalSubQ⟩ :=
    js_thick_collapsing_defining_hull_ordinal_trace_l V hω regularΩ regularτ ωΩ τΩ height top
      baseThick src largest model graph skolem labels rows
  exact ⟨U, Q, B, F, definition, trB, collapse, fun x xΩ => ((heightB x).mp xΩ).1⟩

/-- 对任意已编码元素，用真实编码图和解码图把原序数枚举读回目标厚壳。

`ordinalTrace` 与 `decQ` 是明确的全局接口；本定理不提供规范 Jensen 编码的
全覆盖，也不从每个目标厚壳分别拾取编码见证。 -/
theoremₛ js_thick_collapsing_encoded_readback_l
    {ω Ω τ X allowed T D K c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (U Q Γ H A H' enc dec ξ : M.Domain)
    (spec : ∀ B, M.mem B U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed B)
    (definition : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (AU : M.mem A U)
    (hull' : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H')
    (trace : ∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q))
    (ordinalTrace : ∀ a, M.mem a Ω → M.mem a H)
    (decQ : M.mem dec Q)
    (code : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) enc X Ω)
    (decode : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) dec Ω X)
    (inverse : ∀ a α, Rd_entry_d a α enc ↔ Rd_entry_d α a dec)
    (ξH : M.mem ξ H) :
    ∃ θ f μ α, M.mem θ A ∧ M.mem θ H' ∧ M.mem θ Ω ∧ M.IsOrdinal θ ∧
      M.mem α θ ∧ M.MemberSubset γ θ ∧
      M.mem f H' ∧ M.mem f H ∧ Fn0_d γ X f ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f γ θ ∧
      M.mem μ H' ∧ M.mem μ H ∧ M.mem μ γ ∧ Rd_entry_d μ α f ∧
      M.mem α H' ∧ M.mem dec H' ∧ Rd_entry_d α ξ dec ∧ M.mem ξ H' := by
  have ξX : M.mem ξ X := hull.2.1 ξ ξH
  obtain_dep ⟨α, αΩ, codePair⟩ := code.1.1.2.2 ξ ξX
  have codeRow : Rd_entry_d ξ α enc := by
    obtain_dep ⟨p, hp, hpr⟩ := codePair
    exact ⟨p, hp, hpr⟩
  have decodeRow : Rd_entry_d α ξ dec := (inverse ξ α).mp codeRow
  have αH : M.mem α H := ordinalTrace α αΩ
  obtain_dep ⟨θ, f, μ, θA, θH', θΩ, oθ, αθ, γθ, fH', fH, fFn, fBij,
    μH', μH, μγ, hμα, _, αH'⟩ :=
    js_thick_collapsing_canonical_enumeration_of_thick_seed_l V hω regularΩ regularτ ωΩ τΩ
      height top src largest model graph skolem labels rows U Q Γ H A H' α spec definition
      hull strong AU hull' trace αΩ αH
  have decH' : M.mem dec H' := ((definition dec).mp decQ).2 A AU H' hull'
  have ξH' : M.mem ξ H' :=
    js_thick_hull_relation_mem_l (ZFC.models_zf_l V) hω src.transitive model skolem labels rows hull'
      decH' αH' ξX decodeRow
      (fun y z hy hz =>
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) decode.1.1)).1.2 α y z hy hz)
  exact ⟨θ, f, μ, α, θA, θH', θΩ, oθ, αθ, γθ, fH', fH, fFn, fBij,
    μH', μH, μγ, hμα, αH', decH', decodeRow, ξH'⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
