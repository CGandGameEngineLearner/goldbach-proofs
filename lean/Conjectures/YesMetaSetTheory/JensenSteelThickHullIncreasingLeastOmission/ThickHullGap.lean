import Conjectures.YesMetaSetTheory.JensenSteelThickHullIncreasingLeastOmission.ThickHullDef

/-! # Jensen–Steel 4.31 的遗漏点递增

在同一个栈上细化原种子。先让新壳在原遗漏点以上的一段序数中与厚壳交
一致，再在新壳实际取最小遗漏序数。这个序数严格越过原遗漏点，且其下的
新壳序数均属于原厚壳交。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_thick_hull_least_gap_l (ZFmodel : M.Models ZF) {Ω H Q g : M.Domain}
    (ord : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y H) ∧ M.mem x y) :
    ∃ b, M.mem b Ω ∧ M.mem b H ∧ ¬ M.mem b Q ∧
      ∀ x, M.mem x Ω → M.mem x H → ¬ M.mem x Q → (x = b ∨ M.mem b x) := by
  obtainₛ G, read := ⟪x ∈ Ω | x ∈ H ∧ ¬ x ∈ Q⟫
  have GΩ : M.MemberSubset G Ω := fun x hx => ((read x).mp hx).1
  obtain_dep ⟨a, ⟨aΩ, aH⟩, ga⟩ := cofinal g gΩ
  have aNot : ¬ M.mem a Q := fun ha =>
    KP.mem_irrefl_d (ZF.modelsKP ZFmodel) g ((ord.mem gΩ).transitive a (bounded a aΩ ha) g ga)
  obtain_dep ⟨b, bG, first⟩ := ord.least_eq_l ZFmodel.1 GΩ ⟨a, (read a).mpr ⟨aΩ, aH, aNot⟩⟩
  obtain ⟨bΩ, bH, bNot⟩ := (read b).mp bG
  exact ⟨b, bΩ, bH, bNot, fun x xΩ xH miss =>
    (first x ((read x).mpr ⟨xΩ, xH, miss⟩)).imp_left Eq.symm⟩

/-- 若同一厚壳交的序数迹有界，每个已有遗漏点都可以由较小的强厚种子推进。
    这里在各强厚壳中使用 4.25(a) 的共尾结论。将该结论限于实际的序数迹，
    不要求原载体或整个闭壳只含序数。 -/
theoremₛ js_thick_hull_refine_gap_l
    {ω Ω δ κ τ X allowed T D K U Q base H₀ g b : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed X)
    (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed base)
    (limit : M.IsLimitOrdinal Ω) (ΩX : M.MemberSubset Ω X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (oldHull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K base H₀)
    (bΩ : M.mem b Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ A H, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A H →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y H) ∧ M.mem x y) :
    ∃ Γ H c, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧ M.MemberSubset H H₀ ∧
      M.mem b c ∧ M.mem c Ω ∧ M.mem c H ∧ ¬ M.mem c Q ∧
      (∀ x, M.mem x Ω → M.mem x H → ¬ M.mem x Q → (x = c ∨ M.mem c x)) ∧
      ∀ x, M.mem x c → (M.mem x H ↔ M.mem x Q) := by
  obtain_dep ⟨μ, μΩ, bμ⟩ := limit.2.2 b bΩ
  have μX : M.MemberSubset μ X := fun x hx => ΩX x (limit.1.transitive μ μΩ x hx)
  obtain_dep ⟨U', Q', Γ, H, hU', hQ', _, strong, Γbase, hull, trace⟩ :=
    js_thick_hull_trace_l V hω hcf regular ωΩ τΩ Ωκ δX top baseThick μΩ μX fn
  have sameU : U' = U := V.1.eq_of_same_members U' U fun A => (hU' A).trans (thickSpec A).symm
  subst U'
  have sameQ : Q' = Q := V.1.eq_of_same_members Q' Q fun x => (hQ' x).trans (defSpec x).symm
  subst Q'
  obtain_dep ⟨c, cΩ, cH, missing, first⟩ :=
    js_thick_hull_least_gap_l (ZFC.models_zf_l V) limit.1 gΩ bounded (cofinal Γ H strong hull)
  have bc : M.mem b c := by
    rcases limit.1.compare_eq_l V.1 bΩ cΩ with eq | lt | gt
    · exact (missing ((trace c (eq ▸ bμ)).mp cH)).elim
    · exact lt
    · exact (missing ((trace c ((limit.1.mem μΩ).transitive b bμ c gt)).mp cH)).elim
  have hSub : M.MemberSubset H H₀ :=
    hull.2.2.2 H₀ (fun x hx => oldHull.1 x (Γbase x hx)) oldHull.2.2.1
  have ΓU : M.mem Γ U := (thickSpec Γ).mpr
    ⟨fun x hx => δX x (strong.1.1 x hx), Γ, strong, fun _ hx => hx⟩
  refine ⟨Γ, H, c, strong, Γbase, hull, hSub, bc, cΩ, cH, missing, first, ?_⟩
  intro x xc
  constructor
  · intro hx
    by_cases hit : M.mem x Q
    · exact hit
    · have small := limit.1.transitive c cΩ x xc
      rcases first x small hx hit with eq | cx
      · subst x
        exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) c xc).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) c
          ((limit.1.mem cΩ).transitive x xc c cx)).elim
  · intro hx
    exact ((defSpec x).mp hx).2 Γ ΓU H hull

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
