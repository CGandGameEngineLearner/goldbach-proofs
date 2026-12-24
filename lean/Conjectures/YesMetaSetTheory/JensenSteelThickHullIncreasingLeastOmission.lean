import YesMetaZFC.SetTheory.FinitaryHull
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIncreasingLeastOmission.ThickHullGap

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullIncreasingLeastOmission :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Zf := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Zf)
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let inIntersection := fun (ω X T K U x : M.Domain) =>
    M.mem x X ∧ ∀ A, M.mem A U → ∀ H, hull ω X T K A H → M.mem x H
  let strongThick := fun (δ τ allowed C : M.Domain) =>
    (M.MemberSubset C δ ∧ YesMetaZFC.SetTheory.Ideal.Oc_unbounded_d δ C ∧
      ∀ η, M.mem η δ → M.IsCofinality I τ η → YesMetaZFC.SetTheory.Ideal.Oc_acc_d C η → M.mem η C) ∧
      M.MemberSubset C allowed
  let thick := fun (X δ τ allowed A : M.Domain) =>
    M.MemberSubset A X ∧ ∃ C, strongThick δ τ allowed C ∧ M.MemberSubset C A
  ∀ {ω Ω δ κ τ X allowed T D K U Q base H₀ g b : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κ δ) (regular : M.IsCofinality I τ τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : thick X δ τ allowed X)
    (baseThick : thick X δ τ allowed base)
    (limit : M.IsLimitOrdinal Ω) (ΩX : M.MemberSubset Ω X)
    (fn : M.IsSetFunctionFromTo I K D X)
    (thickSpec : ∀ A, M.mem A U ↔ thick X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ inIntersection ω X T K U x)
    (oldHull : YesMetaZFC.SetTheory.Fc_hull_d I ω X T K base H₀)
    (bΩ : M.mem b Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ A H, strongThick δ τ allowed A → YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A H →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y H) ∧ M.mem x y),
    ∃ Γ H c, strongThick δ τ allowed Γ ∧ M.MemberSubset Γ base ∧
      YesMetaZFC.SetTheory.Fc_hull_d I ω X T K Γ H ∧ M.MemberSubset H H₀ ∧
      M.mem b c ∧ M.mem c Ω ∧ M.mem c H ∧ ¬ M.mem c Q ∧
      (∀ x, M.mem x Ω → M.mem x H → ¬ M.mem x Q → (x = c ∨ M.mem c x)) ∧
      ∀ x, M.mem x c → (M.mem x H ↔ M.mem x Q) := by
  intro M V
  dsimp only
  intro ω Ω δ κ τ X allowed T D K U Q base H₀ g b
  intro hω hcf regular ωΩ τΩ Ωκ δX top baseThick limit ΩX fn thickSpec defSpec oldHull
  intro bΩ gΩ bounded cofinal
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_hull_refine_gap_l
    V hω hcf regular ωΩ τΩ Ωκ δX top baseThick limit ΩX fn thickSpec defSpec oldHull
    bΩ gΩ bounded cofinal
