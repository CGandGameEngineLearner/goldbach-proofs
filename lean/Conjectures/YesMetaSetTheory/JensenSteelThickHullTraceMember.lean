import Conjectures.YesMetaSetTheory.JensenSteelThickHullIncreasingLeastOmission.ThickHullDef

open YesMetaZFC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.InnerModel.NoWoodin

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullTraceMember :
    ∀ {M : Structure} (V : M.Models ZFC),
    let Z := ZFC.models_zf_l V
    let I := kp_pair_l (ZF.modelsKP Z)
    ∀ {ω Ω δ κ τ X allowed T D K μ base x : M.Domain},
      M.IsOmega ω →
      M.IsCofinality I κ δ →
      M.IsRegularCardinal I τ →
      M.mem ω Ω →
      M.mem τ Ω →
      M.MemberSubset Ω κ →
      M.MemberSubset δ X →
      Js_thick_d I X δ τ allowed X →
      Js_thick_d I X δ τ allowed base →
      M.mem μ Ω →
      M.MemberSubset μ X →
      M.IsSetFunctionFromTo I K D X →
      M.mem x μ →
      ∃ U Q Γ H,
        (∀ A, M.mem A U ↔ Js_thick_d I X δ τ allowed A) ∧
        (∀ y, M.mem y Q ↔ Js_thick_def_member_d I ω X T K U y) ∧
        Fc_closed_d I ω T K Q ∧
        Js_strong_thick_d I δ τ allowed Γ ∧
        M.MemberSubset Γ base ∧
        Fc_hull_d I ω X T K Γ H ∧
        (M.mem x H ↔ M.mem x Q) := by
  intro M V Z I
  intro ω Ω δ κ τ X allowed T D K μ base x hω hcf regular ωΩ τΩ Ωκ δX top baseThick small inside fn xμ
  obtain_dep ⟨U, Q, Γ, H, spec, definition, closedQ, strong, Γbase, hull, trace⟩ :=
    js_thick_hull_trace_l V hω hcf regular ωΩ τΩ Ωκ δX top baseThick small inside fn
  exact ⟨U, Q, Γ, H, spec, definition, closedQ, strong, Γbase, hull, trace x xμ⟩
