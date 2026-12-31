import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_Stacking_RegularHullCertifiedSuccessor

open YesMetaZFC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.InnerModel.Stacking
open YesMetaZFC.SetTheory.Internal

theorem Conjectures.YesMetaSetTheory.JensenSteelStackingPseudoKCompletion :
    ∀ {M : Structure} (C : M.Models ZFC),
    ∀ {ω κ γ lam Stack E Full F : M.Domain},
      Stacking_hull_collapse_fragment_d C ω κ γ lam Stack E Full F →
      ∀ {c₀ S A R d₁ V B T e₂ U C' W q j p : M.Domain},
      ∀ (kp : M.Models KP),
      ∀ (src : Spred_d (kp_pair_l kp) c₀ S A R)
        (short : Spred_d (kp_pair_l kp) d₁ V B T)
        (full : Spred_d (kp_pair_l kp) e₂ U C' W),
      Spred_s0map_d (kp_pair_l kp) c₀ R d₁ T q src.1 short.1 →
      Spred_s0map_d (kp_pair_l kp) d₁ T e₂ W j short.1 full.1 →
      M.MemberSubset Stack S →
      M.TransitiveSet S →
      M.TransitiveSet V →
      Rd_entry_d κ lam q →
      (∀ x, M.mem x lam → Rd_entry_d x x j) →
      (∀ {x y}, Rd_entry_d x y Full → Rd_entry_d x y p) →
      (∀ {x g y}, Rd_entry_d x g q → Rd_entry_d x y p → Rd_entry_d g y j) →
      ∃ D, (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧
        ∀ x z, Rd_entry_d x z F ↔ M.mem x D ∧ Rd_entry_d x z q := by
  intro M C ω κ γ lam Stack E Full F cert c₀ S A R d₁ V B T e₂ U C' W q j p kp src short full shortMap factor stackInSource ts tv kLam fixedFactor derived commute
  exact stacking_regular_hull_cert_true_support_l C cert kp src short full shortMap factor
    stackInSource ts tv kLam fixedFactor derived commute
