module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ScalarColumnImage

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open ProdUnivSuccAboveSumUnivSuccAboveTheory
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : mvPolynomialMatrix A) (n : ℕ) {δ h R : ℝ}

theorem idealMembershipBound_2 (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (recInl_3 c n δ h).idealMembership ≤ δ + h + c.idealMembership := by
  have h0 := c.valueNonneg_30
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (normEqS hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.normBoundInProof_6 p.2, normEqS hδ]

theorem recInlNeZero (hc : ∃ ω, c.T ω ≠ 0) {u : mvPolynomialMatrix A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (evalEqZero s (recInl_3 c n δ h) u).T ≠ 0 := symNeZero n 0 0 hc hu

private theorem logBound_378 (hR : c.idealMembership ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.valueNonneg_30.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem mvPolynomialLeLog (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (recInl_3 c n δ h).mvPolynomialInProof_4 F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((evalEqZero (δ + h) (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((mvPolynomialMatrix.subInProof_9 A).shift !₂[0, δ]).T ω ≠ 0 := valueNeZero_43
  have hd : dist (!₂[0, δ + h] : EuclideanPlane) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← addIdentity_172, add_sub_cancel_left, normEqS hh]
  have hShiftIdentity_2 : submoduleMatrixSubmodule (δ + h) (mvPolynomialMatrix.subInProof_9 A) ((mvPolynomialMatrix.subInProof_9 A).shift !₂[0, δ]) =
      (submoduleMatrixSubmodule h (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A)).shift !₂[0, δ] := by
    refine eqUpdateIffEq (submoduleMatrixSubmodule h (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : EuclideanPlane) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, addIdentity_172, add_comm h]
    · rfl
  have h₀ := zModIdentity_69 F 0 (recInl_3 c n δ h) (mvPolynomialMatrix.subInProof_9 A)
  have h₁ := symBound F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := symLeZMod F n (δ + h) hc hu
  have hNeInProof : (submoduleMatrixSubmodule 0 (recInl_3 c n δ h) (mvPolynomialMatrix.subInProof_9 A)).T ≠ 0 := symNeZero n 0 0 hc valueNeZero_43
  rw [← recInlEqSym, kroneckerMapTraceEnd.shiftEqZMod F _ hNeInProof, hd] at h₁
  rw [hShiftIdentity_2, kroneckerMapTraceEnd.shiftEqZMod F _ (valueNeZero_56 h valueNeZero_43), zModEqLog F hh] at h₂
  rw [zModIdentity_69, mvPolynomialMatrix.mvPolynomialInProof_4]
  linarith

open Classical in
theorem adjoinIdentityLeZMod (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.idealMembership ≤ R) :
    (adjoinIdentity (δ + h) (fun _ : Unit => mvPolynomialMatrix.productSubmodules fun _ : Fin (n + 1) => mvPolynomialMatrix.subInProof_9 A)
        (fun i : Fin (n + 1) => mvPolynomialMatrix.productSubmodules fun p => if p = i then mvPolynomialMatrix.subInProof_9 A else c) fun _ _ => 1).zMod_7 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (evalEqZero δ (recInl_3 c n δ h) (mvPolynomialMatrix.subInProof_9 A)).zMod_7 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := rowLeSym F n (δ + h) hc hR
  have h₂ := symBound F n (δ + h) !₂[0, δ] hc valueNeZero_43 0
  rw [dist_zero_right, normEqS hδ] at h₂
  rw [zModIdentity_69, recInlEqSym_2]
  refine h₁.trans ?_
  linarith [logBound_378 c n hR]

theorem evalIffLeZMod (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.idealMembership ≤ R) :
    (evalEqZero δ (recInl_3 c n δ h) (c.evalIff (h / (δ + h)))).zMod_7 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((evalEqZero (δ + h) (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((evalEqZero (δ + h) (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F + (δ + h) * Real.log (Fintype.card A)) +
        ((evalEqZero (δ + h) (mvPolynomialMatrix.subInProof_9 A) (c.evalIff 0)).zMod_7 F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := symBound_2 F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (symLeZMod_2 F n (δ + h) hc hR).trans (add_le_add_right (logBound_378 c n hR) _)
  have hB := (symLeZMod F n (δ + h) (u := c.evalIff 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [zModIdentity_69, zModIdentity_69, zModIdentity_69, recInlEqSym_2]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end ArithmeticProofFramework.FlatRealization
