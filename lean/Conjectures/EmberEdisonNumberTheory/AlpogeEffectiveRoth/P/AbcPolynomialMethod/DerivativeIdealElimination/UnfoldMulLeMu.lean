import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOverMemSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOverMemNull

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem logNonneg_35 (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (IsOpenIsConnectedCondition F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [IsOpenIsConnectedCondition, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans
        (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem unfoldMulLeMu : ExplicitBoundsRothTheoremCondition_2 := by
  unfold ExplicitBoundsRothTheoremCondition_2
  intro hBad splittingFieldInProof h6Impl ofSymmApply naturalInProof_54 hprimInProof_4 hRootInProof_3 hNV n d k K h e t₀ ν κ hd hκ hA boundsInProof
  obtain ⟨hn, ht₀, hIntermediateFieldNonneg, hh, hMulEqMulLeMul, hk3⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, hHprim, hAdjoinMembership⟩ := hBad d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine hHprim.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [logNonneg_35 F]))
    exact_mod_cast hk3
  intro x y hx hy hxy hF0 p hp hkp hpD lam s τ hlam hs inlInProof_57 hAddBound_31 hτ1 hAddBound_30 hτ2 hAddBound_34
  have hDvdMulOfDvdRightIdentity : ¬ (p : ℤ) ∣ D := fun h' => hpD (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => hpD (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := hAdjoinMembership p hDvdMulOfDvdRightIdentity
  obtain ⟨α, β, depInProof_134, hprim, hind⟩ := splittingFieldInProof p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, hAevalGtElim, hQ, hQMemSubfield⟩ := boundsInProof p α β hprim
  obtain ⟨f, δ, rEqZero, hfh, hδ, hSubfieldArithmeticRoth⟩ := naturalInProof_54 n e p hn (by omega) (ResidueGeometry.PrimeFieldClosure p) Q e hAevalGtElim hQ le_rfl
  refine ⟨grpOver p _ _ (X 0 * X 1) ^ (2 * h), ?_, hNV p n h F x y hn hpxy⟩
  refine grpOverMemNull hprimInProof_4 hn rEqZero hfh (by omega) hMulEqMulLeMul hQ hSubfieldArithmeticRoth (fun I hI => ?_) hAddBound_31 hAddBound_30
  refine grpOverMemSubmodule_5 hRootInProof_3 h6Impl ofSymmApply hn (by omega) hF.1 depInProof_134 hprim hind hQ hQMemSubfield hIntermediateFieldNonneg
      (by omega) hκ hlam hs
    inlInProof_57 hAddBound_31 hτ1 hAddBound_30 hτ2 hAddBound_34 I ?_
  have h4 : (t₀ : ℝ) + 4 * n ≤ ν + 1 := by exact_mod_cast ht₀
  linarith

end ExplicitBounds.RothTheorem
