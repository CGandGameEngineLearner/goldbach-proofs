import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassIdentity
import Conjectures.CenterManuscripts.FujiiOriginalFailure.EffectiveBetaResidue

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex GBLinnikMajorAnalyticCompletedZeros.Primitive
namespace Fujii


theorem beta_rootNumber_one : chi4.rootNumber = 1 := by
  have hL : chi4.LFunction (1/2) ≠ 0 := by
    have hp := beta_re_pos_of_real_pos (σ := 1/2) (by norm_num)
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hp
    intro he
    rw [he] at hp
    exact (lt_irrefl _ hp)
  have hC : betaCompletion (1/2) ≠ 0 := by
    intro he
    change completion chi4 (1/2) = 0 at he
    exact hL (by rw [uncomplete_apply chi4 (by norm_num : 0 < (1/2:ℂ).re),he,zero_mul])
  have hrefl := betaCompletion_reflect (1/2)
  rw [show (1:ℂ)-1/2 = 1/2 by ring] at hrefl
  exact mul_right_cancel₀ hC (hrefl.symm.trans (one_mul _).symm)


theorem beta_at_one : chi4.LFunction 1 = (Real.pi:ℂ)/4 := by
  have hodd : chi4.Odd := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]
    norm_num
  have h0 := chi4.LFunction_eq_completed_div_gammaFactor 0 (.inr (by decide))
  rw [EffectiveMangoldt.beta_at_zero,hodd.gammaFactor_def,zero_add,Gammaℝ_one,div_one] at h0
  have hpow : (4:ℂ)^(1/2:ℂ) = 2 := by
    have h : (4:ℝ)^(1/2:ℝ) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
    simpa only [Complex.ofReal_cpow (by norm_num : 0 ≤ (4:ℝ)),Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg Complex.ofReal h
  have hC := betaCompletion_reflect 0
  simp only [sub_zero,beta_rootNumber_one,one_mul,betaCompletion,completion,Nat.cast_ofNat,
    zero_div,Complex.cpow_zero,hpow,← h0] at hC
  have hg : chi4.gammaFactor 1 = (Real.pi:ℂ)⁻¹ := by
    rw [hodd.gammaFactor_def,Gammaℝ_def,show -(1+1:ℂ)/2 = -1 by ring,
      show (1+1:ℂ)/2 = 1 by ring,Complex.cpow_neg_one,Gamma_one,mul_one]
  have hc1 : chi4.completedLFunction 1 = 1/4 := by linear_combination (1/2:ℂ) * hC
  rw [chi4.LFunction_eq_completed_div_gammaFactor 1 (.inl one_ne_zero),hg,hc1,div_inv_eq_mul]; ring

end Fujii
