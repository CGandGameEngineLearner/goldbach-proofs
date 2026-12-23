import Conjectures.CenterManuscripts.FujiiOriginalFailure.PrimePowerInversion

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter Set MeasureTheory
namespace Fujii


def logWeightedTerm (a r y : ℝ) (n : ℕ) : ℂ :=
  signedMangoldt n / (Real.log n : ℂ) * inverseKernel a r (n / Real.exp y)

private theorem dampedTerm_factor (a r y u : ℝ) (n : ℕ) :
    dampedMangoldtTerm a r y n u =
      (Real.exp (-Real.log n * u) : ℂ) * dampedMangoldtTerm a r y n 0 := by
  simp only [dampedMangoldtTerm,mul_zero,Real.exp_zero,Complex.ofReal_one,mul_one]
  ring

private theorem dampedTerm_zero_of_le_one (a r y : ℝ) {n : ℕ} (hn : n ≤ 1) (u : ℝ) :
    dampedMangoldtTerm a r y n u = 0 := by
  interval_cases n <;> simp [dampedMangoldtTerm,signedMangoldt,ArithmeticFunction.vonMangoldt_apply_one]

private theorem dampedTerm_integrable (a r y : ℝ) (n : ℕ) :
    IntegrableOn (dampedMangoldtTerm a r y n) (Ioi 0) := by
  by_cases hn : n ≤ 1
  · rw [show dampedMangoldtTerm a r y n = 0 from funext (dampedTerm_zero_of_le_one a r y hn)]
    exact integrable_zero _ _ _
  have hlog := Real.log_pos (by exact_mod_cast Nat.lt_of_not_ge hn : 1 < (n : ℝ))
  rw [show dampedMangoldtTerm a r y n = _ from funext fun u ↦ dampedTerm_factor a r y u n]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlog) 0).ofReal.mul_const _

private theorem dampedTerm_integral (a r y : ℝ) (n : ℕ) :
    ∫ u in Ioi 0, dampedMangoldtTerm a r y n u = logWeightedTerm a r y n := by
  by_cases hn : n ≤ 1
  · simp_rw [dampedTerm_zero_of_le_one a r y hn]
    interval_cases n <;> simp [logWeightedTerm,signedMangoldt,ArithmeticFunction.vonMangoldt_apply_one]
  have hlog := Real.log_pos (by exact_mod_cast Nat.lt_of_not_ge hn : 1 < (n : ℝ))
  rw [show (fun u ↦ dampedMangoldtTerm a r y n u) = _ from funext fun u ↦ dampedTerm_factor a r y u n, integral_mul_const, integral_complex_ofReal,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hlog),mul_zero,Real.exp_zero,neg_div_neg_eq]
  simp [dampedMangoldtTerm,logWeightedTerm,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]

private theorem dampedTerm_norm_integral (a r y : ℝ) (n : ℕ) :
    ∫ u in Ioi 0, ‖dampedMangoldtTerm a r y n u‖ = ‖dampedMangoldtTerm a r y n 0‖ / Real.log n := by
  by_cases hn : n ≤ 1
  · simp_rw [dampedTerm_zero_of_le_one a r y hn]; simp
  have hlog := Real.log_pos (by exact_mod_cast Nat.lt_of_not_ge hn : 1 < (n : ℝ))
  calc
    _ = ∫ u in Ioi 0, Real.exp (-Real.log n*u) * ‖dampedMangoldtTerm a r y n 0‖ := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro u _
      dsimp only
      rw [dampedTerm_factor a r y u n,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    _ = _ := by rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hlog),mul_zero,Real.exp_zero,neg_div_neg_eq]; ring

private theorem dampedTerm_summable_norm_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    Summable (fun n : ℕ ↦ ∫ u in Ioi 0, ‖dampedMangoldtTerm a r y n u‖) := by
  have hs := (dampedMangoldt_hasSum ha hr (le_refl 0) y).summable.norm
  apply (hs.div_const (Real.log 2)).of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  intro n
  rw [dampedTerm_norm_integral]
  by_cases hn : n ≤ 1
  · simp [dampedTerm_zero_of_le_one a r y hn]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega)))



theorem logWeighted_hasSum {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    HasSum (logWeightedTerm a r y)
      (∫ u in Ioi 0, VerticalIntegral' (shiftedIntegrand a r u y) 2) := by
  have h := hasSum_integral_of_summable_integral_norm (dampedTerm_integrable a r y)
    (dampedTerm_summable_norm_integral ha hr y)
  rw [setIntegral_congr_fun (f := fun u ↦ ∑' n, dampedMangoldtTerm a r y n u)
    measurableSet_Ioi (fun u hu ↦ (dampedMangoldt_hasSum ha hr (le_of_lt hu) y).tsum_eq)] at h
  simpa only [dampedTerm_integral] using h

end Fujii
