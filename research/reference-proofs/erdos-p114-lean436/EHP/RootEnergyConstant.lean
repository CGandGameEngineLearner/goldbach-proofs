module

public import EHP.EqualPairRootEnergy
public import EHP.SineRootBeta
public import EHP.BetaHalfBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace EHP

theorem equalPairConstant_eq_beta :
    equalPairConstant = (realBetaIntegral (3/4) (3/4))^2 / Real.pi := by
  rw [equalPairConstant, sineRootIntegral_eq_diagonal_beta, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

set_option maxHeartbeats 1000000 in
theorem root_energy_beta_lower : (847/500 : ℝ) ≤ realBetaIntegral (3/4) (3/4) := by
  have hsum : (14247/10000 : ℝ) ≤ betaHalfPartial (3/4) 12 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm,
      pochhammerCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1/2 : ℝ)^((3 : ℝ)/4))^4 = 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((1/2 : ℝ)^((3 : ℝ)/4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hpref : (44/37 : ℝ) ≤ 2 * (1/2 : ℝ)^((3 : ℝ)/4) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [hpow]
    norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3/4) (by norm_num) (by norm_num) 12).1
  have hm := mul_le_mul hpref hsum (by norm_num : (0 : ℝ) ≤ 14247/10000) (by positivity)
  norm_num at hm
  linarith

/-- A rational lower certificate for the universal two-root constant. -/
theorem equalPairConstant_gt : (913/1000 : ℝ) < equalPairConstant := by
  rw [equalPairConstant_eq_beta, lt_div_iff₀ Real.pi_pos]
  have hb := root_energy_beta_lower
  have hp := Real.pi_lt_d4
  nlinarith

end EHP
