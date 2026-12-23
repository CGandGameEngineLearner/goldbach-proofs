import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ZetaValues

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Real Finset
namespace Fujii.SharpnessFortyFive


def X : ℝ := (4 : ℝ) ^ (-1 / 45 : ℝ)

lemma X_pos : 0 < X := Real.rpow_pos_of_pos (by norm_num) _

lemma sqrt_X : Real.sqrt X = (4 : ℝ) ^ (-1 / 90 : ℝ) := by
  rw [X, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num


lemma gamma_bias_lt : Real.sqrt X * (Real.Gamma (1 / 90) / 90) < 985 / 1000 := by
  have hc := (Real.convexOn_Gamma.2 : ∀ ⦃x : ℝ⦄, x ∈ Set.Ioi 0 → ∀ ⦃y : ℝ⦄, y ∈ Set.Ioi 0 →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a+b=1 → _ )
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 89/90 by norm_num) (show (0 : ℝ) ≤ 1/90 by norm_num) (by norm_num)
  norm_num [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hc
  have hg := Real.Gamma_add_one (show (1 / 90 : ℝ) ≠ 0 by norm_num)
  norm_num at hg
  have hg' : Real.Gamma (1 / 90) / 90 ≤ 1 := by linarith only [hc, hg]
  have hp : (Real.sqrt X) ^ (90 : ℕ) = 1 / 4 := by
    rw [sqrt_X, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hs : Real.sqrt X < 985 / 1000 := by
    by_contra! h
    have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 985 / 1000) h 90
    rw [hp] at h'
    norm_num at h'
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hg').trans_lt hs

lemma exp_four_bounds : 109 / 2 < Real.exp 4 ∧ Real.exp 4 < 55 := by
  have h : Real.exp 4 = (Real.exp 1)^4 := by simp [Real.exp_nat_mul]
  rw [h]
  constructor
  · exact lt_of_lt_of_le (by norm_num : 109 / 2 < (2.7182818283 : ℝ)^4)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 4) (by norm_num)

lemma conductor_term_neg : Real.exp (-4) * (Real.log (4 / Real.pi) - Real.eulerMascheroniConstant) < 0 := by
  apply mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr _)
  have h := Real.log_le_sub_one_of_pos (show 0 < 4 / Real.pi by positivity)
  have hp : 4 / Real.pi < 3 / 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  linarith [Real.one_half_lt_eulerMascheroniConstant]


lemma prime_error_majorant_lt :
    5 * (∑' n : ℕ, 1 / ((n : ℝ) + 3)^45) < 1 / 10^18 := by
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) + 3)^45
  let g (n : ℕ) : ℝ := (1 / (3 : ℝ)^43) * (1 / ((n+3 : ℕ) : ℝ)^2)
  have hsum := (hasSum_zeta_two.summable.comp_injective (add_left_injective (3 : ℕ)))
  have hg : Summable g := hsum.mul_left _
  have hle (n : ℕ) : f n ≤ g n := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (show 3 ≤ (n : ℝ)+3 by linarith [Nat.cast_nonneg (α := ℝ) n]) 43
    dsimp [f, g]; push_cast
    rw [show 45 = 43 + 2 by decide, pow_add, ← one_div_mul_one_div]
    gcongr
  have hf : Summable f := Summable.of_nonneg_of_le (fun n ↦ by dsimp [f]; positivity) hle hg
  have hsub := hsum.tsum_le_tsum_of_inj (· + 3) (add_left_injective (3 : ℕ))
    (fun n _ ↦ by positivity) (fun n ↦ le_rfl) hasSum_zeta_two.summable
  have h := hf.tsum_le_tsum hle hg
  simp only [g, tsum_mul_left, hasSum_zeta_two.tsum_eq] at h hsub
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
  change 5 * (∑' n, f n) < _
  calc
    _ ≤ 5 * ((1 / (3 : ℝ)^43) * (Real.pi^2 / 6)) := by gcongr; exact h.trans (by gcongr)
    _ ≤ 5 * ((1 / (3 : ℝ)^43) * (4^2 / 6)) := by gcongr
    _ < _ := by norm_num

end Fujii.SharpnessFortyFive
