import Conjectures.CenterManuscripts.FujiiCriticalExponent.Cubes
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Finite
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroResidues
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Conjectures.CenterManuscripts.FujiiOriginalFailure.EffectiveAssembly

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: EffectiveAssembly
-/

noncomputable section
open Real Set
namespace Fujii.EffectiveAssembly
open CubeBounds LargeScaleArithmetic

theorem exp_le_squareMean {a : ℝ} (ha : 0 < a) :
    exp (-eulerMascheroniConstant / (2 * a)) ≤ squareMean a := by
  let t := 1 / (2 * a)
  have ht : 0 < t := by dsimp [t]; positivity
  have hx : 0 < 1 + t := by linarith
  have hd : HasDerivAt (log ∘ Gamma) (-eulerMascheroniConstant) 1 := by
    simpa [Function.comp_def, Gamma_one] using
      Real.hasDerivAt_Gamma_one.log (by simp : Gamma 1 ≠ 0)
  have h := convexOn_log_Gamma.le_slope_of_hasDerivAt (x := 1) (y := 1+t) (show (0 : ℝ) < 1 by norm_num)
    hx (by linarith : 1 < 1 + t) hd
  simp only [slope_def_field, Function.comp_apply, Gamma_one, log_one, sub_zero, add_sub_cancel_left] at h
  have hlog := (le_div_iff₀ ht).mp h
  calc
    exp (-eulerMascheroniConstant / (2 * a)) = exp (-eulerMascheroniConstant * t) := by
      congr 1; dsimp [t]; ring
    _ ≤ exp (log (Gamma (1 + t))) := exp_le_exp.mpr hlog
    _ = squareMean a := exp_log (Gamma_pos_of_pos hx)

theorem squareMean_gt_09715 {a : ℝ} (ha : 10 ≤ a) : 0.9715 < squareMean a :=
  (square_mean_exp_gt ha).trans_le (exp_le_squareMean (by linarith))

def MangoldtUpperAt (a X : ℝ) : Prop :=
  (∑' n : ℕ, mangoldtTerm a X n) ≤
    sqrt X / log X * (max (oscillation a (log X)) 0 + 0.44 / log X) + 100 / (sqrt X * log X)

def SquareLowerAt (a X : ℝ) : Prop :=
  sqrt X / (log X)^2 * ((log X + 2) * squareMean a - 0.003) - 1/2 ≤ oddPrimeSquares a X / 2

private theorem scaled_remainder_eq {X : ℝ} (hX : 0 < X) :
    (log X)^2 / sqrt X * (2 * X^(1/3 : ℝ) / 45 - 2) + 100 * log X / X = remainder (log X) := by
  have hcube : X^(1/3 : ℝ) / sqrt X = exp (-log X / 6) := by
    rw [sqrt_eq_rpow, ← rpow_sub hX, rpow_def_of_pos hX]
    congr 1; ring
  have hhalf : (sqrt X)⁻¹ = exp (-log X / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hX, ← exp_neg]
    congr 1; ring
  have hfull : X⁻¹ = exp (-log X) := by rw [exp_neg, exp_log hX]
  rw [remainder, ← hcube, ← hhalf, ← hfull]
  ring

theorem scaled_display_of_bounds {a X : ℝ} (ha : 10 ≤ a) (hX : (10 : ℝ)^6 ≤ X)
    (hM : MangoldtUpperAt a X) (hS : SquareLowerAt a X) :
    (log X)^2 / sqrt X * expRace a X ≤
      log X * (max (oscillation a (log X)) 0 - squareMean a) + 0.44 - 1.940 + remainder (log X) := by
  let y := log X
  let s := sqrt X
  let v := max (oscillation a y) 0
  let m := squareMean a
  have hpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hy : 0 < y := log_pos (lt_of_lt_of_le (by norm_num) hX)
  have hs : 0 < s := sqrt_pos_of_pos hpos
  change (∑' n : ℕ, mangoldtTerm a X n) ≤ s/y * (v + 0.44/y) + 100/(s*y) at hM
  change s/y^2 * ((y+2)*m - 0.003) - 1/2 ≤ oddPrimeSquares a X / 2 at hS
  have hprime : expRace a X ≤ s/y * (v + 0.44/y) + 100/(s*y) - s/y^2 * ((y+2)*m - 0.003) +
      (2 * X^(1/3 : ℝ) / 45 - 2) := by
    linarith only [expRace_lt_mangoldt_sub_squares ha hX, hM, hS, cube_offset_rounding]
  have herr : y^2/s * (100/(s*y)) = 100*y/X := calc
    _ = 100*y/s^2 := by field_simp [hy.ne', hs.ne']
    _ = _ := by rw [show s^2 = X from sq_sqrt hpos.le]
  calc
    y^2/s * expRace a X ≤ _ := mul_le_mul_of_nonneg_left hprime (div_nonneg (sq_nonneg y) hs.le)
    _ = y*(v-m) + 0.44 + (-2*m + 0.003) + (y^2/s * (2 * X^(1/3 : ℝ)/45 - 2) + 100*y/X) := by
      rw [← herr]
      field_simp [hy.ne', hs.ne']
      ring
    _ ≤ y*(v-m) + 0.44 - 1.940 + remainder y := by
      rw [scaled_remainder_eq hpos]
      linarith only [square_constant_rounding (squareMean_gt_09715 ha)]

theorem expRace_large_of_inputs {a X : ℝ} (ha : 10 ≤ a) (hX : (10 : ℝ)^6 ≤ X)
    (hM : MangoldtUpperAt a X) (hS : SquareLowerAt a X)
    (hcrit : IsLUB (range (oscillation a)) (squareMean a)) :
    expRace a X < -0.8 * sqrt X / (log X)^2 := by
  apply expRace_lt_of_large_display hX _ hcrit (scaled_display_of_bounds ha hX hM hS)
  exact (by norm_num : (0 : ℝ) ≤ 0.9715).trans (squareMean_gt_09715 ha).le

theorem lemma_two_one_of_inputs {a : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hM : ∀ X : ℝ, (10 : ℝ)^6 ≤ X → MangoldtUpperAt a X)
    (hS : ∀ X : ℝ, (10 : ℝ)^6 ≤ X → SquareLowerAt a X)
    (hcrit : IsLUB (range (oscillation a)) (squareMean a)) :
    (∀ X : ℝ, 0 < X → expRace a X < 0) ∧
    (∀ X : ℝ, (10 : ℝ)^6 ≤ X → expRace a X < -0.8 * sqrt X / (log X)^2) := by
  have hlarge (X : ℝ) (hX : (10 : ℝ)^6 ≤ X) := expRace_large_of_inputs ha hX (hM X hX) (hS X hX) hcrit
  refine ⟨?_, hlarge⟩
  intro X hX
  rcases le_or_gt X ((10 : ℝ)^6) with hfin | hbig
  · exact expRace_finite_scales ha ha' hX (by norm_num at hfin ⊢; exact hfin)
  · have hy := log_pos (lt_trans (by norm_num : (1 : ℝ) < 10^6) hbig)
    exact (hlarge X hbig.le).trans (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (sqrt_pos_of_pos hX)) (sq_pos_of_pos hy))

end Fujii.EffectiveAssembly

end
