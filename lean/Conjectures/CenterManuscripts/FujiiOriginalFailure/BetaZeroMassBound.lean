import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassOne
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassTail
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassRounding

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set MeasureTheory
namespace Fujii.BetaMassCalc

private def tail (c : ℝ) := ∫ t in Ioi c, tile t * kernel t

private lemma bin_mass {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    tail n - tail ((n:ℝ)+2) = (if n % 4 = 1 then 1 else 0) * (logQuot ((n:ℝ)+2) - logQuot n) := by
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hab : (n:ℝ) ≤ n+2 := by linarith
  have hpos {x : ℝ} (hx : x ∈ uIcc (n:ℝ) (n+2)) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact zero_lt_one.trans_le (ha.trans hx.1)
  have hc : ContinuousOn kernel (uIcc (n:ℝ) (n+2)) := by
    intro x hx
    have h := hpos hx
    unfold kernel
    exact ((continuousAt_const.sub (Real.continuousAt_log h.ne')).div (continuousAt_id.pow 2)
      (pow_ne_zero 2 h.ne')).continuousWithinAt
  calc
    tail n - tail ((n:ℝ)+2) = ∫ t in (n:ℝ)..(n+2), tile t * kernel t :=
      intervalIntegral.integral_Ioi_sub_Ioi (tile_kernel_integrable.mono_set (Ioi_subset_Ioi ha)) hab
    _ = ∫ t in (n:ℝ)..(n+2), (if n % 4 = 1 then 1 else 0) * kernel t := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by rw [tile_bin hodd ht])
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ logQuot_hasDeriv (hpos hx)) hc.intervalIntegrable]


theorem beta_deriv_one_le_seven : (deriv chi4.LFunction 1).re ≤
    logQuot 3 - logQuot 5 + logQuot 7 - logQuot 9 + logQuot 11 - logQuot 13 + logQuot 15
      - logQuot 17 / 2 := by
  rw [beta_deriv_one_integral]
  change tail 1 ≤ _
  have h1 := bin_mass (n:=1) (by decide) (by decide)
  have h3 := bin_mass (n:=3) (by decide) (by decide)
  have h5 := bin_mass (n:=5) (by decide) (by decide)
  have h7 := bin_mass (n:=7) (by decide) (by decide)
  have h9 := bin_mass (n:=9) (by decide) (by decide)
  have h11 := bin_mass (n:=11) (by decide) (by decide)
  have h13 := bin_mass (n:=13) (by decide) (by decide)
  have h15 := bin_mass (n:=15) (by decide) (by decide)
  have ht : tail 17 ≤ -logQuot 17 / 2 := derivative_tail_le
  have hz : logQuot 1 = 0 := by simp [logQuot]
  norm_num [hz] at h1 h3 h5 h7 h9 h11 h13 h15
  linarith only [h1,h3,h5,h7,h9,h11,h13,h15,ht]

end Fujii.BetaMassCalc
namespace Fujii
open BetaMassCalc


theorem beta_logDeriv_one_re_lt_quarter : (logDeriv chi4.LFunction 1).re < 1/4 := by
  have hd : (deriv chi4.LFunction 1).re < Real.pi/16 :=
    beta_deriv_one_le_seven.trans_lt seven_terms_lt_pi_div_sixteen
  have hden : (Real.pi:ℂ)/4 = ((Real.pi/4:ℝ):ℂ) := by push_cast; rfl
  rw [logDeriv_apply,beta_at_one,hden,Complex.div_ofReal_re]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [hd]

end Fujii
