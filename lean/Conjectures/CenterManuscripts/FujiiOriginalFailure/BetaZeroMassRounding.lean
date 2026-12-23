import Mathlib
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Real
namespace Fujii.BetaMassCalc


theorem seven_terms_lt_pi_div_sixteen :
    log 3/3 - log 5/5 + log 7/7 - log 9/9 + log 11/11 - log 13/13 + log 15/15
      - (log 17/17)/2 < π/16 := by
  have h3 : log 3 < 1.09862 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval  [prec := 30]
  have h5 : 1.60943 < log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; dyadic_interval  [prec := 30]
  have h7 : log 7 < 1.94592 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval  [prec := 30]
  have h9 : 2.19722 < log 9 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; dyadic_interval  [prec := 30]
  have h11 : log 11 < 2.39790 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval  [prec := 30]
  have h13 : 2.56494 < log 13 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; dyadic_interval  [prec := 30]
  have h15 : log 15 < 2.70806 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval  [prec := 30]
  have h17 : 2.83321 < log 17 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; dyadic_interval  [prec := 30]
  linarith only [h3,h5,h7,h9,h11,h13,h15,h17,Real.pi_gt_d2]

end Fujii.BetaMassCalc
