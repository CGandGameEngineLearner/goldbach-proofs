import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveBounds
import Conjectures.CenterManuscripts.FujiiOriginalFailure.PrimePowerInversion
import Mathlib.Analysis.PSeries

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Real
namespace Fujii.SharpnessFortyFive


def errorTerm (n : ℕ) : ℝ :=
  (signedMangoldt n).re *
    ((1 - exp (-(4 / (n : ℝ)^45))) / n - exp (-(4 * (n : ℝ)^45)))


def primeError : ℝ := ∑' k : ℕ, errorTerm (k + 3)

private lemma signedMangoldt_re_abs_le (n : ℕ) (hn : 0 < (n : ℝ)) :
    |(signedMangoldt n).re| ≤ (n : ℝ) := by
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hc := chi4.norm_le_one (n : ZMod 4)
  calc
    _ ≤ ‖signedMangoldt n‖ := Complex.abs_re_le_norm _
    _ = ‖chi4 (n : ZMod 4)‖ * ArithmeticFunction.vonMangoldt n := by
      rw [signedMangoldt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
    _ ≤ ArithmeticFunction.vonMangoldt n := mul_le_of_le_one_left hΛ hc
    _ ≤ log n := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ n := (log_le_sub_one_of_pos hn).trans (by linarith)

private lemma directWeight_bound {x : ℝ} (hx : 1 ≤ x) :
    x * exp (-(4 * x^45)) ≤ 1 / x^45 := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hp : x ≤ x^45 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hx (show 1 ≤ 45 by decide))
  let p := x^45
  have hp₀ : 0 < p := pow_pos hx₀ _
  have he : p ≤ exp (2*p) := by linarith only [add_one_le_exp (2*p), hp₀]
  have he' := mul_le_mul he he hp₀.le (exp_pos _).le
  rw [← exp_add, show 2*p+2*p=4*p by ring] at he'
  change x * exp (-(4*p)) ≤ 1 / p
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hp₀, one_mul]
  exact (mul_le_mul_of_nonneg_right hp hp₀.le).trans he'


theorem errorTerm_abs_le {n : ℕ} (hn : 3 ≤ n) : |errorTerm n| ≤ 5 / (n : ℝ)^45 := by
  let x := (n : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ n by omega)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have ha : 0 ≤ 1 - exp (-(4/x^45)) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb : 1 - exp (-(4/x^45)) ≤ 4/x^45 := by linarith only [add_one_le_exp (-(4/x^45))]
  have hw := abs_sub ( (1 - exp (-(4/x^45))) / x) (exp (-(4*x^45)))
  rw [abs_of_nonneg (div_nonneg ha hx₀.le),abs_of_pos (exp_pos _)] at hw
  calc
    |errorTerm n| = |(signedMangoldt n).re| *
        |(1 - exp (-(4/x^45))) / x - exp (-(4*x^45))| := abs_mul _ _
    _ ≤ x * ((1 - exp (-(4/x^45))) / x + exp (-(4*x^45))) :=
      mul_le_mul (signedMangoldt_re_abs_le n hx₀) hw (abs_nonneg _) hx₀.le
    _ = (1 - exp (-(4/x^45))) + x * exp (-(4*x^45)) := by field_simp
    _ ≤ 4/x^45 + 1/x^45 := add_le_add hb (directWeight_bound hx)
    _ = _ := by dsimp [x]; ring

private lemma errorMajorant_summable : Summable (fun k : ℕ ↦ 5 / ((k+3 : ℕ) : ℝ)^45) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 45 by decide)).comp_injective
    (add_left_injective (3 : ℕ))
  simpa only [Function.comp_def, mul_one_div] using hs.mul_left 5

theorem errorTerm_summable_norm : Summable (fun k : ℕ ↦ ‖errorTerm (k+3)‖) :=
  errorMajorant_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ (Real.norm_eq_abs _).trans_le (errorTerm_abs_le (by omega)))

theorem primeError_abs_le : |primeError| ≤ 5 * (∑' k : ℕ, 1 / ((k : ℝ)+3)^45) := by
  have h := errorTerm_summable_norm.tsum_le_tsum
    (fun k ↦ (Real.norm_eq_abs _).trans_le (errorTerm_abs_le (by omega))) errorMajorant_summable
  rw [← Real.norm_eq_abs, primeError]
  refine (norm_tsum_le_tsum_norm errorTerm_summable_norm).trans (h.trans_eq ?_)
  rw [← tsum_mul_left]; apply tsum_congr; intro k; push_cast; ring

theorem primeError_abs_lt : |primeError| < 1 / 10^18 :=
  primeError_abs_le.trans_lt prime_error_majorant_lt

end Fujii.SharpnessFortyFive
