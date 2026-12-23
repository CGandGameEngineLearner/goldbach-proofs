import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveBounds
import Conjectures.CenterManuscripts.FujiiOriginalFailure.PrimePowerInversion
import Conjectures.CenterManuscripts.FujiiOriginalFailure.EffectiveAssembly

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set
namespace Fujii.SharpnessFortyFive

lemma X_pow : X ^ (45 : ℕ) = 1 / 4 := by
  rw [X, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

lemma expKernel_at_scale (v : ℝ) : expKernel 45 (v / X) = Real.exp (-(4 * v^45)) := by
  rw [expKernel, show (45 : ℝ) = ((45 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, X_pow]
  congr 1; ring


def test (y : ℝ) (s : ℂ) := mellinSymbol 45 1 s * Complex.exp (s * (y : ℂ))

lemma test_eq_inverse (y : ℝ) (s : ℂ) : test y s = inverseIntegrand 45 1 (Real.exp (-y)) s := by
  rw [test, inverseIntegrand, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_neg, neg_mul_neg, mul_comm (y:ℂ)]
  ring

lemma test_integrable (y : ℝ) {σ : ℝ} (hσ : 0 < σ) : Integrable (fun t ↦ test y (vertical σ t)) := by
  simp_rw [test_eq_inverse]
  exact inverseIntegrand_verticalIntegrable (by norm_num) one_pos (Real.exp_pos _) hσ

lemma test_inverse (y : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VerticalIntegral' (test y) σ = (expKernel 45 (Real.exp (-y)) : ℂ) := by
  rw [verticalIntegral_normalized]
  simp_rw [test_eq_inverse]
  exact mellinInv_symbol_one (by norm_num) hσ (Real.exp_pos _)


theorem oscillation_eq_neg_wave (hRH : RH4) (y : ℝ) :
    EffectiveAssembly.oscillation 45 y = -(zeroWave 45 1 (1/2) y).re := by
  unfold EffectiveAssembly.oscillation zeroWave
  congr 2
  apply tsum_congr
  intro ρ
  have hs : vertical (1/2) ρ.val.im = ρ.val := Complex.ext (by rw [vertical_re, re_stripZero hRH]) (by simp)
  rw [hs, mellinSymbol_one (by norm_num) ρ.property.1]


theorem spectral_line_difference (hRH : RH4) :
    -(Real.sqrt X) * EffectiveAssembly.oscillation 45 (Real.log X) =
      (VerticalIntegral' (shiftedIntegrand 45 1 0 (Real.log X)) (1/4) -
       VerticalIntegral' (shiftedIntegrand 45 1 0 (Real.log X)) 2).re := by
  have h := infinite_shift_crossing (a:=45) (r:=1) (u:=0) hRH (by norm_num) one_pos le_rfl (by norm_num) (Real.log X)
  simp only [sub_zero] at h
  have he : Complex.exp (((1/2:ℝ):ℂ) * (Real.log X : ℂ)) = (Real.sqrt X : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos X_pos, mul_comm]
  rw [he] at h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul] at hr
  rw [oscillation_eq_neg_wave hRH, Complex.sub_re]; linarith

lemma squareMean_scaled_lt : Real.sqrt X * EffectiveAssembly.squareMean 45 < 985/1000 := by
  rw [EffectiveAssembly.squareMean_eq_gamma_div (by norm_num : (0:ℝ) < 45)]
  norm_num only [show (2:ℝ)*45=90 by norm_num]
  convert gamma_bias_lt using 1 <;> norm_num


theorem direct_line_hasSum : HasSum
    (fun n : ℕ ↦ signedMangoldt n * (Real.exp (-(4 * (n : ℝ)^45)) : ℂ))
    (VerticalIntegral' (shiftedIntegrand 45 1 0 (Real.log X)) 2) := by
  convert dampedMangoldt_hasSum (a:=45) (r:=1) (u:=0) (by norm_num) one_pos le_rfl (Real.log X) using 1
  ext1 n
  simp only [dampedMangoldtTerm, Real.exp_log X_pos, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [signedMangoldt]
  · rw [inverseKernel, mellinInv_symbol_one (by norm_num) one_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) X_pos), expKernel_at_scale]

end Fujii.SharpnessFortyFive
