import Conjectures.CenterManuscripts.FujiiOriginalFailure.FractionalPrimePowers
import Conjectures.CenterManuscripts.FujiiOriginalFailure.LargeOrder

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology
namespace Fujii


def raceCharacter (t y : ℝ) : ℂ := Complex.exp ((t : ℂ) * y * I)

@[simp] lemma norm_raceCharacter (t y : ℝ) : ‖raceCharacter t y‖ = 1 := by
  simp [raceCharacter, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma raceCharacter_add (t y z : ℝ) : raceCharacter t (y+z) = raceCharacter t y * raceCharacter t z := by
  simp only [raceCharacter, ofReal_add, mul_add, add_mul, Complex.exp_add]


def racePrimeFourier (d t : ℝ) : ℂ := LSeries (fun n ↦ (primeCoeff n : ℂ)) (vertical d t)


def raceFourierData (a r d t : ℝ) : ℂ :=
  mellinSymbol a r (vertical d t) / mellinSymbol a r d * racePrimeFourier d t


def raceFourierValue (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, f t * raceCharacter t y


def raceLineProfile (a r d y : ℝ) : ℝ :=
  Real.exp (-(d*y)) * fractionalRace a r (Real.exp y) / (mellinSymbol a r d).re

private abbrev primeTerm (d t : ℝ) (n : ℕ) := LSeries.term (fun k ↦ (primeCoeff k : ℂ)) (vertical d t) n

private lemma primeTerm_summable {d : ℝ} (hd : 1 < d) (t : ℝ) : Summable (primeTerm d t) := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := 1) (by simpa using hd)
  exact ⟨1, fun n _ ↦ by simpa using abs_primeCoeff_le n⟩

private lemma norm_primeTerm (d t : ℝ) (n : ℕ) : ‖primeTerm d t n‖ = ‖primeTerm d 0 n‖ := by
  simp only [primeTerm, LSeries.norm_term_eq, vertical_re]

private lemma continuous_primeTerm (d : ℝ) (n : ℕ) : Continuous (fun t ↦ primeTerm d t n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [primeTerm] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [primeTerm, LSeries.term_of_ne_zero hn, div_eq_mul_inv,
      Complex.cpow_def_of_ne_zero hn', vertical]
    fun_prop (disch := intro x; exact Complex.exp_ne_zero _)

lemma continuous_racePrimeFourier {d : ℝ} (hd : 1 < d) : Continuous (racePrimeFourier d) :=
  continuous_tsum (continuous_primeTerm d) (primeTerm_summable hd 0).norm
    fun n t ↦ (norm_primeTerm d t n).le

lemma integrable_raceFourierData {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 1 < d) :
    Integrable (raceFourierData a r d) := by
  let C := ∑' n, ‖primeTerm d 0 n‖
  have hM := (mellinSymbol_verticalIntegrable ha hr (zero_lt_one.trans hd)).div_const (mellinSymbol a r d)
  apply (hM.norm.mul_const C).mono' (hM.aestronglyMeasurable.mul (continuous_racePrimeFourier hd).aestronglyMeasurable)
  filter_upwards with t
  change ‖raceFourierData a r d t‖ ≤ _
  rw [raceFourierData, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ‖racePrimeFourier d t‖ ≤ ∑' n, ‖primeTerm d t n‖ := norm_tsum_le_tsum_norm (primeTerm_summable hd t).norm
       _ = C := tsum_congr (norm_primeTerm d t)

private def lineTerm (a r d y : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  primeTerm d t n * mellinSymbol a r (vertical d t) * Complex.exp (vertical d t*y)

private lemma lineTerm_factor (a r d y : ℝ) (n : ℕ) (t : ℝ) :
    lineTerm a r d y n t = (primeCoeff n : ℂ) * inverseIntegrand a r (n / Real.exp y) (vertical d t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lineTerm, primeTerm, primeCoeff]
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hx := div_pos hp (Real.exp_pos y)
  rw [lineTerm, primeTerm, LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    inverseIntegrand, show (n:ℂ) = ((n:ℝ):ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hp.le, ← Complex.ofReal_log hx.le,
    Real.log_div hp.ne' (Real.exp_pos y).ne', Real.log_exp, Complex.ofReal_sub, sub_mul]
  rw [sub_eq_add_neg, Complex.exp_add, show -((y : ℂ) * -vertical d t) = vertical d t * y by ring]; ring

private lemma lineTerm_integrable {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 1 < d) (y : ℝ) (n : ℕ) :
    Integrable (lineTerm a r d y n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show lineTerm a r d y 0 = 0 from funext fun t ↦ by simp [lineTerm,primeTerm]]
    exact integrable_zero ..
  · rw [funext (lineTerm_factor a r d y n)]
    exact (inverseIntegrand_verticalIntegrable ha hr
      (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (Real.exp_pos y)) (zero_lt_one.trans hd)).const_mul _

private lemma lineTerm_summable_norm {d : ℝ} (hd : 1 < d) (a r y : ℝ) :
    Summable (fun n ↦ ∫ t : ℝ, ‖lineTerm a r d y n t‖) := by
  have eqn n t : ‖lineTerm a r d y n t‖ = ‖primeTerm d 0 n‖ * ‖mellinSymbol a r (vertical d t)‖ * Real.exp (d*y) := by
    simp only [lineTerm, norm_mul, norm_primeTerm d t n, Complex.norm_exp, Complex.mul_re, vertical_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero]
  simp_rw [eqn, integral_mul_const, integral_const_mul]
  exact ((primeTerm_summable hd 0).norm.mul_right _).mul_right _

private lemma lineTerm_integral {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 1 < d) (y : ℝ) (n : ℕ) :
    (1/(2*Real.pi) : ℝ) • (∫ t : ℝ, lineTerm a r d y n t) =
      ((primeCoeff n * (inverseKernel a r (n/Real.exp y)).re : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lineTerm, primeTerm, primeCoeff]
  have hx : 0 < (n:ℝ)/Real.exp y := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (Real.exp_pos y)
  simp_rw [lineTerm_factor, integral_const_mul, Complex.ofReal_mul, ofReal_re_inverseKernel ha hr hx,
    inverseKernel_eq_line (σ := d) ha hr hx (zero_lt_one.trans hd), mellinInv, inverseIntegrand,
    Complex.real_smul, smul_eq_mul, vertical]
  ring


theorem raceFourierValue_eq_raceLineProfile {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 1 < d) (y : ℝ) :
    raceFourierValue (raceFourierData a r d) y = (raceLineProfile a r d y : ℂ) := by
  have h := ((hasSum_integral_of_summable_integral_norm (lineTerm_integrable ha hr hd y)
    (lineTerm_summable_norm hd a r y)).const_smul (1/(2*Real.pi) : ℝ)).tsum_eq
  simp_rw [lineTerm_integral ha hr hd, ← Complex.ofReal_tsum] at h
  change (fractionalRace a r (Real.exp y) : ℂ) = _ at h
  let k : ℂ := (Real.exp (-(d*y)) : ℂ) / mellinSymbol a r d
  have hk : k * (Real.exp (d*y) : ℂ) = (mellinSymbol a r d)⁻¹ := by
    dsimp [k]; rw [Real.exp_neg, Complex.ofReal_inv]; field_simp [mellinSymbol_ne_zero, (Real.exp_pos _).ne']
  have eqn (t : ℝ) : k * (∑' n, lineTerm a r d y n t) = raceFourierData a r d t * raceCharacter t y := by
    have he : Complex.exp (vertical d t*y) = (Real.exp (d*y) : ℂ) * raceCharacter t y := by
      rw [vertical, add_mul, Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_mul, raceCharacter]
      congr 2; ring
    simp only [lineTerm, tsum_mul_right, he, raceFourierData, racePrimeFourier, LSeries, primeTerm]
    linear_combination (∑' n, LSeries.term (fun k ↦ (primeCoeff k : ℂ)) (vertical d t) n) * mellinSymbol a r (vertical d t) * raceCharacter t y * hk
  have haxis : (((mellinSymbol a r d).re : ℝ) : ℂ) = mellinSymbol a r d := by
    rw [mellinSymbol_real ha (zero_lt_one.trans hd)]; simp
  rw [raceLineProfile, ofReal_div, ofReal_mul, haxis, h, raceFourierValue]
  simp only [Complex.real_smul]
  simp_rw [show ∀ t, raceFourierData a r d t * raceCharacter t y = k * (∑' n, lineTerm a r d y n t) from fun t ↦ (eqn t).symm]
  rw [integral_const_mul]; dsimp only [k]; ring

end Fujii
