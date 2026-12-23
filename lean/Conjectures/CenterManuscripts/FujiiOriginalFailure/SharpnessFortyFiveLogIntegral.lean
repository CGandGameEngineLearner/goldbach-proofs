import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveBounds
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveRational
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Real MeasureTheory Finset Set
namespace Fujii.SharpnessFortyFive

set_option maxRecDepth 4000 in
private def logDensity (x : ℝ) : ℝ := exp (-4*x) * (-log (1-x^(2/45:ℝ)))
set_option maxRecDepth 4000 in
private def exponent (k : ℕ) : ℝ := 2 * (k+1 : ℝ) / 45
set_option maxRecDepth 4000 in
private def basis (k j : ℕ) (x : ℝ) : ℝ := x ^ exponent k * (1-x)^j
set_option maxRecDepth 4000 in
private def coeff (k j : ℕ) : ℝ := 4^j / ((k+1:ℝ) * (j.factorial:ℝ))
set_option maxRecDepth 4000 in
private def lowerDensity (x : ℝ) : ℝ :=
  (1/55) * ∑ k ∈ range 72, ∑ j ∈ range 10, coeff k j * basis k j x

set_option maxRecDepth 4000 in
private lemma logDensity_integrable : IntervalIntegrable logDensity volume 0 1 := by
  have hl : IntervalIntegrable (fun x : ℝ ↦ log (1-x)) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a:=1) (b:=0)).comp_sub_left 1
  have hh : IntervalIntegrable (fun x : ℝ ↦ log 45 - log (1-x)) volume 0 1 :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ log 45) volume 0 1).sub hl
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh ⊢
  refine hh.mono' (by unfold logDensity; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  let q := x ^ (2/45:ℝ)
  have hq0 : 0 < q := rpow_pos_of_pos hx.1 _
  have hq1 : q < 1 := rpow_lt_one hx.1.le hx.2 (by norm_num)
  have hqp : q ^ (45 : ℕ) = x^2 := by
    dsimp [q]; rw [← rpow_natCast, ← rpow_mul hx.1.le]; norm_num
  have hbern := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) 45
  rw [show 1+(q-1) = q by ring, hqp] at hbern
  have hratio : (1-x)/45 ≤ 1-q := by
    norm_num at hbern
    nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
  have hlog := log_le_log (by have := sub_pos.mpr hx.2; positivity : 0 < (1-x)/45) hratio
  rw [log_div (sub_pos.mpr hx.2).ne' (by norm_num)] at hlog
  have hneg : log (1-q) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have he : exp (-4*x) ≤ 1 := exp_le_one_iff.mpr (by linarith [hx.1])
  change ‖exp (-4*x) * (-log (1-q))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (neg_nonneg.mpr hneg))]
  exact (mul_le_of_le_one_left (neg_nonneg.mpr hneg) he).trans (by linarith)

set_option maxRecDepth 4000 in
private lemma continuous_basis (k j : ℕ) : Continuous (basis k j) := by
  have h : 0 ≤ exponent k := by unfold exponent; positivity
  exact (continuous_id.rpow_const (fun _ ↦ Or.inr h)).mul ((continuous_const.sub continuous_id).pow j)

set_option maxRecDepth 4000 in
private lemma lowerDensity_continuous : Continuous lowerDensity := by
  unfold lowerDensity
  apply Continuous.const_mul
  apply continuous_finsetSum (range 72)
  intro k _
  apply continuous_finsetSum (range 10)
  intro j _
  exact (continuous_basis k j).const_mul (coeff k j)

set_option maxRecDepth 4000 in
private lemma lowerDensity_le {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : lowerDensity x ≤ logDensity x := by
  let q := x ^ (2/45:ℝ)
  let A := ∑ k ∈ range 72, q ^ (k+1) / (k+1:ℝ)
  let B := ∑ j ∈ range 10, (4*(1-x))^j / (j.factorial:ℝ)
  have hq0 : 0 < q := rpow_pos_of_pos hx.1 _
  have hq1 : q < 1 := rpow_lt_one hx.1.le hx.2 (by norm_num)
  have hs := hasSum_pow_div_log_of_abs_lt_one (show |q| < 1 by rwa [abs_of_pos hq0])
  have ha : A ≤ -log (1-q) := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun i _ ↦ by positivity)
  have hb : B ≤ exp (4*(1-x)) := sum_le_exp_of_nonneg (by have := sub_pos.mpr hx.2; positivity) _
  have hb0 : 0 ≤ B := sum_nonneg fun j _ ↦ by have := sub_pos.mpr hx.2; positivity
  have ha0 : 0 ≤ A := sum_nonneg fun k _ ↦ by positivity
  have hpow (k : ℕ) : q ^ (k+1) = x ^ exponent k := by
    dsimp [q,exponent]; rw [← rpow_natCast, ← rpow_mul hx.1.le]; push_cast; ring_nf
  have hab : lowerDensity x = (1/55) * (A * B) := by
    unfold lowerDensity A B
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hpow, mul_pow]; unfold basis coeff; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have he : 1/55 ≤ exp (-4) := by rw [exp_neg, ← one_div]; gcongr; exact exp_four_bounds.2.le
  rw [hab]
  calc
    _ ≤ exp (-4) * ((-log (1-q)) * exp (4*(1-x))) :=
      mul_le_mul he (mul_le_mul ha hb hb0 (ha0.trans ha)) (mul_nonneg ha0 hb0) (exp_pos _).le
    _ = logDensity x := by
      unfold logDensity; dsimp [q]; rw [show -4*x = -4 + 4*(1-x) by ring, exp_add]; ring

set_option maxRecDepth 4000 in
private lemma integral_basis (k j : ℕ) :
    (∫ x in (0:ℝ)..1, basis k j x) = j.factorial / ∏ i ∈ range (j+1), (1+exponent k+i) := by
  let u : ℝ := 1 + exponent k
  have hu : 0 < u := by dsimp [u,exponent]; positivity
  have h := Complex.betaIntegral_eval_nat_add_one_right (u:=(u : ℂ)) (by simpa) j
  have eqB : Complex.betaIntegral (u : ℂ) ((j:ℂ)+1) = ((∫ x in (0:ℝ)..1, basis k j x) : ℝ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [basis, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow hx.1, add_sub_cancel_right, Complex.cpow_natCast]
    congr 2; dsimp [u]; push_cast; ring
  rw [eqB] at h
  exact_mod_cast h

set_option maxRecDepth 4000 in
private lemma integral_term (k j : ℕ) :
    (∫ x in (0:ℝ)..1, coeff k j * basis k j x) = (betaTerm k j : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_basis]
  unfold coeff betaTerm exponent
  push_cast
  have hj : (j.factorial:ℝ) ≠ 0 := by positivity
  field_simp [hj]

set_option maxRecDepth 4000 in
private lemma integral_lowerDensity : 2 * (∫ x in (0:ℝ)..1, lowerDensity x) = (betaCertificate : ℝ) := by
  have ht (k j : ℕ) : IntervalIntegrable (fun x ↦ coeff k j * basis k j x) volume 0 1 :=
    ((continuous_basis k j).const_mul _).intervalIntegrable 0 1
  have row (k : ℕ) : (∫ x in (0:ℝ)..1, ∑ j ∈ range 10, coeff k j * basis k j x) =
      ∑ j ∈ range 10, (betaTerm k j : ℝ) := by
    rw [intervalIntegral.integral_finsetSum (s:=range 10) (f:=fun j x ↦ coeff k j * basis k j x) (fun j _ ↦ ht k j)]
    exact sum_congr rfl fun j _ ↦ integral_term k j
  unfold lowerDensity betaCertificate
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp only [row]
    push_cast; ring
  · intro k _; exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_basis k j)).intervalIntegrable 0 1


set_option maxRecDepth 4000 in
def logIntegral : ℝ := (1/2) * ∫ t in (0:ℝ)..4, exp (-t) * log (1-(t/4)^(2/45:ℝ))


set_option maxRecDepth 4000 in
lemma scaledLogDensity_integrable : IntegrableOn (fun u : ℝ ↦ exp (-4*u) * (-log (1-u^(2/45:ℝ)))) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp logDensity_integrable


set_option maxRecDepth 4000 in
theorem logIntegral_lt : logIntegral < -(1293/1000) := by
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (lowerDensity_continuous.intervalIntegrable 0 1) logDensity_integrable (fun _ ↦ lowerDensity_le)
  have hc : (1293/1000 : ℝ) < betaCertificate := by
    have hcRat : ((1293/1000 : ℚ) : ℝ) < (betaCertificate : ℝ) := Rat.cast_lt.mpr betaCertificate_gt
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hcRat; exact hcRat
  have he : (∫ t in (0:ℝ)..4, exp (-t) * log (1-(t/4)^(2/45:ℝ))) = -(4 * ∫ x in (0:ℝ)..1, logDensity x) := by
    have hi := intervalIntegral.integral_comp_div (a:=(0:ℝ)) (b:=4) logDensity (c:=4) (by norm_num)
    simp only [zero_div, div_self (by norm_num : (4:ℝ) ≠ 0), smul_eq_mul] at hi
    rw [← hi, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    unfold logDensity; rw [show -4*(t/4) = -t by ring]; ring
  unfold logIntegral; rw [he]; linarith only [hm, hc, integral_lowerDensity]

end Fujii.SharpnessFortyFive
