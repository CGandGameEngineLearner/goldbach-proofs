import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PeakNet

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Set

def segment : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure segment where
  measure_univ := by simp [segment]

def coef (t : ℝ) : ℂ := ↑(max 0 (min t 1))

lemma coef_meas : Measurable coef := by unfold coef; fun_prop

lemma coef_norm (t : ℝ) : ‖coef t‖ ≤ 1 := by
  rw [coef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_right _ _)

def spike : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun x => Real.log x ^ 2)

lemma spike_nn (x : ℝ) : 0 ≤ spike x := indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma spike_int : Integrable spike := by
  rw [spike, integrable_indicator_iff measurableSet_Ioc]
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1/4:ℝ) + -(1/4:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (h.1.const_mul (16:ℝ)).mono' (measurable_id.log.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_add hx.1, ← sq]
  have hl := Real.neg_rpow_div_le_log hx.1.le (show (0:ℝ) < 1/4 by norm_num)
  have hu := Real.log_nonpos hx.1.le hx.2
  nlinarith [sq_le_sq' (show -(4*x^(-(1/4:ℝ))) ≤ Real.log x by linarith)
    (show Real.log x ≤ 4*x^(-(1/4:ℝ)) by linarith)]

def tail := ∫ x, spike x
lemma tail_nn : 0 ≤ tail := integral_nonneg spike_nn

lemma spike_shift (c : ℝ) :
    Integrable (fun t => spike (t-c) + spike (c-t)) segment ∧
    (∫ t, spike (t-c) + spike (c-t) ∂segment) ≤ 2*tail := by
  have hi : Integrable (fun t => spike (t-c)) segment :=
    ((measurePreserving_sub_right volume c).integrable_comp_of_integrable spike_int).integrableOn
  have hj : Integrable (fun t => spike (c-t)) segment :=
    ((volume.measurePreserving_sub_left c).integrable_comp_of_integrable spike_int).integrableOn
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, segment, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_of_le (sub_le_sub_left zero_le_one _),
    intervalIntegral.integral_of_le (sub_le_sub_right zero_le_one _), two_mul]
  exact add_le_add (setIntegral_le_integral spike_int (.of_forall spike_nn))
    (setIntegral_le_integral spike_int (.of_forall spike_nn))

lemma log_estimate {x M r t c : ℝ} (hr : 0 < r) (hu : x ≤ M)
    (hl : r*|t-c| ≤ x) (hne : t ≠ c) :
    Real.log x ^ 2 ≤ (M^2 + 2*Real.log r ^ 2) + 2*(spike (t-c) + spike (c-t)) := by
  have ht := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hx := (mul_pos hr ht).trans_le hl
  have hl' := Real.log_le_log (mul_pos hr ht) hl
  rw [Real.log_mul hr.ne' ht.ne'] at hl'
  have h₁ := spike_nn (t-c)
  have h₂ := spike_nn (c-t)
  by_cases hs : 0 ≤ Real.log x
  · have hM : Real.log x ≤ M := by linarith [Real.log_le_sub_one_of_pos hx]
    nlinarith [sq_le_sq₀ hs (hx.le.trans hu) |>.mpr hM, sq_nonneg (Real.log r)]
  by_cases hd : 1 ≤ |t-c|
  · have h := Real.log_nonneg hd
    nlinarith [sq_nonneg M, sq_nonneg (Real.log r)]
  have h : Real.log |t-c| ^ 2 ≤ spike (t-c) + spike (c-t) := by
    rcases lt_or_gt_of_ne hne with htc|htc
    · rw [abs_of_neg (sub_neg.mpr htc), neg_sub] at hd ht ⊢
      rw [show spike (c-t) = Real.log (c-t) ^ 2 from
        indicator_of_mem (show c-t ∈ Ioc (0:ℝ) 1 from ⟨ht, le_of_not_ge hd⟩) _]
      exact le_add_of_nonneg_left h₁
    rw [abs_of_pos (sub_pos.mpr htc)] at hd ht ⊢
    rw [show spike (t-c) = Real.log (t-c) ^ 2 from
      indicator_of_mem (show t-c ∈ Ioc (0:ℝ) 1 from ⟨ht, le_of_not_ge hd⟩) _]
    exact le_add_of_nonneg_right h₂
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ -Real.log x)
    (by linarith : -Real.log x ≤ -(Real.log r + Real.log |t-c|)) 2
  nlinarith [sq_nonneg M, sq_nonneg (Real.log r - Real.log |t-c|)]

def budget (M r : ℝ) := M^2 + 2*Real.log r ^ 2 + 4*tail

lemma budget_nn (M r : ℝ) : 0 ≤ budget M r := by
  have := tail_nn
  unfold budget
  positivity

theorem scalar {a b : ℂ} {r M : ℝ} (hr : 0 < r) (hb : r ≤ ‖b‖)
    (hu : ∀ t, ‖a + coef t*b‖ ≤ M) :
    (∀ᵐ t ∂segment, 0 < ‖a + coef t*b‖) ∧
    Integrable (fun t => Real.log ‖a + coef t*b‖ ^ 2) segment ∧
    (∫ t, Real.log ‖a + coef t*b‖ ^ 2 ∂segment) ≤ budget M r := by
  let c := -(a/b).re
  have hnb := norm_pos_iff.mp (hr.trans_le hb)
  have he : ∀ᵐ t ∂segment, t ≠ c ∧ r*|t-c| ≤ ‖a + coef t*b‖ := by
    unfold segment
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne c)]
      with t ht hn
    refine ⟨hn,?_⟩
    have eq : a + coef t*b = b*((t:ℂ)+a/b) := by
      rw [coef, min_eq_left ht.2, max_eq_right ht.1.le]
      field_simp
      ring
    rw [eq,norm_mul]
    refine mul_le_mul hb ?_ (abs_nonneg _) (norm_nonneg _)
    simpa only [Complex.add_re,Complex.ofReal_re,c,sub_neg_eq_add] using
      Complex.abs_re_le_norm ((t:ℂ)+a/b)
  have h := he.mono fun _ ht => log_estimate hr (hu _) ht.2 ht.1
  have hi := (integrable_const (M^2 + 2*Real.log r ^ 2)).add ((spike_shift c).1.const_mul 2)
  have hj : Integrable (fun t => Real.log ‖a + coef t*b‖ ^ 2) segment := by
    refine hi.mono' ?_ ?_
    · exact ((measurable_const.add (coef_meas.mul measurable_const)).norm.log.pow_const
        2).aestronglyMeasurable
    filter_upwards [h] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht
  refine ⟨he.mono fun _ ht => (mul_pos hr (abs_pos.mpr (sub_ne_zero.mpr ht.1))).trans_le ht.2,
    hj, (integral_mono_ae hj hi h).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((spike_shift c).1.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul]
  unfold budget
  linarith [(spike_shift c).2]

end GLim.Perturbation
end
