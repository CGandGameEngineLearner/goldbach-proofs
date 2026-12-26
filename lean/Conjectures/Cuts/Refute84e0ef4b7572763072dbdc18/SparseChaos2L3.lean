import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2A

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

/-- Elementary truncated Perron formula for `1_{y > 1}` vs `1_{y < 1}` at `σ > 0, T > 0` (`y ≠ 1`). -/
lemma perron_indicator_trunc {y σ T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hσ : 0 < σ) (hT : 0 < T) :
    ‖((if 1 < y then (1 : ℝ) else 0 : ℝ) : ℂ) -
      (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      y ^ σ / (Real.pi * T * |Real.log y|) := by
  have hlog_ne : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hlog_pos : 0 < |Real.log y| := abs_pos.mpr hlog_ne
  set w : ℝ := Real.log y
  have hpow : ∀ z : ℂ, (y : ℂ) ^ z = Complex.exp (z * (w : ℂ)) := fun z => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le, mul_comm]
  simp_rw [hpow]
  by_cases hw : 0 < w
  · have hy_gt : 1 < y := (Real.log_pos_iff hy.le).mp hw
    rw [ite_eq_left hy_gt, Complex.ofReal_one]
    have hrect : ∀ R : ℝ, σ + 1 ≤ R →
        (∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (-T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (-T : ℝ) * Complex.I)) -
        (∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (T : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-T)..T, Complex.exp (((-R : ℝ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((-R : ℝ) + (t : ℂ) * Complex.I)) =
        2 * Real.pi * Complex.I := by
      intro R hR
      let f0 : ℂ → ℂ := fun z => if z = 0 then (w : ℂ) else Complex.exp (z * (w : ℂ)) / z
      have hrr := rect_residue_at_zero (f := f0)
        (a := -R) (b := σ) (c := -T) (d := T) (by linarith) hσ (by linarith) hT 1
        (fun z _ hz => by
          refine DifferentiableAt.congr_of_eventuallyEq
            ((differentiableAt_id.mul_const (w : ℂ)).cexp.div differentiableAt_id hz) ?_
          filter_upwards [isOpen_compl_singleton.mem_nhds hz] with u hu
          simp [f0, Set.mem_compl_singleton_iff.mp hu])
        (by
          have hslope : Tendsto (fun z : ℂ => (Complex.exp (z * (w : ℂ)) - 1) / z) (𝓝[≠] 0) (𝓝 (w : ℂ)) := by
            have h0 := (Complex.hasDerivAt_exp (0 : ℂ)).tendsto_slope_zero
            have h1 : Tendsto (fun z : ℂ => z * (w : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by simpa using ((tendsto_id (x := 𝓝 (0 : ℂ))).mul_const (w : ℂ)).mono_left nhdsWithin_le_nhds)
                (by filter_upwards [self_mem_nhdsWithin] with z hz; exact mul_ne_zero hz (Complex.ofReal_ne_zero.mpr hlog_ne))
            have ht0' := (h0.comp h1).mul_const (w : ℂ)
            have ht0 : Tendsto (fun x : ℂ => ((x * (w : ℂ))⁻¹ * (Complex.exp (x * (w : ℂ)) - 1)) * (w : ℂ)) (𝓝[≠] 0) (𝓝 (w : ℂ)) := by
              simpa [slope_def_field, Complex.exp_zero] using ht0'
            refine ht0.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with z hz
            have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_ne
            field_simp [hz, hw0]
          rw [ContinuousAt]
          refine (continuousAt_iff_punctured_nhds.mpr ?_)
          change Tendsto (fun z : ℂ => f0 z - 1 / z) (𝓝[≠] 0) (𝓝 (f0 0 - 1 / 0))
          rw [show f0 0 - 1 / 0 = (w : ℂ) by simp [f0]]
          refine hslope.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
          simp only [f0, ite_eq_right hz0]; ring)
      have hne_h : ∀ (y : ℝ), y ≠ 0 → ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun y hy x h0 =>
        hy (by simpa using congrArg Complex.im h0)
      have hne_v : ∀ (x : ℝ), x ≠ 0 → ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun x hx y h0 =>
        hx (by simpa using congrArg Complex.re h0)
      have h1 : ∀ x : ℝ, f0 ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
        fun x => ite_eq_right (hne_h (-T) (by linarith) x)
      have h2 : ∀ x : ℝ, f0 ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I) :=
        fun x => ite_eq_right (hne_h T (by linarith) x)
      have h3 : ∀ t : ℝ, f0 ((σ : ℂ) + (t : ℂ) * Complex.I) =
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I) :=
        fun t => ite_eq_right (hne_v σ (by linarith) t)
      have h4 : ∀ t : ℝ, f0 (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          Complex.exp ((((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
        fun t => ite_eq_right (hne_v (-R) (by linarith) t)
      simp_rw [h1, h2, h3, h4] at hrr
      simpa only [Complex.ofReal_neg, mul_one] using hrr
    have hlim_l : Tendsto (fun R : ℝ =>
        ∫ t in (-T)..T, Complex.exp (((-R : ℝ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((-R : ℝ) + (t : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ => 2 * T * Real.exp (-R * w) / R) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        calc _ ≤ (Real.exp (-R * w) / R) * |T - (-T)| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
              rw [norm_div, Complex.norm_exp, show (((-R : ℝ) + (t : ℂ) * Complex.I) * (w : ℂ)).re = -R * w by simp]
              have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
                have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)
                simp [abs_of_pos (by linarith : 0 < R)] at this; exact this
              exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hden
          _ = 2 * T * Real.exp (-R * w) / R := by rw [show T - (-T) = 2 * T by ring, abs_of_pos (by linarith)]; ring
      · have h0 : Tendsto (fun R : ℝ => Real.exp (-(w * R))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hw))
        refine squeeze_zero_norm' (a := fun R : ℝ => 2 * T * Real.exp (-(w * R))) ?_ (by simpa using h0.const_mul (2 * T))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        rw [Real.norm_of_nonneg (by positivity), show -R * w = -(w * R) by ring]
        exact div_le_self (by positivity) hR
    have hhor_bd : ∀ (sgn : ℝ), |sgn| = 1 → ∀ R : ℝ, σ + 1 ≤ R →
        ‖∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (sgn * T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (sgn * T : ℝ) * Complex.I)‖ ≤
          Real.exp (σ * w) / (T * w) := fun sgn hsgn R hR => by
      calc _ ≤ ∫ x in (-R)..σ, ‖Complex.exp (((x : ℂ) + (sgn * T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (sgn * T : ℝ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ x in (-R)..σ, Real.exp (x * w) / T := by
            have hnum_c : Continuous (fun x : ℝ => Complex.exp (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) * (w : ℂ))) :=
              Complex.continuous_exp.comp (((Complex.continuous_ofReal.add continuous_const).mul continuous_const))
            have hden_c : Continuous (fun x : ℝ => (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) :=
              Complex.continuous_ofReal.add continuous_const
            have hreal_c : Continuous (fun x : ℝ => Real.exp (x * w) / T) :=
              (Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const T
            refine intervalIntegral.integral_mono_on (by linarith)
              ((Continuous.norm (hnum_c.div hden_c fun x h0 => by
                have him : sgn * T = 0 := by simpa using congrArg Complex.im h0
                have habs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT]
                rw [him, abs_zero] at habs; linarith)).intervalIntegrable _ _)
              (hreal_c.intervalIntegrable _ _) fun x _ => ?_
            rw [norm_div, Complex.norm_exp, show (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) * (w : ℂ)).re = x * w by simp]
            have hden : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
              have h := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
              simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, abs_mul, hsgn, one_mul,
                abs_of_pos hT] at h
              exact h
            exact div_le_div_of_nonneg_left (Real.exp_pos _).le hT hden
        _ = (Real.exp (σ * w) - Real.exp (-R * w)) / (T * w) := by
            have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := σ)
              (f := fun x : ℝ => Real.exp (x * w) / (T * w)) (f' := fun x : ℝ => Real.exp (x * w) / T)
              (fun x _ => (((hasDerivAt_id x).mul_const w).exp.div_const (T * w)).congr_deriv (by dsimp only [id]; field_simp [hT.ne', hw.ne']))
              (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const T).intervalIntegrable _ _)
            rw [hd, sub_div]
        _ ≤ Real.exp (σ * w) / (T * w) := div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-R * w)]) (by positivity)
    have hbd_R : ∀ R : ℝ, σ + 1 ≤ R →
        ‖(1 : ℂ) - (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (σ * w) / (Real.pi * T * w) +
        ‖∫ t in (-T)..T, Complex.exp (((-R : ℝ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((-R : ℝ) + (t : ℂ) * Complex.I)‖ / (2 * Real.pi) := by
      intro R hR
      have hr := hrect R hR
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hdiff : (1 : ℂ) - (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I) =
          ((∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (-T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (-T : ℝ) * Complex.I)) -
           (∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (T : ℝ) * Complex.I)) -
           Complex.I * (∫ t in (-T)..T, Complex.exp (((-R : ℝ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((-R : ℝ) + (t : ℂ) * Complex.I))) /
          (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [eq_div_iff h2piI]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        calc (1 - 1 / (2 * (Real.pi : ℂ)) * ∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) * (2 * (Real.pi : ℂ) * Complex.I)
            = 2 * (Real.pi : ℂ) * Complex.I - Complex.I * ∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I) := by
              have hcancel : (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * Complex.I) = Complex.I := by
                have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
                rw [one_div, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
              rw [sub_mul, one_mul, mul_right_comm (1 / (2 * (Real.pi : ℂ))) _ _, hcancel]
          _ = _ := by linear_combination -hr
      rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hb1 := hhor_bd (-1) (by norm_num) R hR; simp only [neg_one_mul] at hb1
      have hb2 := hhor_bd 1 (by norm_num) R hR; simp only [one_mul] at hb2
      have htri : ‖((∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (-T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (-T : ℝ) * Complex.I)) -
          (∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (T : ℝ) * Complex.I))) -
          Complex.I * (∫ t in (-T)..T, Complex.exp (((-R : ℝ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((-R : ℝ) + (t : ℂ) * Complex.I))‖ ≤
          ‖∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (-T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (-T : ℝ) * Complex.I)‖ +
          ‖∫ x in (-R)..σ, Complex.exp (((x : ℂ) + (T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (T : ℝ) * Complex.I)‖ +
          ‖Complex.I * (∫ t in (-T)..T, Complex.exp (((-R : ℝ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((-R : ℝ) + (t : ℂ) * Complex.I))‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      rw [norm_mul, Complex.norm_I, one_mul] at htri
      calc _ ≤ (Real.exp (σ * w) / (T * w) + Real.exp (σ * w) / (T * w) + _) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (htri.trans (add_le_add (add_le_add hb1 hb2) le_rfl)) (by positivity)
        _ = _ := by
          have haux : ∀ (a b c d e : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 →
              (d / (b * c) + d / (b * c) + e) / (2 * a) = d / (a * b * c) + e / (2 * a) := by
            intro a b c d e ha hb hc; field_simp [ha, hb, hc]; ring
          exact haux Real.pi T w (Real.exp (σ * w)) _ Real.pi_ne_zero hT.ne' hw.ne'
    have htend_rhs : Tendsto (fun R : ℝ => Real.exp (σ * w) / (Real.pi * T * w) +
        ‖∫ t in (-T)..T, Complex.exp (((-R : ℝ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((-R : ℝ) + (t : ℂ) * Complex.I)‖ / (2 * Real.pi))
        atTop (𝓝 (Real.exp (σ * w) / (Real.pi * T * w))) := by
      simpa using tendsto_const_nhds.add ((hlim_l.norm).div_const (2 * Real.pi))
    have hfin := ge_of_tendsto htend_rhs (by filter_upwards [eventually_ge_atTop (σ + 1)] with R hR; exact hbd_R R hR)
    exact hfin.trans_eq (by rw [abs_of_pos hw, Real.rpow_def_of_pos hy, mul_comm])
  · push Not at hw
    have hw_neg : w < 0 := lt_of_le_of_ne hw hlog_ne
    have hy_lt : ¬(1 < y) := fun h => not_lt_of_ge hw (Real.log_pos h)
    rw [ite_eq_right hy_lt, Complex.ofReal_zero, zero_sub, norm_neg]
    have hrect : ∀ R : ℝ, σ + 1 ≤ R →
        (∫ x in σ..R, Complex.exp (((x : ℂ) + (-T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (-T : ℝ) * Complex.I)) -
        (∫ x in σ..R, Complex.exp (((x : ℂ) + (T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (T : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, Complex.exp (((R : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((R : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
      intro R hR
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun z => Complex.exp (z * (w : ℂ)) / z)
        ((σ : ℂ) + (-T : ℝ) * Complex.I) ((R : ℂ) + (T : ℝ) * Complex.I)
        (fun z hz => by
          simp only [Set.uIcc_of_le (by linarith : σ ≤ R),
            Complex.mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hz
          have hne : z ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith [hz.1.1]
          exact (((differentiableAt_id.mul_const _).cexp).div differentiableAt_id hne).differentiableWithinAt)
      simp only [Complex.ofReal_neg, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.neg_im, Complex.mul_im, zero_add, neg_zero, smul_eq_mul] at h0
      simp only [Complex.ofReal_neg]; linear_combination h0
    have hlim_r : Tendsto (fun R : ℝ =>
        ∫ t in (-T)..T, Complex.exp (((R : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((R : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ => Real.exp (-((-w) * R))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop (by linarith : 0 < -w)))
      refine squeeze_zero_norm' (a := fun R : ℝ => 2 * T * Real.exp (-((-w) * R))) ?_ (by simpa using h0.const_mul (2 * T))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      calc _ ≤ (Real.exp (R * w) / R) * |T - (-T)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
            rw [norm_div, Complex.norm_exp, show (((R : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)).re = R * w by simp]
            have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * Complex.I‖ := by
              have := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * Complex.I)
              simp [abs_of_pos (by linarith : 0 < R)] at this; exact this
            exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hden
        _ = 2 * T * Real.exp (-((-w) * R)) / R := by
            rw [show T - (-T) = 2 * T by ring, abs_of_pos (by linarith), show R * w = -((-w) * R) by ring]; ring
        _ ≤ 2 * T * Real.exp (-((-w) * R)) := div_le_self (by positivity) hR
    have hhor_bd : ∀ (sgn : ℝ), |sgn| = 1 → ∀ R : ℝ, σ + 1 ≤ R →
        ‖∫ x in σ..R, Complex.exp (((x : ℂ) + (sgn * T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (sgn * T : ℝ) * Complex.I)‖ ≤
          Real.exp (σ * w) / (T * (-w)) := fun sgn hsgn R hR => by
      calc _ ≤ ∫ x in σ..R, ‖Complex.exp (((x : ℂ) + (sgn * T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (sgn * T : ℝ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ x in σ..R, Real.exp (x * w) / T := by
            have hnum_c : Continuous (fun x : ℝ => Complex.exp (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) * (w : ℂ))) :=
              Complex.continuous_exp.comp (((Complex.continuous_ofReal.add continuous_const).mul continuous_const))
            have hden_c : Continuous (fun x : ℝ => (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) :=
              Complex.continuous_ofReal.add continuous_const
            have hreal_c : Continuous (fun x : ℝ => Real.exp (x * w) / T) :=
              (Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const T
            refine intervalIntegral.integral_mono_on (by linarith)
              ((Continuous.norm (hnum_c.div hden_c fun x h0 => by
                have him : sgn * T = 0 := by simpa using congrArg Complex.im h0
                have habs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT]
                rw [him, abs_zero] at habs; linarith)).intervalIntegrable _ _)
              (hreal_c.intervalIntegrable _ _) fun x _ => ?_
            rw [norm_div, Complex.norm_exp, show (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) * (w : ℂ)).re = x * w by simp]
            have hden : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
              have h := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
              simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, abs_mul, hsgn, one_mul,
                abs_of_pos hT] at h
              exact h
            exact div_le_div_of_nonneg_left (Real.exp_pos _).le hT hden
        _ = (Real.exp (σ * w) - Real.exp (R * w)) / (T * (-w)) := by
            have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := σ) (b := R)
              (f := fun x : ℝ => -Real.exp (x * w) / (T * (-w))) (f' := fun x : ℝ => Real.exp (x * w) / T)
              (fun x _ => (((hasDerivAt_id x).mul_const w).exp.neg.div_const (T * (-w))).congr_deriv (by
                dsimp only [id]; field_simp [hT.ne', (show -w ≠ 0 by linarith)]))
              (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const T).intervalIntegrable _ _)
            rw [hd]; ring
        _ ≤ Real.exp (σ * w) / (T * (-w)) :=
            div_le_div_of_nonneg_right (by linarith [Real.exp_pos (R * w)]) (mul_nonneg hT.le (by linarith))
    have hbd_R : ∀ R : ℝ, σ + 1 ≤ R →
        ‖(1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (σ * w) / (Real.pi * T * (-w)) +
        ‖∫ t in (-T)..T, Complex.exp (((R : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((R : ℂ) + (t : ℂ) * Complex.I)‖ / (2 * Real.pi) := by
      intro R hR
      have hr := hrect R hR
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hdiff : (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I) =
          ((∫ x in σ..R, Complex.exp (((x : ℂ) + (-T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (-T : ℝ) * Complex.I)) -
           (∫ x in σ..R, Complex.exp (((x : ℂ) + (T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (T : ℝ) * Complex.I)) +
           Complex.I * (∫ t in (-T)..T, Complex.exp (((R : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((R : ℂ) + (t : ℂ) * Complex.I))) /
          (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [eq_div_iff h2piI]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        calc (1 / (2 * (Real.pi : ℂ)) * ∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I)) * (2 * (Real.pi : ℂ) * Complex.I)
            = Complex.I * ∫ t in (-T)..T, Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((σ : ℂ) + (t : ℂ) * Complex.I) := by
              have hcancel : (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ) * Complex.I) = Complex.I := by
                have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
                rw [one_div, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
              rw [mul_right_comm (1 / (2 * (Real.pi : ℂ))) _ _, hcancel]
          _ = _ := by linear_combination -hr
      rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hb1 := hhor_bd (-1) (by norm_num) R hR; simp only [neg_one_mul] at hb1
      have hb2 := hhor_bd 1 (by norm_num) R hR; simp only [one_mul] at hb2
      have htri : ‖((∫ x in σ..R, Complex.exp (((x : ℂ) + (-T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (-T : ℝ) * Complex.I)) -
          (∫ x in σ..R, Complex.exp (((x : ℂ) + (T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (T : ℝ) * Complex.I))) +
          Complex.I * (∫ t in (-T)..T, Complex.exp (((R : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((R : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          ‖∫ x in σ..R, Complex.exp (((x : ℂ) + (-T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (-T : ℝ) * Complex.I)‖ +
          ‖∫ x in σ..R, Complex.exp (((x : ℂ) + (T : ℝ) * Complex.I) * (w : ℂ)) / ((x : ℂ) + (T : ℝ) * Complex.I)‖ +
          ‖Complex.I * (∫ t in (-T)..T, Complex.exp (((R : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((R : ℂ) + (t : ℂ) * Complex.I))‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      rw [norm_mul, Complex.norm_I, one_mul] at htri
      calc _ ≤ (Real.exp (σ * w) / (T * (-w)) + Real.exp (σ * w) / (T * (-w)) + _) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (htri.trans (add_le_add (add_le_add hb1 hb2) le_rfl)) (by positivity)
        _ = _ := by
          have haux : ∀ (a b c d e : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 →
              (d / (b * c) + d / (b * c) + e) / (2 * a) = d / (a * b * c) + e / (2 * a) := by
            intro a b c d e ha hb hc; field_simp [ha, hb, hc]; ring
          exact haux Real.pi T (-w) (Real.exp (σ * w)) _ Real.pi_ne_zero hT.ne' (by linarith)
    have htend_rhs : Tendsto (fun R : ℝ => Real.exp (σ * w) / (Real.pi * T * (-w)) +
        ‖∫ t in (-T)..T, Complex.exp (((R : ℂ) + (t : ℂ) * Complex.I) * (w : ℂ)) / ((R : ℂ) + (t : ℂ) * Complex.I)‖ / (2 * Real.pi))
        atTop (𝓝 (Real.exp (σ * w) / (Real.pi * T * (-w)))) := by
      simpa using tendsto_const_nhds.add ((hlim_r.norm).div_const (2 * Real.pi))
    have hfin := ge_of_tendsto htend_rhs (by filter_upwards [eventually_ge_atTop (σ + 1)] with R hR; exact hbd_R R hR)
    exact hfin.trans_eq (by rw [abs_of_neg hw_neg, Real.rpow_def_of_pos hy, mul_comm])

private def l3E (K k l : ℕ) (ω : BlkIdx K → Bool) (t : ℝ) : ℂ :=
  ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
    ((∏ e ∈ J, sgnBlk K e : ℝ) : ℂ) * ((J.prod (mBlk K) : ℕ) : ℂ) ^ (-(((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
      ((∏ e ∈ J, etaE (qBlk K k) e ω : ℝ) : ℂ)

private lemma l3_E_cont {K k l : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) (ω : BlkIdx K → Bool) :
    Continuous (fun t : ℝ => l3E K k l ω t) := by
  have hb := aBox_bounds hK
  have hbb := blk_basic_bounds hK
  dsimp only [l3E]
  have hcont_sum : ∀ (S : Finset (Finset (BlkIdx K))) (g : Finset (BlkIdx K) → ℝ → ℂ),
      (∀ J ∈ S, Continuous (g J)) → Continuous (fun t => ∑ J ∈ S, g J t) := fun S g hg => by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a S ha ih =>
      have : (fun t => ∑ J ∈ insert a S, g J t) = fun t => g a t + ∑ J ∈ S, g J t := by
        funext t; exact Finset.sum_insert ha
      rw [this]
      exact (hg a (Finset.mem_insert_self a S)).add (ih fun J hJ => hg J (Finset.mem_insert_of_mem hJ))
  refine hcont_sum _ _ fun J _ => ?_
  have hmp : ((J.prod (mBlk K) : ℕ) : ℂ) ≠ 0 := by
    have hpos : 0 < J.prod (mBlk K) := Finset.prod_pos fun e _ => by
      have h1 : (1 : ℝ) ≤ (mBlk K e : ℝ) := hb.hN_ge1.trans (hbb.1 e).1
      exact_mod_cast (show (0 : ℝ) < (mBlk K e : ℝ) by linarith)
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hcp : Continuous (fun t : ℝ => ((J.prod (mBlk K) : ℕ) : ℂ) ^ (-(((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    have heq : (fun t : ℝ => ((J.prod (mBlk K) : ℕ) : ℂ) ^ (-(((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ => Complex.exp (Complex.log ((J.prod (mBlk K) : ℕ) : ℂ) * (-(((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
      funext fun t => Complex.cpow_def_of_ne_zero hmp _
    rw [heq]; fun_prop
  exact (continuous_const.mul hcp).mul continuous_const

set_option maxHeartbeats 400000 in
private lemma l3_EI_bd (hRH : RiemannHypothesis) {K k l : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hl3 : 3 ≤ l) (hl_hi : l < C2Blk * (k + 1)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    let L : ℝ := Real.log N
    let T : ℝ := N ^ (10 * l)
    let σ : ℝ := 1 / 100
    probE (qBlk K k) (fun ω => ∫ t in (-T)..T, ‖l3E K k l ω t‖ / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) ≤
      25 * u1Blk k / Real.sqrt L := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hkp_L : kp ≤ L := by
    have h1 := hk_big_of_log_ge hlog
    by_contra hgt; push Not at hgt
    have : L ^ 3 < kp ^ 3 := pow_lt_pow_left₀ hgt (by linarith [hb.hlogN]) (by norm_num)
    have : kp ^ 3 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 by linarith [show 0 ≤ kp ^ 52 by positivity]]
  have hqb := q_bounds hRH hK hkp_L
  have hbb := blk_basic_bounds hK
  set T : ℝ := N ^ (10 * l)
  set σ : ℝ := 1 / 100
  have hT_pos : 0 < T := pow_pos hb.hN_pos (10 * l)
  have hσ_pos : 0 < σ := by norm_num
  let E_l : (BlkIdx K → Bool) → ℝ → ℂ := l3E K k l
  let I_l : (BlkIdx K → Bool) → ℝ := fun ω =>
    ∫ t in (-T)..T, ‖E_l ω t‖ / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
  have hE_orth : ∀ t : ℝ, probE (qBlk K k) (fun ω => ‖E_l ω t‖ ^ 2) ≤ (3 * kp / L) ^ l / (l.factorial : ℝ) := fun t => by
    have hnorm_sq : ∀ ω, ‖E_l ω t‖ ^ 2 = (E_l ω t).re ^ 2 + (E_l ω t).im ^ 2 := fun ω => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp_rw [hnorm_sq, probE_add]
    have horth : ∀ (w : Finset (BlkIdx K) → ℝ),
        probE (qBlk K k) (fun ω => (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          w J * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2) =
        ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          w J ^ 2 * ∏ e ∈ J, (qBlk K k e * (1 - qBlk K k e)) := fun w => by
      have hexp : ∀ ω, (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, w J * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2 =
          ∑ J1 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, ∑ J2 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (w J1 * w J2) * ((∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) := fun ω => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun J1 _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J2 _ => by ring
      simp_rw [hexp, probE_sum, probE_const_mul]
      refine Finset.sum_congr rfl fun J1 hJ1 => ?_
      rw [Finset.sum_eq_single J1 (fun J2 hJ2 hne => ?_) (fun h => absurd hJ1 h)]
      · have hsq : probE (qBlk K k) (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J1, etaE (qBlk K k) e ω)) =
            ∏ e ∈ J1, (qBlk K k e * (1 - qBlk K k e)) := by
          have hfeq : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J1, etaE (qBlk K k) e ω)) =
              fun ω => ∏ e : BlkIdx K, (if e ∈ J1 then ((if ω e then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1) := by
            funext ω; rw [← Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
            exact Finset.prod_congr rfl fun e _ => by dsimp only [etaE]; ring
          rw [hfeq, probE_prod_indep (qBlk K k) (fun e b => if e ∈ J1 then ((if b then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1)]
          have hfac : ∀ e : BlkIdx K,
              (qBlk K k e * (if e ∈ J1 then ((if true then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1) +
               (1 - qBlk K k e) * (if e ∈ J1 then ((if false then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1)) =
              if e ∈ J1 then qBlk K k e * (1 - qBlk K k e) else 1 := fun e => by
            by_cases he : e ∈ J1 <;> simp [he] <;> ring
          rw [Finset.prod_congr rfl fun e _ => hfac e, Finset.prod_ite_mem, Finset.univ_inter]
        rw [hsq, sq]
      · have hsym : (J1 \ J2).Nonempty ∨ (J2 \ J1).Nonempty := by
          by_contra hc; push Not at hc
          exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hc.1) (Finset.sdiff_eq_empty_iff_subset.mp hc.2)).symm
        obtain ⟨e0, he0⟩ : ∃ e0, (e0 ∈ J1 ∧ e0 ∉ J2) ∨ (e0 ∈ J2 ∧ e0 ∉ J1) := by
          rcases hsym with ⟨e, he⟩ | ⟨e, he⟩
          · exact ⟨e, Or.inl (Finset.mem_sdiff.mp he)⟩
          · exact ⟨e, Or.inr (Finset.mem_sdiff.mp he)⟩
        have hz : probE (qBlk K k) (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) = 0 := by
          rcases he0 with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hrew : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) =
                fun ω => ((∏ e ∈ J1.erase e0, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) * etaE (qBlk K k) e0 ω := by
              funext ω; rw [← Finset.mul_prod_erase J1 _ h1]; ring
            rw [hrew]; exact probE_mul_eta_eq_zero _ e0 _ fun ω b => by
              congr 1 <;> refine Finset.prod_congr rfl fun e he => by
                have hne' : e ≠ e0 := by first | exact (Finset.mem_erase.mp he).1 | exact fun heq => h2 (heq ▸ he)
                simp only [etaE, Function.update, hne', dite_false]
          · have hrew : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * ∏ e ∈ J2, etaE (qBlk K k) e ω) =
                fun ω => ((∏ e ∈ J1, etaE (qBlk K k) e ω) * ∏ e ∈ J2.erase e0, etaE (qBlk K k) e ω) * etaE (qBlk K k) e0 ω := by
              funext ω; rw [← Finset.mul_prod_erase J2 _ h2]; ring
            rw [hrew]; exact probE_mul_eta_eq_zero _ e0 _ fun ω b => by
              congr 1 <;> refine Finset.prod_congr rfl fun e he => by
                have hne' : e ≠ e0 := by first | exact (Finset.mem_erase.mp he).1 | exact fun heq => h1 (heq ▸ he)
                simp only [etaE, Function.update, hne', dite_false]
        rw [hz, mul_zero]
    have hre_eq : ∀ ω, (E_l ω t).re = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        ((∏ e ∈ J, sgnBlk K e) * (((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))).re) *
          ∏ e ∈ J, etaE (qBlk K k) e ω := fun ω => by
      dsimp only [E_l, l3E]; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun J _ => by
        have hσe : -(((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = -((σ : ℂ) + (t : ℂ) * Complex.I) := by
          dsimp only [σ]
        rw [hσe, show (↑(∏ e ∈ J, sgnBlk K e) : ℂ) * ((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            (↑(∏ e ∈ J, etaE (qBlk K k) e ω) : ℂ) =
          (((∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω : ℝ) : ℂ) *
            ((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) by rw [Complex.ofReal_mul]; ring,
          Complex.re_ofReal_mul]; ring
    have him_eq : ∀ ω, (E_l ω t).im = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        ((∏ e ∈ J, sgnBlk K e) * (((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))).im) *
          ∏ e ∈ J, etaE (qBlk K k) e ω := fun ω => by
      dsimp only [E_l, l3E]; rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun J _ => by
        have hσe : -(((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = -((σ : ℂ) + (t : ℂ) * Complex.I) := by
          dsimp only [σ]
        rw [hσe, show (↑(∏ e ∈ J, sgnBlk K e) : ℂ) * ((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            (↑(∏ e ∈ J, etaE (qBlk K k) e ω) : ℂ) =
          (((∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω : ℝ) : ℂ) *
            ((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) by rw [Complex.ofReal_mul]; ring,
          Complex.im_ofReal_mul]; ring
    simp_rw [hre_eq, him_eq, horth, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, N ^ (-(l : ℝ) / 50) * ∏ e ∈ J, qBlk K k e := by
          refine Finset.sum_le_sum fun J hJ => ?_
          rw [← add_mul]
          have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
          have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
            rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
              _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
          have hmp : 0 < J.prod (mBlk K) := Finset.prod_pos fun e _ => by
            have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
          have hsq_c : ((∏ e ∈ J, sgnBlk K e) * (((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))).re) ^ 2 +
              ((∏ e ∈ J, sgnBlk K e) * (((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))).im) ^ 2 =
              ((J.prod (mBlk K) : ℕ) : ℝ) ^ (-(1:ℝ)/50) := by
            have hs1 : (∏ e ∈ J, sgnBlk K e) ^ 2 = 1 := by
              rw [← sq_abs, Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e, one_pow]
            calc _ = (∏ e ∈ J, sgnBlk K e) ^ 2 * ‖((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; ring
              _ = (((J.prod (mBlk K) : ℕ) : ℝ) ^ (-σ)) ^ 2 := by
                  rw [hs1, one_mul, Complex.norm_natCast_cpow_of_pos hmp]; simp
              _ = ((J.prod (mBlk K) : ℕ) : ℝ) ^ (-(1:ℝ)/50) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; dsimp only [σ]; norm_num
          rw [hsq_c]
          refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun e _ => mul_nonneg (hqb.hq01 e).1 (by linarith [(hqb.hq01 e).2]))
            (fun e _ => by nlinarith [(hqb.hq01 e).1, (hqb.hq01 e).2])) (Finset.prod_nonneg fun e _ => mul_nonneg (hqb.hq01 e).1 (by linarith [(hqb.hq01 e).2])) (by positivity)
          exact (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos l) hprod_m (by norm_num)).trans_eq
            (by rw [← Real.rpow_natCast N l, ← Real.rpow_mul hb.hN_pos.le]; congr 1; ring)
      _ = N ^ (-(l : ℝ) / 50) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, ∏ e ∈ J, qBlk K k e := (Finset.mul_sum _ _ _).symm
      _ ≤ N ^ (-(l : ℝ) / 50) * ((3 * kp * N ^ ((1:ℝ)/50) / L) ^ l / (l.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ((sum_prod_le_pow_div_fact Finset.univ (qBlk K k) (fun e => (hqb.hq01 e).1) l).trans
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1)
              (hqb.hsum_all.trans ((mul_le_mul_of_nonneg_left hqb.hM_le (by norm_num)).trans_eq (by ring))) l) (by positivity))) (by positivity)
      _ = (3 * kp / L) ^ l / (l.factorial : ℝ) := by
          have hpw : N ^ (-(l : ℝ) / 50) * (N ^ ((1:ℝ)/50)) ^ l = 1 := by
            rw [← Real.rpow_natCast (N ^ _) l, ← Real.rpow_mul hb.hN_pos.le, ← Real.rpow_add hb.hN_pos]
            convert Real.rpow_zero N; ring
          rw [show 3 * kp * N ^ ((1:ℝ)/50) / L = (3 * kp / L) * N ^ ((1:ℝ)/50) by ring, mul_pow]
          rw [mul_div_assoc', ← mul_assoc, mul_comm (N ^ (-(l:ℝ)/50)), mul_assoc, hpw, mul_one]
  -- Finish via finite-sum Tonelli + Perron indicator truncation + Markov on `I_l`
  have hE_cont : ∀ ω, Continuous (fun t : ℝ => E_l ω t) := l3_E_cont hK
  have hden_pos : ∀ t : ℝ, 0 < ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := fun t =>
    norm_pos_iff.mpr fun h0 => by have := congrArg Complex.re h0; simp at this; linarith
  have hden_cont : Continuous (fun t : ℝ => ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) := by fun_prop
  have hI_nn : ∀ ω, 0 ≤ I_l ω := fun ω =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => div_nonneg (norm_nonneg _) (hden_pos t).le
  have hton : probE (qBlk K k) I_l =
      ∫ t in (-T)..T, probE (qBlk K k) (fun ω => ‖E_l ω t‖) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    have hgen : ∀ {E : Type} [Fintype E] (q : E → ℝ) (f : (E → Bool) → ℝ → ℝ),
        (∀ ω, Continuous (f ω)) →
        probE q (fun ω => ∫ t in (-T)..T, f ω t) =
          ∫ t in (-T)..T, probE q (fun ω => f ω t) := fun {E} _ q f hf => by
      unfold probE
      have hsum_int : ∀ (S : Finset (E → Bool)) (g : (E → Bool) → ℝ → ℝ),
          (∀ ω ∈ S, Continuous (g ω)) →
          ∑ ω ∈ S, ∫ t in (-T)..T, g ω t = ∫ t in (-T)..T, ∑ ω ∈ S, g ω t := fun S g hg => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, ih (fun ω hω => hg ω (Finset.mem_insert_of_mem hω))]
          have hS_cont : Continuous (fun t => ∑ ω ∈ S, g ω t) := by
            have hAux : ∀ T' : Finset (E → Bool), (∀ ω ∈ T', Continuous (g ω)) → Continuous (fun t => ∑ ω ∈ T', g ω t) := fun T' hT' => by
              induction T' using Finset.induction_on with
              | empty => simpa using continuous_const
              | @insert b U hb ih' =>
                have heq : (fun t => ∑ ω ∈ insert b U, g ω t) = fun t => g b t + ∑ ω ∈ U, g ω t :=
                  funext fun t => Finset.sum_insert hb
                rw [heq]
                exact (hT' b (Finset.mem_insert_self b U)).add (ih' fun ω hω => hT' ω (Finset.mem_insert_of_mem hω))
            exact hAux S fun ω hω => hg ω (Finset.mem_insert_of_mem hω)
          rw [← intervalIntegral.integral_add ((hg a (Finset.mem_insert_self a S)).intervalIntegrable _ _)
            (hS_cont.intervalIntegrable _ _)]
          congr 1; funext t; exact (Finset.sum_insert ha).symm
      calc ∑ ω : E → Bool, (∏ e : E, if ω e then q e else 1 - q e) * ∫ t in (-T)..T, f ω t
          = ∑ ω : E → Bool, ∫ t in (-T)..T, (∏ e : E, if ω e then q e else 1 - q e) * f ω t :=
            Finset.sum_congr rfl fun ω _ => (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ t in (-T)..T, ∑ ω : E → Bool, (∏ e : E, if ω e then q e else 1 - q e) * f ω t :=
            hsum_int Finset.univ _ fun ω _ => continuous_const.mul (hf ω)
    have h1 := hgen (qBlk K k) (fun ω t => ‖E_l ω t‖ / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖)
      fun ω => (hE_cont ω).norm.div hden_cont fun t => (hden_pos t).ne'
    refine h1.trans (intervalIntegral.integral_congr fun t _ => ?_)
    unfold probE; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hcs_t : ∀ t : ℝ, probE (qBlk K k) (fun ω => ‖E_l ω t‖) ≤ (3 * kp / L) ^ ((l : ℝ) / 2) := fun t => by
    have hsq_gen : ∀ {E : Type} [Fintype E] (q : E → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (f : (E → Bool) → ℝ),
        (probE q f) ^ 2 ≤ probE q (fun ω => f ω ^ 2) := fun {E} _ q hq f => by
      unfold probE
      let w : (E → Bool) → ℝ := fun ω => ∏ e : E, if ω e then q e else 1 - q e
      have hw_nn : ∀ ω, 0 ≤ w ω := fun ω => Finset.prod_nonneg fun e _ => by
        cases ω e <;> simp <;> linarith [(hq e).1, (hq e).2]
      have hw_sum : ∑ ω : E → Bool, w ω = 1 := by
        have h1 : probE q (fun _ => (1 : ℝ)) = 1 := probE_one q
        unfold probE at h1
        simpa only [mul_one] using h1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (E → Bool))
        (fun ω => Real.sqrt (w ω)) (fun ω => Real.sqrt (w ω) * f ω)
      have hlhs : ∑ ω : E → Bool, Real.sqrt (w ω) * (Real.sqrt (w ω) * f ω) = ∑ ω, w ω * f ω :=
        Finset.sum_congr rfl fun ω _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn ω)]
      have hr1 : ∑ ω : E → Bool, (Real.sqrt (w ω)) ^ 2 = 1 := by
        rw [Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (hw_nn ω), hw_sum]
      have hr2 : ∑ ω : E → Bool, (Real.sqrt (w ω) * f ω) ^ 2 = ∑ ω, w ω * f ω ^ 2 :=
        Finset.sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (hw_nn ω)]
      rwa [hlhs, hr1, hr2, one_mul] at hcs
    have hsq_le := hsq_gen (qBlk K k) hqb.hq01 (fun ω => ‖E_l ω t‖)
    have hvar_bd : probE (qBlk K k) (fun ω => ‖E_l ω t‖ ^ 2) ≤ (3 * kp / L) ^ l :=
      (hE_orth t).trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos l))
    have hnn : 0 ≤ probE (qBlk K k) (fun ω => ‖E_l ω t‖) :=
      probE_mono hqb.hq01 (f := fun _ => 0) (fun _ => norm_nonneg _) |>.trans' (by simp [probE])
    calc _ = Real.sqrt ((probE (qBlk K k) (fun ω => ‖E_l ω t‖)) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((3 * kp / L) ^ l) := Real.sqrt_le_sqrt (hsq_le.trans hvar_bd)
      _ = (3 * kp / L) ^ ((l : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ l, ← Real.rpow_mul (by have := hb.hlogN; positivity)]; congr 1; ring
  have hlogT_int : ∫ t in (-T)..T, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ 25 * (l : ℝ) * L := by
    have hT1 : 1 ≤ T := one_le_pow₀ hb.hN_ge1
    have heven : ∫ t in (-T)..T, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ =
        2 * ∫ t in (0 : ℝ)..T, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun t : ℝ => (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) (a := -T) (b := 0) (c := T)
        ((continuous_const.div hden_cont fun t => (hden_pos t).ne').intervalIntegrable _ _)
        ((continuous_const.div hden_cont fun t => (hden_pos t).ne').intervalIntegrable _ _)
      have hneg : ∫ t in (-T)..(0 : ℝ), (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ =
          ∫ t in (0 : ℝ)..T, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
          (f := fun t : ℝ => (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖)
        simp only [neg_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun t _ => ?_
        congr 1
        have : ‖(σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖ = ‖starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
          congr 1; simp [sub_eq_add_neg]
        rw [this, Complex.norm_conj]
      linarith
    have hcont_inv : Continuous (fun t : ℝ => (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) :=
      continuous_const.div hden_cont fun t => (hden_pos t).ne'
    rw [heven, ← intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 1) (c := T)
      (hcont_inv.intervalIntegrable _ _) (hcont_inv.intervalIntegrable _ _)]
    have h01 : ∫ t in (0 : ℝ)..1, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ 100 := by
      calc _ ≤ ∫ _t in (0 : ℝ)..1, (100 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
            ((continuous_const.div hden_cont fun t => (hden_pos t).ne').intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun t _ => by
              have hre : σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
                have := Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
                simp [abs_of_pos hσ_pos] at this; exact this
              change 1 / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ 100
              rw [div_le_iff₀ (hden_pos t)]; dsimp only [σ] at hre; linarith
        _ = 100 := by simp
    have h1T : ∫ t in (1 : ℝ)..T, (1 : ℝ) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ Real.log T := by
      calc _ ≤ ∫ t in (1 : ℝ)..T, (1 : ℝ) / t := intervalIntegral.integral_mono_on hT1
            ((continuous_const.div hden_cont fun t => (hden_pos t).ne').intervalIntegrable _ _)
            ((ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le hT1]; exact continuousOn_const.div continuousOn_id fun t ht => by linarith [ht.1])))
            fun t ht => by
              have him : t ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
                have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
                simp [abs_of_pos (by linarith [ht.1] : 0 < t)] at this; exact this
              exact div_le_div_of_nonneg_left zero_le_one (by linarith [ht.1]) him
        _ = Real.log T := by
            have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := T)
              (f := Real.log) (f' := fun t : ℝ => (1 : ℝ) / t)
              (fun t ht => by
                rw [Set.uIcc_of_le hT1] at ht
                simpa only [one_div] using Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0))
              (ContinuousOn.intervalIntegrable (by
                rw [Set.uIcc_of_le hT1]; exact continuousOn_const.div continuousOn_id fun t ht => by linarith [ht.1]))
            simpa only [Real.log_one, sub_zero] using hd
    have hlogT : Real.log T = 10 * (l : ℝ) * L := by
      dsimp only [T, L]; rw [Real.log_pow]; push_cast; ring
    have hl_ge3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
    nlinarith [hb.hlogN]
  have hEI_bd : probE (qBlk K k) I_l ≤ 25 * u1Blk k / Real.sqrt L := by
    have hL_pos : 0 < L := by linarith [hb.hlogN]
    have hL_ge1 : 1 ≤ L := by linarith [hb.hlogN]
    have hprob_cont : Continuous (fun t : ℝ => probE (qBlk K k) (fun ω => ‖E_l ω t‖)) := by
      have hgen : ∀ {E : Type} [Fintype E] (q : E → ℝ) (g : (E → Bool) → ℝ → ℝ),
          (∀ ω, Continuous (g ω)) → Continuous (fun t : ℝ => probE q (fun ω => g ω t)) := fun {E} _ q g hg => by
        unfold probE
        have hAux : ∀ T' : Finset (E → Bool),
            Continuous (fun t : ℝ => ∑ ω ∈ T', (∏ e : E, if ω e then q e else 1 - q e) * g ω t) := fun T' => by
          induction T' using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert b U hb ih' =>
            have heq : (fun t : ℝ => ∑ ω ∈ insert b U, (∏ e : E, if ω e then q e else 1 - q e) * g ω t) =
                fun t : ℝ => (∏ e : E, if b e then q e else 1 - q e) * g b t +
                  ∑ ω ∈ U, (∏ e : E, if ω e then q e else 1 - q e) * g ω t :=
              funext fun t => Finset.sum_insert hb
            rw [heq]; exact (continuous_const.mul (hg b)).add ih'
        exact hAux Finset.univ
      exact hgen (qBlk K k) (fun ω t => ‖E_l ω t‖) fun ω => (hE_cont ω).norm
    have h1 : probE (qBlk K k) I_l ≤ (3 * kp / L) ^ ((l : ℝ) / 2) * (25 * (l : ℝ) * L) := by
      rw [hton]
      have hlhs_i : IntervalIntegrable (fun t : ℝ => probE (qBlk K k) (fun ω => ‖E_l ω t‖) / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) volume (-T) T :=
        (hprob_cont.div hden_cont fun t => (hden_pos t).ne').intervalIntegrable _ _
      have hrhs_i : IntervalIntegrable (fun t : ℝ => (3 * kp / L) ^ ((l : ℝ) / 2) * (1 / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖)) volume (-T) T :=
        (continuous_const.mul (continuous_const.div hden_cont fun t => (hden_pos t).ne')).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by linarith) hlhs_i hrhs_i
        fun t _ => by rw [mul_one_div]; exact div_le_div_of_nonneg_right (hcs_t t) (hden_pos t).le
      exact hmono.trans ((intervalIntegral.integral_const_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left hlogT_int (by positivity)))
    have hl_le : l ≤ C2Blk * (k + 1) := hl_hi.le
    have hl_pow : (l : ℝ) * (3 * kp) ^ ((l : ℝ) / 2) ≤ u1Blk k := by
      have h1' : (3 * kp) ^ ((l : ℝ) / 2) ≤ (3 * kp) ^ l := by
        rw [← Real.rpow_natCast (3 * kp) l]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) l])
      have h2' : (l : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast Nat.lt_two_pow_self.le
      calc _ ≤ (2 : ℝ) ^ l * (3 * kp) ^ l := mul_le_mul h2' h1' (by positivity) (by positivity)
        _ = (6 * kp) ^ l := by rw [← mul_pow]; congr 1; ring
        _ ≤ (10 ^ 3 * kp) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
        _ ≤ (10 ^ 3 * kp) ^ (C2Blk * (k + 1)) := pow_le_pow_right₀ (by linarith) hl_le
        _ = u1Blk k := (u1Blk_eq k).symm
    have hL_pow : (L ^ ((l : ℝ) / 2))⁻¹ * L ≤ (Real.sqrt L)⁻¹ := by
      have hl_ge3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL_pos.le, ← Real.rpow_neg hL_pos.le]
      conv_lhs => rhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    refine h1.trans ?_
    calc (3 * kp / L) ^ ((l : ℝ) / 2) * (25 * (l : ℝ) * L)
        = 25 * ((l : ℝ) * (3 * kp) ^ ((l : ℝ) / 2)) * ((L ^ ((l : ℝ) / 2))⁻¹ * L) := by
          rw [Real.div_rpow (by positivity) hL_pos.le, div_eq_mul_inv]; ring
      _ ≤ 25 * u1Blk k * (Real.sqrt L)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl_pow (by norm_num)) hL_pow (by positivity) (by linarith [u1Blk_ge1 k])
      _ = 25 * u1Blk k / Real.sqrt L := by rw [div_eq_mul_inv]
  exact hEI_bd

private lemma l3_log_err_bound {K k l : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) :
    ∀ (n j : ℕ) (mJ : ℕ), ((K ^ 2 : ℕ) : ℝ) ^ l ≤ (n : ℝ) → (n : ℝ) ≤ uCutBlk k * ((K ^ 2 : ℕ) : ℝ) ^ l →
      1 ≤ j → j ≤ ⌊uCutBlk k⌋₊ → ((K ^ 2 : ℕ) : ℝ) ^ l ≤ (mJ : ℝ) →
      1 / (8 * uCutBlk k * ((K ^ 2 : ℕ) : ℝ) ^ l) ≤ |Real.log (((n : ℝ) + 1 / 2) / ((j : ℝ) * (mJ : ℝ)))| := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  intro n j mJ hn_lo hn_hi hj1 hj_hi hm_lo
  set num : ℝ := (n : ℝ) + 1 / 2
  set den : ℝ := (j : ℝ) * (mJ : ℝ)
  have hnum_pos : 0 < num := by dsimp only [num]; positivity
  have hden_pos' : 0 < den := mul_pos (by exact_mod_cast hj1) (lt_of_lt_of_le (pow_pos hb.hN_pos l) hm_lo)
  have hnum_le : num ≤ 2 * uCutBlk k * N ^ l := by
    dsimp only [num]; linarith [show (1 : ℝ) ≤ uCutBlk k * N ^ l by exact one_le_mul_of_one_le_of_one_le (uCutBlk_ge1 k) (one_le_pow₀ hb.hN_ge1)]
  have hgap : (1 / 2 : ℝ) ≤ |num - den| := by
    have hcast : den = ((j * mJ : ℕ) : ℝ) := by dsimp only [den]; push_cast; rfl
    rw [hcast]; dsimp only [num]
    by_cases h : j * mJ ≤ n
    · have hle : ((j * mJ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hge : (n : ℝ) + 1 ≤ ((j * mJ : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ j * mJ)
      rw [abs_of_neg (by linarith)]; linarith
  by_cases hgt : den < num
  · have hy1 : 1 < num / den := (one_lt_div hden_pos').mpr hgt
    have hlb : 1 - (num / den)⁻¹ ≤ Real.log (num / den) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos hnum_pos hden_pos'))
      rw [Real.log_inv] at this; linarith
    rw [abs_of_pos (Real.log_pos hy1)]
    have heq : 1 - (num / den)⁻¹ = (num - den) / num := by field_simp [hnum_pos.ne', hden_pos'.ne']
    rw [heq] at hlb
    have hg1 : (1 / 2 : ℝ) ≤ num - den := by rwa [abs_of_pos (by linarith)] at hgap
    have hu0 : 0 < uCutBlk k := lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)
    have h1 : 1 / (8 * uCutBlk k * N ^ l) ≤ (1 / 2) / (2 * uCutBlk k * N ^ l) := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hu0) (pow_pos hb.hN_pos l))
        (mul_pos (mul_pos (by norm_num) hu0) (pow_pos hb.hN_pos l))]
      linarith [mul_pos hu0 (pow_pos hb.hN_pos l)]
    have h2 : (1 / 2) / (2 * uCutBlk k * N ^ l) ≤ (num - den) / num := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hu0) (pow_pos hb.hN_pos l)) hnum_pos]
      exact mul_le_mul hg1 hnum_le hnum_pos.le (by linarith)
    exact (h1.trans h2).trans hlb
  · push Not at hgt
    have hlt : num < den := lt_of_le_of_ne hgt fun heq => by
      rw [heq, sub_self, abs_zero] at hgap; norm_num at hgap
    have hy1 : num / den < 1 := (div_lt_one hden_pos').mpr hlt
    rw [abs_of_neg (Real.log_neg (div_pos hnum_pos hden_pos') hy1)]
    by_cases h2 : 2 * num ≤ den
    · have : Real.log (den / num) ≥ Real.log 2 := Real.log_le_log (by norm_num) ((le_div_iff₀ hnum_pos).mpr h2)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have heq : -Real.log (num / den) = Real.log (den / num) := by rw [← Real.log_inv, inv_div]
      rw [heq]
      have hsmall : 1 / (8 * uCutBlk k * N ^ l) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (by nlinarith [uCutBlk_ge1 k, one_le_pow₀ hb.hN_ge1 (n := l)])
      linarith
    · push Not at h2
      have hlb : 1 - num / den ≤ Real.log (den / num) := by
        have := Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos')
        rw [show Real.log (den / num) = -Real.log (num / den) by rw [← Real.log_inv, inv_div]]; linarith
      have heq : -Real.log (num / den) = Real.log (den / num) := by rw [← Real.log_inv, inv_div]
      rw [heq]
      have heq2 : 1 - num / den = (den - num) / den := by field_simp [hden_pos'.ne']
      have hg1 : (1 / 2 : ℝ) ≤ den - num := by rwa [abs_of_neg (by linarith), neg_sub] at hgap
      have hden_le : den ≤ 4 * uCutBlk k * N ^ l := by linarith
      have hu0 : 0 < uCutBlk k := lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)
      have h1 : 1 / (8 * uCutBlk k * N ^ l) = (1 / 2) / (4 * uCutBlk k * N ^ l) := by
        field_simp [hu0.ne', (pow_pos hb.hN_pos l).ne']; ring
      have h2 : (1 / 2) / (4 * uCutBlk k * N ^ l) ≤ (den - num) / den := by
        rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hu0) (pow_pos hb.hN_pos l)) hden_pos']
        exact mul_le_mul hg1 hden_le hden_pos'.le (by linarith)
      rw [h1]; exact h2.trans (by rw [← heq2]; exact hlb)

private lemma l3_card_idx_le {K : ℕ} (hK : Real.exp 20000 ≤ (K : ℝ)) :
    (Fintype.card (BlkIdx K) : ℝ) ≤ 25 * ((K ^ 2 : ℕ) : ℝ) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hqa : (QaSet K).card ≤ 2 * K := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
  have hqb' : (QbSet K).card ≤ 4 * K := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
  have hq1 : (Q1Set K).card ≤ U1Blk K := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
  have hU1 : (U1Blk K : ℝ) ≤ 9 * N := hb.hU1_hi
  have htot : (Fintype.card (BlkIdx K) : ℝ) = (QaSet K).card * (QbSet K).card + (Q1Set K).card := by
    simp [BlkIdx, Fintype.card_sum, Finset.card_product]
  rw [htot]
  have hprod : ((QaSet K).card : ℝ) * ((QbSet K).card : ℝ) ≤ 8 * N := by
    calc _ ≤ (2 * (K : ℝ)) * (4 * (K : ℝ)) := mul_le_mul (by exact_mod_cast hqa) (by exact_mod_cast hqb') (Nat.cast_nonneg _) (by positivity)
      _ = 8 * N := by dsimp only [N]; rw [hb.hN_eq]; ring
  linarith [(by exact_mod_cast hq1 : ((Q1Set K).card : ℝ) ≤ U1Blk K)]

set_option maxHeartbeats 800000 in
/-- `3 ≤ l < C2Blk * (k + 1), r = 0` maximal bound on `n ∈ [1, ⌊u_cut * N^l⌋]` via Perron + `L²` orthogonality. -/
lemma chaos_l3_max_prob_le (hRH : RiemannHypothesis) {K k l : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hl3 : 3 ≤ l) (hl_hi : l < C2Blk * (k + 1)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0) ≤ 1 / (1000 * ((C2Blk * (k + 1) : ℕ) : ℝ)) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hkp_L : kp ≤ L := by
    have h1 := hk_big_of_log_ge hlog
    by_contra hgt; push Not at hgt
    have : L ^ 3 < kp ^ 3 := pow_lt_pow_left₀ hgt (by linarith [hb.hlogN]) (by norm_num)
    have : kp ^ 3 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 by linarith [show 0 ≤ kp ^ 52 by positivity]]
  have hqb := q_bounds hRH hK hkp_L
  have hbb := blk_basic_bounds hK
  set T : ℝ := N ^ (10 * l)
  set σ : ℝ := 1 / 100
  have hT_pos : 0 < T := pow_pos hb.hN_pos (10 * l)
  have hσ_pos : 0 < σ := by norm_num
  let E_l : (BlkIdx K → Bool) → ℝ → ℂ := l3E K k l
  let I_l : (BlkIdx K → Bool) → ℝ := fun ω =>
    ∫ t in (-T)..T, ‖E_l ω t‖ / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
  have hE_cont : ∀ ω, Continuous (fun t : ℝ => E_l ω t) := l3_E_cont hK
  have hden_pos : ∀ t : ℝ, 0 < ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := fun t =>
    norm_pos_iff.mpr fun h0 => by have := congrArg Complex.re h0; simp at this; linarith
  have hden_cont : Continuous (fun t : ℝ => ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) := by fun_prop
  have hI_nn : ∀ ω, 0 ≤ I_l ω := fun ω =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => div_nonneg (norm_nonneg _) (hden_pos t).le
  have hEI_bd : probE (qBlk K k) I_l ≤ 25 * u1Blk k / Real.sqrt L :=
    l3_EI_bd hRH hK hlog hl3 hl_hi
  have hlog_err := l3_log_err_bound (k := k) (l := l) hK
  have hcard_idx : (Fintype.card (BlkIdx K) : ℝ) ≤ 25 * N := l3_card_idx_le hK
  have hperron_pull : ∀ ω, (∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
      tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
        |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
            ∏ e ∈ J, etaE (qBlk K k) e ω|) →
      tIntBlk k l 0 / (4 * uCutBlk k) ≤ I_l ω := fun ω ⟨n, hnI, hbig⟩ => by
    have hn_hi : (n : ℝ) ≤ uCutBlk k * N ^ l :=
      (by exact_mod_cast (Finset.mem_Icc.mp hnI).2 : (n : ℝ) ≤ ⌊uCutBlk k * N ^ l⌋₊).trans
        (Nat.floor_le (by have := uCutBlk_ge1 k; positivity))
    have hn_lo : N ^ l ≤ (n : ℝ) := by
      by_contra hlt; push Not at hlt
      have hz : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
            ∏ e ∈ J, etaE (qBlk K k) e ω = 0 := Finset.sum_eq_zero fun J hJ => by
        have hm_ge : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
            _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
        rw [Nat.floor_eq_zero.mpr ((div_lt_one (lt_of_lt_of_le (pow_pos hb.hN_pos l) hm_ge)).mpr (lt_of_lt_of_le hlt hm_ge))]; simp
      rw [hz, abs_zero, mul_zero] at hbig
      have : 0 < tIntBlk k l 0 / 2 := by unfold tIntBlk; have := etaScaleBlk_pos k; positivity
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (pow_pos hb.hN_pos l) hn_lo
    set J_max : ℕ := ⌊uCutBlk k⌋₊
    set err_sum : ℝ := ∑ j ∈ Finset.Icc 1 J_max,
      ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        (∏ e ∈ J, (sgnBlk K e * etaE (qBlk K k) e ω)) *
          ((if 1 < ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) then (1 : ℝ) else 0) -
           ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
              ((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
                ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
    have hfl_eq : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) =
        ∑ j ∈ Finset.Icc 1 J_max,
          if 1 < ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) then (1 : ℝ) else 0 := fun J hJ => by
      have hm_ge : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
        rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
          _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
      have hm_pos : (0 : ℝ) < (J.prod (mBlk K) : ℕ) := lt_of_lt_of_le (pow_pos hb.hN_pos l) hm_ge
      have hle_J : ⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ ≤ J_max :=
        Nat.floor_mono ((div_le_iff₀ hm_pos).mpr (hn_hi.trans (mul_le_mul_of_nonneg_left hm_ge (by linarith [uCutBlk_ge1 k]))))
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc 1 J_max).filter (fun j : ℕ => 1 < ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ))) =
          Finset.Icc 1 ⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1j, _⟩, hy⟩
          have hj_pos : (0 : ℝ) < j := by exact_mod_cast h1j
          have hlt := (one_lt_div (mul_pos hj_pos hm_pos)).mp hy
          have hnat : j * J.prod (mBlk K) ≤ n := by
            by_contra hc; push Not at hc
            have : (n : ℝ) + 1 ≤ ((j * J.prod (mBlk K) : ℕ) : ℝ) := by exact_mod_cast hc
            rw [Nat.cast_mul] at this; linarith
          exact ⟨h1j, Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by exact_mod_cast hnat))⟩
        · rintro ⟨h1j, hjf⟩
          have hj_pos : (0 : ℝ) < j := by exact_mod_cast h1j
          have hjm : (j : ℝ) * (J.prod (mBlk K) : ℕ) ≤ (n : ℝ) :=
            (le_div_iff₀ hm_pos).mp ((by exact_mod_cast hjf : (j:ℝ) ≤ _).trans (Nat.floor_le (by positivity)))
          exact ⟨⟨h1j, hjf.trans hle_J⟩, (one_lt_div (mul_pos hj_pos hm_pos)).mpr (by linarith)⟩
      rw [show (∑ j ∈ (Finset.Icc 1 J_max).filter (fun j : ℕ => 1 < ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ))), (1 : ℝ)) =
        ((Finset.Icc 1 ⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊).card : ℝ) by
          rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one],
        Nat.card_Icc, Nat.add_sub_cancel]
    have hmain_eq : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
            ∏ e ∈ J, etaE (qBlk K k) e ω =
        err_sum + ∑ j ∈ Finset.Icc 1 J_max,
          ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * E_l ω t /
              ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
      have hterm_eq : ∀ j ∈ Finset.Icc 1 J_max,
          ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, (sgnBlk K e * etaE (qBlk K k) e ω)) *
            ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
              ((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
                ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
          ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * E_l ω t /
              ((σ : ℂ) + (t : ℂ) * Complex.I)).re := fun j hj => by
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hre_pull : ∀ (c : ℝ) (z : ℂ), c * z.re = ((c : ℂ) * z).re := fun c z => (Complex.re_ofReal_mul c z).symm
        rw [Finset.sum_congr rfl fun J _ => hre_pull _ _, ← Complex.re_sum]
        refine congrArg Complex.re ?_
        have hint : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            IntervalIntegrable (fun t : ℝ =>
              ((∏ e ∈ J, (sgnBlk K e * etaE (qBlk K k) e ω) : ℝ) : ℂ) *
              (((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
                ((σ : ℂ) + (t : ℂ) * Complex.I))) volume (-T) T := fun J _ => by
          have hm_prod_pos : (0 : ℝ) < (J.prod (mBlk K) : ℕ) := by
            exact_mod_cast Finset.prod_pos fun e _ => by
              have : (1 : ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1
              exact_mod_cast (show (0 : ℝ) < mBlk K e by linarith)
          have hy_pos : (0 : ℝ) < ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) :=
            div_pos (by positivity) (mul_pos hj_pos hm_prod_pos)
          have hcp : Continuous (fun t : ℝ =>
              ((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
            have heq : (fun t : ℝ => ((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
                fun t : ℝ => Complex.exp (Complex.log ((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
              funext fun t => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') _
            rw [heq]; fun_prop
          exact (continuous_const.mul (hcp.div (by fun_prop) fun t h0 => (hden_pos t).ne' (norm_eq_zero.mpr h0))).intervalIntegrable _ _
        have hstep_pull : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            ((∏ e ∈ J, (sgnBlk K e * etaE (qBlk K k) e ω) : ℝ) : ℂ) *
              ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
                ((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
                  ((σ : ℂ) + (t : ℂ) * Complex.I)) =
            (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
              ((∏ e ∈ J, (sgnBlk K e * etaE (qBlk K k) e ω) : ℝ) : ℂ) *
                (((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
                  ((σ : ℂ) + (t : ℂ) * Complex.I)) := fun J _ => by
          rw [mul_left_comm, intervalIntegral.integral_const_mul]
        let gJ : Finset (BlkIdx K) → ℝ → ℂ := fun J t =>
          ((∏ e ∈ J, (sgnBlk K e * etaE (qBlk K k) e ω) : ℝ) : ℂ) *
            (((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
              ((σ : ℂ) + (t : ℂ) * Complex.I))
        have hsum_int : ∀ S : Finset (Finset (BlkIdx K)),
            (∀ J ∈ S, IntervalIntegrable (gJ J) volume (-T) T) →
            ∑ J ∈ S, ∫ t in (-T)..T, gJ J t = ∫ t in (-T)..T, ∑ J ∈ S, gJ J t := fun S hg => by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.sum_insert ha, ih (fun J hJ => hg J (Finset.mem_insert_of_mem hJ))]
            have hS_i : IntervalIntegrable (fun t => ∑ J ∈ S, gJ J t) volume (-T) T := by
              have hAux : ∀ T' : Finset (Finset (BlkIdx K)),
                  (∀ J ∈ T', IntervalIntegrable (gJ J) volume (-T) T) →
                  IntervalIntegrable (fun t => ∑ J ∈ T', gJ J t) volume (-T) T := fun T' hT' => by
                induction T' using Finset.induction_on with
                | empty => simp
                | @insert b U hb ih' =>
                  have heq : (fun t => ∑ J ∈ insert b U, gJ J t) = fun t => gJ b t + ∑ J ∈ U, gJ J t :=
                    funext fun t => Finset.sum_insert hb
                  rw [heq]; exact (hT' b (Finset.mem_insert_self b U)).add (ih' fun J hJ => hT' J (Finset.mem_insert_of_mem hJ))
              exact hAux S fun J hJ => hg J (Finset.mem_insert_of_mem hJ)
            rw [← intervalIntegral.integral_add (hg a (Finset.mem_insert_self a S)) hS_i]
            exact intervalIntegral.integral_congr fun t _ => (Finset.sum_insert ha).symm
        have hsum_pull := hsum_int ((Finset.univ : Finset (BlkIdx K)).powersetCard l) hint
        rw [Finset.sum_congr rfl hstep_pull, ← Finset.mul_sum, hsum_pull]
        refine congrArg (fun z : ℂ => (1 / (2 * (Real.pi : ℂ))) * z) (intervalIntegral.integral_congr fun t _ => ?_)
        dsimp only [E_l, l3E]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hm_pos : (0 : ℝ) < (J.prod (mBlk K) : ℕ) := by
          exact_mod_cast Finset.prod_pos fun e _ => by
            have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
        have ha_pos : (0 : ℝ) < ((n : ℝ) + 1 / 2) / (j : ℝ) := div_pos (by linarith [hn_pos]) hj_pos
        have hpow_sp : ((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
            ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
            ((J.prod (mBlk K) : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) := by
          rw [show ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) =
              (((n : ℝ) + 1 / 2) / (j : ℝ)) / ((J.prod (mBlk K) : ℕ) : ℝ) by ring,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos ha_pos hm_pos).ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne'),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by exact_mod_cast hm_pos.ne')),
            ← Complex.exp_add,
            ← Complex.ofReal_log (div_pos ha_pos hm_pos).le,
            Real.log_div ha_pos.ne' hm_pos.ne',
            Complex.ofReal_sub,
            ← Complex.ofReal_log ha_pos.le,
            show Complex.log ((J.prod (mBlk K) : ℕ) : ℂ) = ((Real.log ((J.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) by
              simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hm_pos.le).symm]
          congr 1; ring
        dsimp only [gJ]
        have hσe : -(((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = -((σ : ℂ) + (t : ℂ) * Complex.I) := by
          dsimp only [σ]
        rw [hσe, hpow_sp, Finset.prod_mul_distrib, Complex.ofReal_mul]; ring
      have hlhs_rew : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
            ∏ e ∈ J, etaE (qBlk K k) e ω =
          ∑ j ∈ Finset.Icc 1 J_max, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, (sgnBlk K e * etaE (qBlk K k) e ω)) *
            (if 1 < ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) then (1 : ℝ) else 0) := by
        calc _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                ∑ j ∈ Finset.Icc 1 J_max, (∏ e ∈ J, (sgnBlk K e * etaE (qBlk K k) e ω)) *
                  (if 1 < ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun J hJ => by
                rw [hfl_eq J hJ, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := Finset.sum_comm
      rw [hlhs_rew]; dsimp only [err_sum]
      rw [← Finset.sum_congr rfl hterm_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun J _ => by ring
    have herr_bd : (n : ℝ) ^ (-(1:ℝ)/100) * |err_sum| ≤ tIntBlk k l 0 / 4 := by
      have hsingle : ∀ j ∈ Finset.Icc 1 J_max, ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          |(if 1 < ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) then (1 : ℝ) else 0) -
           ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
              ((((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ)) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
                ((σ : ℂ) + (t : ℂ) * Complex.I)).re| ≤
          16 * (uCutBlk k) ^ 2 * N ^ (-(9 * (l : ℝ))) := fun j hj J hJ => by
        have hm_ge : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
            _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_hi : j ≤ J_max := (Finset.mem_Icc.mp hj).2
        set y : ℝ := ((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ))
        have hy_pos : 0 < y := div_pos (by positivity) (mul_pos (by exact_mod_cast hj1) (lt_of_lt_of_le (pow_pos hb.hN_pos l) hm_ge))
        have hlg := hlog_err n j (J.prod (mBlk K)) hn_lo hn_hi hj1 hj_hi hm_ge
        have hy1 : y ≠ 1 := fun h1 => by
          have hlog1 : Real.log (((n : ℝ) + 1 / 2) / ((j : ℝ) * (J.prod (mBlk K) : ℕ))) = 0 := by
            change Real.log y = 0; rw [h1, Real.log_one]
          rw [hlog1, abs_zero] at hlg
          have hu0 : 0 < uCutBlk k := lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)
          linarith [show 0 < 1 / (8 * uCutBlk k * N ^ l) from div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hu0) (pow_pos hb.hN_pos l))]
        have hp := perron_indicator_trunc hy_pos hy1 hσ_pos hT_pos
        have hre_le : |(if 1 < y then (1 : ℝ) else 0) -
            ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
              (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)).re| ≤
            y ^ σ / (Real.pi * T * |Real.log y|) := by
          have := Complex.abs_re_le_norm (((if 1 < y then (1 : ℝ) else 0 : ℝ) : ℂ) -
            (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
              (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I))
          simp only [Complex.sub_re, Complex.ofReal_re] at this; exact this.trans hp
        have hy_σ : y ^ σ ≤ 2 * uCutBlk k := by
          have h1 : y ≤ 2 * uCutBlk k := by
            dsimp only [y]; rw [div_le_iff₀ (mul_pos (by exact_mod_cast hj1) (lt_of_lt_of_le (pow_pos hb.hN_pos l) hm_ge))]
            calc (n : ℝ) + 1 / 2 ≤ 2 * uCutBlk k * N ^ l := by linarith [show (1:ℝ) ≤ uCutBlk k * N ^ l by exact one_le_mul_of_one_le_of_one_le (uCutBlk_ge1 k) (one_le_pow₀ hb.hN_ge1)]
              _ ≤ 2 * uCutBlk k * ((j : ℝ) * (J.prod (mBlk K) : ℕ)) :=
                  mul_le_mul_of_nonneg_left (hm_ge.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hj1))) (by linarith [uCutBlk_ge1 k])
          exact (Real.rpow_le_rpow hy_pos.le h1 hσ_pos.le).trans
            ((Real.rpow_le_rpow_of_exponent_le (by linarith [uCutBlk_ge1 k] : 1 ≤ 2 * uCutBlk k) (by dsimp only [σ]; norm_num : σ ≤ 1)).trans_eq (Real.rpow_one _))
        refine hre_le.trans ?_
        have hden_lb : N ^ (9 * (l : ℝ)) / (8 * uCutBlk k) ≤ Real.pi * T * |Real.log y| := by
          have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
          have hu0 : 0 < uCutBlk k := lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)
          calc N ^ (9 * (l : ℝ)) / (8 * uCutBlk k) = 1 * T * (1 / (8 * uCutBlk k * N ^ l)) := by
                dsimp only [T]; rw [← Real.rpow_natCast N (10 * l), ← Real.rpow_natCast N l]
                have hne : N ^ (l : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb.hN_pos _).ne'
                field_simp [hne, hu0.ne']
                rw [← Real.rpow_add hb.hN_pos]; congr 1; push_cast; ring
            _ ≤ Real.pi * T * |Real.log y| := mul_le_mul (mul_le_mul_of_nonneg_right hpi hT_pos.le) hlg (by positivity) (by positivity)
        calc y ^ σ / (Real.pi * T * |Real.log y|)
            ≤ (2 * uCutBlk k) / (N ^ (9 * (l : ℝ)) / (8 * uCutBlk k)) :=
              div_le_div₀ (by linarith [uCutBlk_ge1 k]) hy_σ
                (div_pos (Real.rpow_pos_of_pos hb.hN_pos _) (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)))) hden_lb
          _ = 16 * (uCutBlk k) ^ 2 * N ^ (-(9 * (l : ℝ))) := by
              rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hb.hN_pos.le]; ring
      have hcard_J : (((Finset.univ : Finset (BlkIdx K)).powersetCard l).card : ℝ) ≤ (25 * N) ^ l := by
        rw [Finset.card_powersetCard, Finset.card_univ]
        exact (by exact_mod_cast Nat.choose_le_pow (Fintype.card (BlkIdx K)) l : _ ≤ (Fintype.card (BlkIdx K) : ℝ) ^ l).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_idx l)
      have hsum_e : |err_sum| ≤ 16 * (uCutBlk k) ^ 3 * (25 : ℝ) ^ l * N ^ (-(8 * (l : ℝ))) := by
        dsimp only [err_sum]
        calc _ ≤ ∑ j ∈ Finset.Icc 1 J_max, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
                16 * (uCutBlk k) ^ 2 * N ^ (-(9 * (l : ℝ))) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => by
                  rw [abs_mul, Finset.abs_prod]
                  have hp : ∏ e ∈ J, |sgnBlk K e * etaE (qBlk K k) e ω| ≤ 1 := by
                    have hpt : ∀ e ∈ J, |sgnBlk K e * etaE (qBlk K k) e ω| ≤ 1 := fun e _ => by
                      rw [abs_mul, hbb.2.1 e, one_mul]
                      dsimp only [etaE]; cases ω e <;> simp [abs_le] <;> constructor <;> linarith [(hqb.hq01 e).1, (hqb.hq01 e).2]
                    clear hJ
                    induction J using Finset.induction_on with
                    | empty => simp
                    | @insert a S ha ih =>
                      rw [Finset.prod_insert ha]
                      exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                        (hpt a (Finset.mem_insert_self a S))).trans
                        (ih fun e he => hpt e (Finset.mem_insert_of_mem he))
                  exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (hsingle j hj J hJ)))
          _ = (J_max : ℝ) * (((Finset.univ : Finset (BlkIdx K)).powersetCard l).card : ℝ) *
                (16 * (uCutBlk k) ^ 2 * N ^ (-(9 * (l : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring
          _ ≤ uCutBlk k * (25 * N) ^ l * (16 * (uCutBlk k) ^ 2 * N ^ (-(9 * (l : ℝ)))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (Nat.floor_le (by linarith [uCutBlk_ge1 k])) hcard_J (Nat.cast_nonneg _) (by linarith [uCutBlk_ge1 k]))
                (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [uCutBlk_ge1 k]) 2)) (Real.rpow_nonneg hb.hN_pos.le _))
          _ = 16 * (uCutBlk k) ^ 3 * (25 : ℝ) ^ l * N ^ (-(8 * (l : ℝ))) := by
              rw [mul_pow, ← Real.rpow_natCast N l]
              have hnp : ∀ (x : ℝ), 0 < x → ∀ (m : ℝ), x ^ m * x ^ (-(9 * m)) = x ^ (-(8 * m)) := fun x hx m => by
                rw [← Real.rpow_add hx]; congr 1; ring
              have hre : ∀ (a b c d : ℝ), a * (b * c) * (16 * a ^ 2 * d) = 16 * a ^ 3 * b * (c * d) :=
                fun a b c d => by ring
              rw [hre (uCutBlk k) ((25 : ℝ) ^ l) (N ^ (l : ℝ)) (N ^ (-(9 * (l : ℝ)))), hnp N hb.hN_pos (l : ℝ)]
      have hn_le1 : (n : ℝ) ^ (-(1:ℝ)/100) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Finset.mem_Icc.mp hnI).1) (by norm_num)
      refine ((mul_le_of_le_one_left (abs_nonneg _) hn_le1).trans hsum_e).trans ?_
      have hN_l_big : 64 * (uCutBlk k) ^ 3 / etaScaleBlk k * (100 : ℝ) ^ l ≤ N ^ (8 * (l : ℝ)) := by
        have h100 : (100 : ℝ) ^ l ≤ N ^ (l : ℝ) := by
          rw [Real.rpow_natCast]
          exact pow_le_pow_left₀ (by norm_num) (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (100:ℝ) ≤ N) l
        have hc : 64 * (uCutBlk k) ^ 3 / etaScaleBlk k ≤ N := by
          have hL_ge' : 64 * (uCutBlk k) ^ 3 / etaScaleBlk k ≤ L := by
            refine le_trans ?_ hlog; unfold logThresholdBlk
            rw [div_eq_mul_inv, div_eq_mul_inv, show (etaScaleBlk k)⁻¹ = 1 / etaScaleBlk k by ring,
              show (etaScaleBlk k ^ 4)⁻¹ = (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow]]
            have he1 : 1 ≤ 1 / etaScaleBlk k := by
              unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
            have hu3 : (uCutBlk k) ^ 3 ≤ (uCutBlk k) ^ 4 := pow_le_pow_right₀ (uCutBlk_ge1 k) (by norm_num)
            have he4 : 1 / etaScaleBlk k ≤ (1 / etaScaleBlk k) ^ 4 := le_self_pow₀ he1 (by norm_num)
            have hkp : (1 : ℝ) ≤ kp ^ 52 := one_le_pow₀ hkp1
            have hstep1 : 64 * (uCutBlk k) ^ 3 * (1 / etaScaleBlk k) ≤
                (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * (1 / etaScaleBlk k) ^ 4 := by
              have hprod := mul_le_mul hu3 he4 (div_nonneg zero_le_one (etaScaleBlk_pos k).le) (pow_nonneg (by linarith [uCutBlk_ge1 k]) 4)
              have h64 : (64 : ℝ) * ((uCutBlk k) ^ 3 * (1 / etaScaleBlk k)) ≤
                  (10 : ℝ) ^ 50 * ((uCutBlk k) ^ 4 * (1 / etaScaleBlk k) ^ 4) :=
                mul_le_mul (by norm_num) hprod (mul_nonneg (pow_nonneg (by linarith [uCutBlk_ge1 k]) 3) (div_nonneg zero_le_one (etaScaleBlk_pos k).le)) (by norm_num)
              linarith
            have hstep2 : (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * (1 / etaScaleBlk k) ^ 4 ≤
                (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 := by
              have hnn : 0 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * (1 / etaScaleBlk k) ^ 4 :=
                mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 50) (pow_nonneg (by linarith [uCutBlk_ge1 k]) 4))
                  (pow_nonneg (div_nonneg zero_le_one (etaScaleBlk_pos k).le) 4)
              have hmul : (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * (1 / etaScaleBlk k) ^ 4 ≤
                  (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * (1 / etaScaleBlk k) ^ 4 * kp ^ 52 :=
                le_mul_of_one_le_right hnn hkp
              rw [mul_right_comm _ ((1 / etaScaleBlk k) ^ 4) (kp ^ 52)] at hmul
              exact hmul
            exact hstep1.trans hstep2
          linarith [Real.log_le_sub_one_of_pos hb.hN_pos]
        calc _ ≤ N * N ^ (l : ℝ) := mul_le_mul hc h100 (by positivity) hb.hN_pos.le
          _ = N ^ (1 + (l : ℝ)) := by
              rw [Real.rpow_add hb.hN_pos, Real.rpow_one]
          _ ≤ N ^ (8 * (l : ℝ)) := Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith [show (3:ℝ) ≤ l by exact_mod_cast hl3])
      unfold tIntBlk
      rw [Real.rpow_neg hb.hN_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hb.hN_pos _)]
      have he0 : 0 < etaScaleBlk k := etaScaleBlk_pos k
      calc 16 * (uCutBlk k) ^ 3 * (25 : ℝ) ^ l
          = etaScaleBlk k * (1 / 4 : ℝ) ^ l / 4 * (64 * (uCutBlk k) ^ 3 / etaScaleBlk k * (100 : ℝ) ^ l) := by
            rw [show (100 : ℝ) ^ l = (4 : ℝ) ^ l * (25 : ℝ) ^ l by rw [← mul_pow]; norm_num]
            have h4 : (1 / 4 : ℝ) ^ l * (4 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
            have hne : etaScaleBlk k ≠ 0 := he0.ne'
            have hcalc : etaScaleBlk k * (1 / 4 : ℝ) ^ l / 4 * (64 * (uCutBlk k) ^ 3 / etaScaleBlk k * ((4 : ℝ) ^ l * (25 : ℝ) ^ l)) =
                16 * (uCutBlk k) ^ 3 * (25 : ℝ) ^ l * ((1 / 4 : ℝ) ^ l * (4 : ℝ) ^ l) * (etaScaleBlk k / etaScaleBlk k) := by ring
            rw [hcalc, h4, div_self hne, mul_one, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hN_l_big (by positivity)
    have hint_bd : (n : ℝ) ^ (-(1:ℝ)/100) * |∑ j ∈ Finset.Icc 1 J_max,
          ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * E_l ω t /
              ((σ : ℂ) + (t : ℂ) * Complex.I)).re| ≤ uCutBlk k * I_l ω := by
      have hterm : ∀ j ∈ Finset.Icc 1 J_max,
          (n : ℝ) ^ (-(1:ℝ)/100) * |((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * E_l ω t /
              ((σ : ℂ) + (t : ℂ) * Complex.I)).re| ≤ I_l ω := fun j hj => by
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have h1 := Complex.abs_re_le_norm ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
            ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * E_l ω t /
              ((σ : ℂ) + (t : ℂ) * Complex.I))
        rw [norm_mul, show ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) by simp] at h1
        have h2 : ‖∫ t in (-T)..T, ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * E_l ω t /
              ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (((n : ℝ) + 1 / 2) / (j : ℝ)) ^ σ * I_l ω := by
          refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
          have hcp_c : Continuous (fun t : ℝ => ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
            have heq : (fun t : ℝ => ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
                fun t : ℝ => Complex.exp (Complex.log ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
              funext fun t => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos (by linarith [hn_pos]) hj_pos).ne') _
            rw [heq]; fun_prop
          dsimp only [I_l]; rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith)
            ((((hcp_c.mul (hE_cont ω)).div (by fun_prop) fun t h0 => (hden_pos t).ne' (norm_eq_zero.mpr h0)).norm).intervalIntegrable _ _)
            ((continuous_const.mul ((hE_cont ω).norm.div hden_cont fun t => (hden_pos t).ne')).intervalIntegrable _ _)
            fun t _ => ?_
          rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (by positivity) hj_pos)]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, mul_div_assoc]
          exact le_rfl
        have hrat : (n : ℝ) ^ (-(1:ℝ)/100) * (1 / (2 * Real.pi)) * (((n : ℝ) + 1 / 2) / (j : ℝ)) ^ σ ≤ 1 := by
          have hle1 : ((n : ℝ) + 1 / 2) / (j : ℝ) ≤ 2 * (n : ℝ) := by
            have : (n : ℝ) + 1 / 2 ≤ 2 * (n : ℝ) := by linarith [show (1:ℝ) ≤ n by exact_mod_cast (Finset.mem_Icc.mp hnI).1]
            exact (div_le_self (by positivity) hj1).trans this
          have hpw : (n : ℝ) ^ (-(1:ℝ)/100) * (2 * (n : ℝ)) ^ σ ≤ 2 := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le, show (σ : ℝ) = 1 / 100 from rfl,
              mul_left_comm, ← Real.rpow_add hn_pos]; norm_num
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/100 ≤ 1)).trans_eq (Real.rpow_one 2)
          have h12 : (1 / (2 * Real.pi)) * 2 ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith [Real.pi_gt_three]
          calc _ ≤ (n : ℝ) ^ (-(1:ℝ)/100) * (1 / (2 * Real.pi)) * (2 * (n : ℝ)) ^ σ := by gcongr
            _ = (1 / (2 * Real.pi)) * ((n : ℝ) ^ (-(1:ℝ)/100) * (2 * (n : ℝ)) ^ σ) := by ring
            _ ≤ (1 / (2 * Real.pi)) * 2 := by gcongr
            _ ≤ 1 := h12
        calc _ ≤ (n : ℝ) ^ (-(1:ℝ)/100) * (1 / (2 * Real.pi) * ((((n : ℝ) + 1 / 2) / (j : ℝ)) ^ σ * I_l ω)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
          _ = ((n : ℝ) ^ (-(1:ℝ)/100) * (1 / (2 * Real.pi)) * (((n : ℝ) + 1 / 2) / (j : ℝ)) ^ σ) * I_l ω := by ring
          _ ≤ 1 * I_l ω := mul_le_mul_of_nonneg_right hrat (hI_nn ω)
          _ = I_l ω := one_mul _
      calc _ ≤ (n : ℝ) ^ (-(1:ℝ)/100) * ∑ j ∈ Finset.Icc 1 J_max,
              |((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
                ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * E_l ω t /
                  ((σ : ℂ) + (t : ℂ) * Complex.I)).re| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ j ∈ Finset.Icc 1 J_max, (n : ℝ) ^ (-(1:ℝ)/100) * _ := Finset.mul_sum _ _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 J_max, I_l ω := Finset.sum_le_sum hterm
        _ = (J_max : ℝ) * I_l ω := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ uCutBlk k * I_l ω := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith [uCutBlk_ge1 k])) (hI_nn ω)
    rw [hmain_eq] at hbig
    have htri := mul_le_mul_of_nonneg_left
      (abs_add_le err_sum (∑ j ∈ Finset.Icc 1 J_max,
        ((1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T,
          ((((n : ℝ) + 1 / 2) / (j : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) * E_l ω t /
            ((σ : ℂ) + (t : ℂ) * Complex.I)).re))
      (Real.rpow_nonneg hn_pos.le (-(1:ℝ)/100))
    rw [mul_add] at htri
    have hu0 : 0 < uCutBlk k := lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)
    rw [div_le_iff₀ (by linarith : 0 < 4 * uCutBlk k)]
    linarith [hbig, htri, herr_bd, hint_bd]
  have hmk : probE (qBlk K k) (fun ω =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0) ≤
      probE (qBlk K k) I_l / (tIntBlk k l 0 / (4 * uCutBlk k)) :=
    (probE_mono hqb.hq01 fun ω => by
      by_cases h1 : ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
      · rw [ite_eq_left h1, ite_eq_left (hperron_pull ω h1)]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num).trans (probE_markov hqb.hq01 hI_nn (t := tIntBlk k l 0 / (4 * uCutBlk k))
      (by unfold tIntBlk; have := etaScaleBlk_pos k; have := uCutBlk_ge1 k; positivity))
  refine (hmk.trans (div_le_div_of_nonneg_right hEI_bd (by unfold tIntBlk; have := etaScaleBlk_pos k; have := uCutBlk_ge1 k; positivity))).trans ?_
  have hsqrtL : 10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 / (etaScaleBlk k) ^ 2 ≤ Real.sqrt L := by
    refine (Real.sqrt_sq (by have := etaScaleBlk_pos k; have := uCutBlk_ge1 k; positivity)).symm.le.trans (Real.sqrt_le_sqrt ?_)
    have heq : (10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 / (etaScaleBlk k) ^ 2) ^ 2 = logThresholdBlk k := by
      unfold logThresholdBlk; ring
    rw [heq]; exact hlog
  have h4l : (4 : ℝ) ^ l ≤ uCutBlk k / u1Blk k := by
    have h1 : (4 : ℝ) ^ l ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 16) l).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hu1_pos : 0 < u1Blk k := lt_of_lt_of_le zero_lt_one (u1Blk_ge1 k)
    have hfac1 : 1 ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k := by
      have he1 : 1 ≤ 1 / etaScaleBlk k := by
        unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
      calc (1 : ℝ) ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k * (1 / etaScaleBlk k) :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (u1Blk_ge1 k)) he1
        _ = _ := by ring
    have huc_ge : (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k ≤ uCutBlk k := by
      rw [uCutBlk_eq]; exact le_self_pow₀ hfac1 (by norm_num)
    have huc_ge' : (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k ≤ uCutBlk k := by
      have he_le1 : etaScaleBlk k ≤ 1 := by
        unfold etaScaleBlk; rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
      exact (le_div_self (by positivity) (etaScaleBlk_pos k) he_le1).trans huc_ge
    rw [le_div_iff₀ hu1_pos]; exact (mul_le_mul_of_nonneg_right h1 hu1_pos.le).trans huc_ge'
  unfold tIntBlk
  have he0 : 0 < etaScaleBlk k := etaScaleBlk_pos k
  have hu0 : 0 < uCutBlk k := lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)
  have hu1_0 : 0 < u1Blk k := lt_of_lt_of_le zero_lt_one (u1Blk_ge1 k)
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith [hb.hlogN])
  have hrew_lhs : (25 * u1Blk k / Real.sqrt L) / (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + 0) / (4 * uCutBlk k)) =
      100 * uCutBlk k * u1Blk k * (4 : ℝ) ^ l / (etaScaleBlk k * Real.sqrt L) := by
    rw [Nat.add_zero]
    have h4 : (1 / 4 : ℝ) ^ l * (4 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
    calc 25 * u1Blk k * (4 * uCutBlk k) * (etaScaleBlk k * Real.sqrt L)
        = (100 * uCutBlk k * u1Blk k * (etaScaleBlk k * Real.sqrt L)) * 1 := by ring
      _ = (100 * uCutBlk k * u1Blk k * (etaScaleBlk k * Real.sqrt L)) * ((1 / 4 : ℝ) ^ l * (4 : ℝ) ^ l) := by rw [h4]
      _ = 100 * uCutBlk k * u1Blk k * (4 : ℝ) ^ l * (Real.sqrt L * (etaScaleBlk k * (1 / 4 : ℝ) ^ l)) := by ring
  rw [hrew_lhs, div_le_div_iff₀ (by positivity) (by unfold C2Blk; positivity)]
  have hprod_u : u1Blk k * (4 : ℝ) ^ l ≤ uCutBlk k := by
    have := (le_div_iff₀ hu1_0).mp h4l; linarith
  have hC2 : ((C2Blk * (k + 1) : ℕ) : ℝ) = (10 : ℝ) ^ 8 * kp := by
    unfold C2Blk; dsimp only [kp]; push_cast; ring
  rw [hC2]
  have hmul_L := mul_le_mul_of_nonneg_left hsqrtL he0.le
  have hcancel : etaScaleBlk k * (10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 / (etaScaleBlk k) ^ 2) =
      10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 / etaScaleBlk k := by field_simp [he0.ne']
  rw [hcancel] at hmul_L
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  calc 100 * uCutBlk k * u1Blk k * (4 : ℝ) ^ l * (1000 * ((10 : ℝ) ^ 8 * kp))
      = 10 ^ 13 * (uCutBlk k * (u1Blk k * (4 : ℝ) ^ l)) * kp * 1 := by ring
    _ ≤ 10 ^ 25 * (uCutBlk k * uCutBlk k) * kp ^ 26 * (1 / etaScaleBlk k) := by
        have hkp26 : kp ≤ kp ^ 26 := le_self_pow₀ hkp1 (by norm_num)
        have h1 : (10 : ℝ) ^ 13 * (uCutBlk k * (u1Blk k * (4 : ℝ) ^ l)) ≤
            (10 : ℝ) ^ 25 * (uCutBlk k * uCutBlk k) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hprod_u hu0.le)
            (mul_nonneg hu0.le (mul_nonneg hu1_0.le (pow_nonneg (by norm_num) l))) (by norm_num)
        have h2 : (10 : ℝ) ^ 13 * (uCutBlk k * (u1Blk k * (4 : ℝ) ^ l)) * kp ≤
            (10 : ℝ) ^ 25 * (uCutBlk k * uCutBlk k) * kp ^ 26 :=
          mul_le_mul h1 hkp26 (by linarith) (mul_nonneg (by norm_num) (mul_nonneg hu0.le hu0.le))
        exact mul_le_mul h2 he1 zero_le_one
          (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hu0.le hu0.le)) (pow_nonneg (by linarith) 26))
    _ = 10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 / etaScaleBlk k := by ring
    _ ≤ etaScaleBlk k * Real.sqrt L := hmul_L
    _ = 1 * (etaScaleBlk k * Real.sqrt L) := (one_mul _).symm

end BH04
end