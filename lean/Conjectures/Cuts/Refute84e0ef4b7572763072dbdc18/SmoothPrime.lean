import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Basic

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

lemma log_two_add_mul_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (2 + a + b) ≤ Real.log (2 + a) + Real.log (2 + b) := by
  have h1 : 2 + a + b ≤ (2 + a) * (2 + b) := by nlinarith
  calc Real.log (2 + a + b) ≤ Real.log ((2 + a) * (2 + b)) :=
        Real.log_le_log (by linarith) h1
    _ = Real.log (2 + a) + Real.log (2 + b) := Real.log_mul (by linarith) (by linarith)

lemma log_one_add_le_two_sqrt {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ 2 * Real.sqrt u := by
  have h1 : 1 + u ≤ (1 + Real.sqrt u) ^ 2 := by nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg u]
  calc Real.log (1 + u) ≤ Real.log ((1 + Real.sqrt u) ^ 2) := Real.log_le_log (by linarith) h1
    _ = 2 * Real.log (1 + Real.sqrt u) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * Real.sqrt u := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt u by positivity)]

lemma log_two_add_le_log_add_sqrt {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    Real.log (2 + x) ≤ Real.log (2 + a⁻¹) + 2 * Real.sqrt (a * x) := by
  have h1 : 2 + x ≤ (2 + a⁻¹) * (1 + a * x) := by
    have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    have : (2 + a⁻¹) * (1 + a * x) = 2 + a⁻¹ + 2 * a * x + x := by
      calc (2 + a⁻¹) * (1 + a * x) = 2 + a⁻¹ + 2 * a * x + (a⁻¹ * a) * x := by ring
        _ = 2 + a⁻¹ + 2 * a * x + x := by rw [hinv, one_mul]
    linarith [inv_pos.mpr ha, mul_nonneg ha.le hx]
  calc Real.log (2 + x) ≤ Real.log ((2 + a⁻¹) * (1 + a * x)) :=
        Real.log_le_log (by linarith) h1
    _ = Real.log (2 + a⁻¹) + Real.log (1 + a * x) := Real.log_mul (by positivity) (by positivity)
    _ ≤ Real.log (2 + a⁻¹) + 2 * Real.sqrt (a * x) := by linarith [log_one_add_le_two_sqrt (mul_nonneg ha.le hx)]

lemma log_add_le_log_add_sqrt {K a x : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (hx : 0 ≤ x) :
    Real.log (K + x) ≤ Real.log (K + a⁻¹) + 2 * Real.sqrt (a * x) := by
  have h1 : K + x ≤ (K + a⁻¹) * (1 + a * x) := by
    have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    have : (K + a⁻¹) * (1 + a * x) = K + a⁻¹ + K * a * x + x := by
      calc (K + a⁻¹) * (1 + a * x) = K + a⁻¹ + K * a * x + (a⁻¹ * a) * x := by ring
        _ = K + a⁻¹ + K * a * x + x := by rw [hinv, one_mul]
    have hKa : 0 ≤ K * a * x := by positivity
    linarith [inv_pos.mpr ha]
  calc Real.log (K + x) ≤ Real.log ((K + a⁻¹) * (1 + a * x)) :=
        Real.log_le_log (by linarith) h1
    _ = Real.log (K + a⁻¹) + Real.log (1 + a * x) := Real.log_mul (by positivity) (by positivity)
    _ ≤ Real.log (K + a⁻¹) + 2 * Real.sqrt (a * x) := by linarith [log_one_add_le_two_sqrt (mul_nonneg ha.le hx)]

lemma smooth_interval_bound {L U : ℝ} (hL : 1 ≤ L) (hU : U = 2 * L) (u : ℂ) :
    ‖if u = 1 then ((Real.log 2 : ℝ) : ℂ)
     else ((U : ℂ) ^ (1 - u) - (L : ℂ) ^ (1 - u)) / (1 - u)‖ ≤
    8 * max (L ^ (1 - u.re)) (U ^ (1 - u.re)) / (1 + |u.im|) := by
  have hU_pos : 0 < U := by linarith
  have hL_pos : 0 < L := by linarith
  set M := max (L ^ (1 - u.re)) (U ^ (1 - u.re))
  have hM_nn : 0 ≤ M := le_trans (Real.rpow_nonneg hL_pos.le _) (le_max_left _ _)
  by_cases him : 1 ≤ |u.im|
  · have hne : u ≠ 1 := fun h => by subst h; simp at him; linarith
    rw [if_neg hne, norm_div]
    have hnum : ‖(U : ℂ) ^ (1 - u) - (L : ℂ) ^ (1 - u)‖ ≤ 2 * M := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hU_pos, Complex.norm_cpow_eq_rpow_re_of_pos hL_pos]
      have hre : (1 - u).re = 1 - u.re := by simp
      rw [hre]
      linarith [le_max_left (L ^ (1 - u.re)) (U ^ (1 - u.re)),
        le_max_right (L ^ (1 - u.re)) (U ^ (1 - u.re))]
    have hden : (1 + |u.im|) / 2 ≤ ‖1 - u‖ := by
      have : |u.im| ≤ ‖1 - u‖ := by
        simpa [abs_neg] using Complex.abs_im_le_norm (1 - u)
      linarith
    calc ‖(U : ℂ) ^ (1 - u) - (L : ℂ) ^ (1 - u)‖ / ‖1 - u‖
        ≤ (2 * M) / ((1 + |u.im|) / 2) :=
          div_le_div₀ (by linarith) hnum (by positivity) hden
      _ = 4 * M / (1 + |u.im|) := by field_simp; ring
      _ ≤ 8 * M / (1 + |u.im|) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · push_neg at him
    have hval : ‖if u = 1 then ((Real.log 2 : ℝ) : ℂ)
        else ((U : ℂ) ^ (1 - u) - (L : ℂ) ^ (1 - u)) / (1 - u)‖ ≤ Real.log 2 * M := by
      by_cases h1 : u = 1
      · rw [if_pos h1, Complex.norm_real, Real.norm_of_nonneg (Real.log_pos (by norm_num)).le]
        subst h1; simp only [M, Complex.one_re, sub_self, Real.rpow_zero, max_self, mul_one, le_refl]
      · rw [if_neg h1]
        have hftc : ∫ t in (Real.log L)..(Real.log U), Complex.exp ((1 - u) * (t : ℂ)) =
            ((U : ℂ) ^ (1 - u) - (L : ℂ) ^ (1 - u)) / (1 - u) := by
          have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
          have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.log L) (b := Real.log U)
            (f := fun t : ℝ => Complex.exp ((1 - u) * (t : ℂ)) / (1 - u))
            (f' := fun t : ℝ => Complex.exp ((1 - u) * (t : ℂ)))
            (fun t _ => by
              have hl : HasDerivAt (fun v : ℝ => (1 - u) * (v : ℂ)) (1 - u) t := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (1 - u)
              exact (hl.cexp.div_const (1 - u)).congr_deriv (by field_simp))
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          rw [hd, ← sub_div]; congr 1
          have hU_e : (U : ℂ) ^ (1 - u) = Complex.exp ((1 - u) * ((Real.log U : ℝ) : ℂ)) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hU_pos.ne'),
              ← Complex.ofReal_log hU_pos.le, mul_comm]
          have hL_e : (L : ℂ) ^ (1 - u) = Complex.exp ((1 - u) * ((Real.log L : ℝ) : ℂ)) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hL_pos.ne'),
              ← Complex.ofReal_log hL_pos.le, mul_comm]
          rw [hU_e, hL_e]
        rw [← hftc]
        have hle_lu : Real.log L ≤ Real.log U := Real.log_le_log hL_pos (by linarith)
        calc ‖∫ t in (Real.log L)..(Real.log U), Complex.exp ((1 - u) * (t : ℂ))‖
            ≤ M * |Real.log U - Real.log L| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
              rw [Set.uIoc_of_le hle_lu] at ht
              rw [Complex.norm_exp, show ((1 - u) * (t : ℂ)).re = (1 - u.re) * t by simp]
              by_cases hsgn : 0 ≤ 1 - u.re
              · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hsgn)
                have hU_r : Real.exp ((1 - u.re) * Real.log U) = U ^ (1 - u.re) := by
                  rw [mul_comm, Real.exp_mul, Real.exp_log hU_pos]
                rw [hU_r] at this
                exact this.trans (le_max_right _ _)
              · push Not at hsgn
                have := Real.exp_le_exp.mpr (by nlinarith [ht.1] : (1 - u.re) * t ≤ (1 - u.re) * Real.log L)
                have hL_r : Real.exp ((1 - u.re) * Real.log L) = L ^ (1 - u.re) := by
                  rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos]
                rw [hL_r] at this
                exact this.trans (le_max_left _ _)
          _ = Real.log 2 * M := by
              rw [abs_of_nonneg (sub_nonneg.mpr hle_lu), hU, Real.log_mul (by norm_num) hL_pos.ne']
              ring
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc _ ≤ Real.log 2 * M := hval
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hlog2 hM_nn
      _ ≤ 8 * M / (1 + |u.im|) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith

lemma logDeriv_zeta_eq {w : ℂ} (hw1 : w ≠ 1) (hZw : Z w ≠ 0) :
    -(deriv riemannZeta w / riemannZeta w) = -(deriv Z w / Z w) + 1 / (w - 1) := by
  have hZeq : Z =ᶠ[𝓝 w] fun u => (u - 1) * riemannZeta u := by
    filter_upwards [eventually_ne_nhds hw1] with u hu; simp [Z, hu]
  have hζne : riemannZeta w ≠ 0 := fun h0 => hZw (by simp [Z, hw1, h0])
  have hZ_val : Z w = (w - 1) * riemannZeta w := by simp [Z, hw1]
  have hd_ζ : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw1
  have hd_Z : deriv Z w = riemannZeta w + (w - 1) * deriv riemannZeta w := by
    rw [hZeq.deriv_eq]
    have h := (((hasDerivAt_id w).sub_const 1).mul hd_ζ.hasDerivAt).deriv
    change deriv (fun u => (u - 1) * riemannZeta u) w = _ at h
    simpa using h
  have hw_sub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  rw [hd_Z, hZ_val]
  field_simp; ring

lemma integrable_and_bound_rpow_tail {p c : ℝ} (hp : p < -1) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ p) (Set.Ioi c) ∧
    ∫ x in Set.Ioi c, x ^ p = -(c ^ (p + 1)) / (p + 1) :=
  ⟨integrableOn_Ioi_rpow_of_lt hp hc, integral_Ioi_rpow_of_lt hp hc⟩

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi 0, f x := by
  have hsplit : ∫ x : ℝ, f x = (∫ x in Set.Iic 0, f x) + (∫ x in Set.Ioi 0, f x) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ x in Set.Iic 0, f x = ∫ x in Set.Ioi 0, f x := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm,
      ← integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_neg_eq_self ((Set.Iio (0 : ℝ)).indicator f) volume]
    have heq : (fun x : ℝ => (Set.Iio (0 : ℝ)).indicator f (-x)) =
        (Set.Ioi (0 : ℝ)).indicator f := by
      ext x; by_cases hx : 0 < x
      · simp [Set.indicator, hx, show -x < 0 by linarith, heven x]
      · simp [Set.indicator, hx, show ¬(-x < 0) by linarith]
    rw [heq, integral_indicator measurableSet_Ioi]
  linarith

private lemma integrableOn_one_add_rpow {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ p) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ p = -(1 / (p + 1)) := by
  have h1 : Integrable ((Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ p)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hp one_pos)
  have heq : (fun x : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ p) (1 + x)) =
      (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => (1 + x) ^ p) := by
    ext x; by_cases hx : 0 < x
    · simp [Set.indicator, hx, show 1 < 1 + x by linarith]
    · simp [Set.indicator, hx, show ¬(1 < 1 + x) by linarith]
  have h2 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => (1 + x) ^ p)) := by
    rw [← heq]; exact h1.comp_add_left 1
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp h2, ?_⟩
  rw [← integral_indicator measurableSet_Ioi, ← heq,
    integral_add_left_eq_self ((Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ p)) 1,
    integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt hp one_pos]
  simp [div_eq_mul_inv]

private lemma integral_inv_one_add_Ioc {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Ioc (0 : ℝ) b, (1 + x)⁻¹ = Real.log (1 + b) := by
  rw [← intervalIntegral.integral_of_le hb]
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Real.log (1 + x)) (f' := fun x : ℝ => (1 + x)⁻¹)
    (fun x hx => by
      rw [Set.uIcc_of_le hb] at hx
      exact (((hasDerivAt_id x).const_add 1).log (by change (1 : ℝ) + x ≠ 0; linarith [hx.1])).congr_deriv
        (by simp [one_div]))
    (ContinuousOn.intervalIntegrable fun x hx => by
      rw [Set.uIcc_of_le hb] at hx
      exact ((continuousAt_const.add continuousAt_id).inv₀ (by change (1 : ℝ) + x ≠ 0; linarith [hx.1])).continuousWithinAt)
  simpa using hd

private lemma cont_log_two_add_abs : Continuous (fun x : ℝ => Real.log (2 + |x|)) :=
  Continuous.log (continuous_const.add continuous_abs) fun x => by linarith [abs_nonneg x]

private lemma cont_log_add_abs {K : ℝ} (hK : 0 < K) : Continuous (fun x : ℝ => Real.log (K + |x|)) :=
  Continuous.log (continuous_const.add continuous_abs) fun x => by linarith [abs_nonneg x]

lemma int_decay_a {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4) (t : ℝ) :
    Integrable (fun v : ℝ => Real.log (2 + |v|) / ((1 + |v - t|) * (1 + Δ * |v - t|) ^ 2)) ∧
    ∫ v : ℝ, Real.log (2 + |v|) / ((1 + |v - t|) * (1 + Δ * |v - t|) ^ 2) ≤
      16 * Real.log (2 + Δ⁻¹) * (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) := by
  have hlog_ge : (1 : ℝ) ≤ Real.log (2 + Δ⁻¹) := by
    have h6 : (6 : ℝ) ≤ 2 + Δ⁻¹ := by
      have : (4 : ℝ) ≤ Δ⁻¹ := (le_inv_comm₀ (by norm_num) hΔ0).mpr (by linarith)
      linarith
    have h2 : (1 : ℝ) ≤ Real.log 6 := by
      have he : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 6 := Real.log_le_log (Real.exp_pos 1) he
    exact h2.trans (Real.log_le_log (by norm_num) h6)
  have hlog_t : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hlog_sum_nn : 0 ≤ Real.log (2 + |t|) + Real.log (2 + Δ⁻¹) := by linarith
  let g : ℝ → ℝ := fun x =>
    (Real.log (2 + |t|) + Real.log (2 + |x|)) / ((1 + |x|) * (1 + Δ * |x|) ^ 2)
  have hg_cont : Continuous g :=
    (continuous_const.add cont_log_two_add_abs).div
      ((continuous_const.add continuous_abs).mul ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2))
      fun x => mul_ne_zero (by linarith [abs_nonneg x])
        (pow_ne_zero 2 (by nlinarith [abs_nonneg x, hΔ0]))
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => by simp [g]
  have hI1 : IntegrableOn (fun x : ℝ =>
      (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) / (1 + x)) (Set.Icc 0 Δ⁻¹) :=
    (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
      (fun x hx => by change (1 : ℝ) + x ≠ 0; linarith [hx.1])).integrableOn_Icc
  have hI2 : IntegrableOn (fun x : ℝ =>
      Δ⁻¹ ^ 2 * ((Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * x ^ (-(3 : ℝ)) +
        2 * Δ ^ ((1:ℝ)/2) * x ^ (-(5 : ℝ) / 2))) (Set.Ioi Δ⁻¹) :=
    (((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1) (inv_pos.mpr hΔ0)).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/2 < -1) (inv_pos.mpr hΔ0)).const_mul _)).const_mul _
  have hg_I1 : IntegrableOn g (Set.Icc 0 Δ⁻¹) := by
    refine hI1.mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hnn : 0 ≤ g x := div_nonneg (add_nonneg (by linarith) (Real.log_nonneg (by linarith [abs_nonneg x])))
      (by positivity)
    rw [Real.norm_of_nonneg hnn]
    dsimp only [g]; rw [abs_of_nonneg hx.1]
    have hsq : (1 : ℝ) ≤ (1 + Δ * x) ^ 2 := by nlinarith [mul_nonneg hΔ0.le hx.1]
    have hlog : Real.log (2 + x) ≤ Real.log (2 + Δ⁻¹) :=
      Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
    exact div_le_div₀ (by linarith) (by linarith) (by linarith [hx.1]) (by nlinarith [hx.1])
  have hg_I2 : IntegrableOn g (Set.Ioi Δ⁻¹) := by
    refine hI2.mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxp : 0 < x := lt_trans (inv_pos.mpr hΔ0) hx
    have hnn : 0 ≤ g x := div_nonneg (add_nonneg (by linarith) (Real.log_nonneg (by linarith [abs_nonneg x])))
      (by positivity)
    rw [Real.norm_of_nonneg hnn]
    dsimp only [g]; rw [abs_of_pos hxp]
    have hden : Δ ^ 2 * x ^ 3 ≤ (1 + x) * (1 + Δ * x) ^ 2 := by
      nlinarith [mul_nonneg hΔ0.le hxp.le]
    have hnum := log_two_add_le_log_add_sqrt hΔ0 hxp.le
    calc (Real.log (2 + |t|) + Real.log (2 + x)) / ((1 + x) * (1 + Δ * x) ^ 2)
        ≤ (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹) + 2 * Real.sqrt (Δ * x)) / (Δ ^ 2 * x ^ 3) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hden
      _ = Δ⁻¹ ^ 2 * ((Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * x ^ (-(3 : ℝ)) +
            2 * Δ ^ ((1:ℝ)/2) * x ^ (-(5 : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow, Real.mul_rpow hΔ0.le hxp.le]
          have h3 : x ^ (-(3 : ℝ)) = (x ^ 3)⁻¹ := by rw [Real.rpow_neg hxp.le]; norm_cast
          have h5 : x ^ (-(5 : ℝ) / 2) = x ^ ((1:ℝ)/2) / x ^ 3 := by
            rw [show (-(5:ℝ)/2 : ℝ) = (1:ℝ)/2 - 3 by ring, Real.rpow_sub hxp]; norm_cast
          rw [h3, h5, inv_pow]; field_simp
  have hg_pos : IntegrableOn g (Set.Ici 0) := by
    rw [show Set.Ici (0 : ℝ) = Set.Icc 0 Δ⁻¹ ∪ Set.Ioi Δ⁻¹ by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor <;> intro h
      · by_cases hx : x ≤ Δ⁻¹ <;> [exact Or.inl ⟨h, hx⟩; exact Or.inr (by linarith)]
      · rcases h with h | h <;> linarith [inv_pos.mpr hΔ0]]
    exact hg_I1.union hg_I2
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ici 0 by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]; exact le_total x 0]
    refine IntegrableOn.union ?_ hg_pos
    simpa [Set.preimage, hg_even] using hg_pos.comp_neg
  have hf_cont : Continuous (fun v : ℝ => Real.log (2 + |v|) / ((1 + |v - t|) * (1 + Δ * |v - t|) ^ 2)) :=
    cont_log_two_add_abs.div
      ((continuous_const.add (continuous_id.sub continuous_const).abs).mul
        ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 2))
      fun v => mul_ne_zero (by linarith [abs_nonneg (v - t)])
        (pow_ne_zero 2 (by nlinarith [abs_nonneg (v - t), hΔ0]))
  have hf_int : Integrable (fun v : ℝ => Real.log (2 + |v|) / ((1 + |v - t|) * (1 + Δ * |v - t|) ^ 2)) := by
    have hshift : Integrable (fun v : ℝ => g (v - t)) := hg_int.comp_sub_right t
    refine hshift.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    have hnn : 0 ≤ Real.log (2 + |v|) / ((1 + |v - t|) * (1 + Δ * |v - t|) ^ 2) :=
      div_nonneg (Real.log_nonneg (by linarith [abs_nonneg v])) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    dsimp only [g]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have htri : |v| ≤ |t| + |v - t| := by
      have := abs_add_le t (v - t); simp only [add_sub_cancel] at this; exact this
    exact (Real.log_le_log (by linarith [abs_nonneg v]) (by linarith)).trans
      (log_two_add_mul_bound (abs_nonneg t) (abs_nonneg (v - t)))
  refine ⟨hf_int, ?_⟩
  have hle_g : ∫ v : ℝ, Real.log (2 + |v|) / ((1 + |v - t|) * (1 + Δ * |v - t|) ^ 2) ≤ ∫ x : ℝ, g x := by
    calc _ ≤ ∫ v : ℝ, g (v - t) := integral_mono hf_int (hg_int.comp_sub_right t) fun v => by
          dsimp only [g]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          have htri : |v| ≤ |t| + |v - t| := by
            have := abs_add_le t (v - t); simp only [add_sub_cancel] at this; exact this
          exact (Real.log_le_log (by linarith [abs_nonneg v]) (by linarith)).trans
            (log_two_add_mul_bound (abs_nonneg t) (abs_nonneg (v - t)))
      _ = ∫ x : ℝ, g x := integral_sub_right_eq_self g t
  have h_even_int : ∫ x : ℝ, g x = 2 * ∫ x in Set.Ioi 0, g x :=
    integral_even_eq_two_mul_Ioi hg_int hg_even
  have hsplit_pos : ∫ x in Set.Ioi 0, g x = (∫ x in Set.Ioc 0 Δ⁻¹, g x) + (∫ x in Set.Ioi Δ⁻¹, g x) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_I1.mono_set Set.Ioc_subset_Icc_self) hg_I2, Set.Ioc_union_Ioi_eq_Ioi (inv_pos.mpr hΔ0).le]
  have hbd1 : ∫ x in Set.Ioc 0 Δ⁻¹, g x ≤ (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * Real.log (2 + Δ⁻¹) := by
    calc ∫ x in Set.Ioc 0 Δ⁻¹, g x
        ≤ ∫ x in Set.Ioc 0 Δ⁻¹, (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) / (1 + x) := by
          refine setIntegral_mono_on (hg_I1.mono_set Set.Ioc_subset_Icc_self)
            (hI1.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun x hx => ?_
          dsimp only [g]; rw [abs_of_pos hx.1]
          have hsq : (1 : ℝ) ≤ (1 + Δ * x) ^ 2 := by nlinarith [mul_nonneg hΔ0.le hx.1.le]
          have hlog : Real.log (2 + x) ≤ Real.log (2 + Δ⁻¹) :=
            Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
          exact div_le_div₀ (by linarith) (by linarith) (by linarith [hx.1]) (by nlinarith [hx.1])
      _ = (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * ∫ x in Set.Ioc (0 : ℝ) Δ⁻¹, (1 + x)⁻¹ := by
          simp_rw [div_eq_mul_inv]; exact integral_const_mul _ _
      _ = (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * Real.log (1 + Δ⁻¹) := by
          rw [integral_inv_one_add_Ioc (inv_pos.mpr hΔ0).le]
      _ ≤ (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * Real.log (2 + Δ⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hlog_sum_nn
  have hbd2 : ∫ x in Set.Ioi Δ⁻¹, g x ≤ 2 * (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) := by
    calc ∫ x in Set.Ioi Δ⁻¹, g x
        ≤ ∫ x in Set.Ioi Δ⁻¹, Δ⁻¹ ^ 2 * ((Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * x ^ (-(3 : ℝ)) +
            2 * Δ ^ ((1:ℝ)/2) * x ^ (-(5 : ℝ) / 2)) := by
          refine setIntegral_mono_on hg_I2 hI2 measurableSet_Ioi fun x hx => ?_
          have hxp : 0 < x := lt_trans (inv_pos.mpr hΔ0) hx
          dsimp only [g]; rw [abs_of_pos hxp]
          have hden : Δ ^ 2 * x ^ 3 ≤ (1 + x) * (1 + Δ * x) ^ 2 := by
            nlinarith [mul_nonneg hΔ0.le hxp.le]
          have hnum := log_two_add_le_log_add_sqrt hΔ0 hxp.le
          calc (Real.log (2 + |t|) + Real.log (2 + x)) / ((1 + x) * (1 + Δ * x) ^ 2)
              ≤ (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹) + 2 * Real.sqrt (Δ * x)) / (Δ ^ 2 * x ^ 3) :=
                div_le_div₀ (by positivity) (by linarith) (by positivity) hden
            _ = _ := by
                rw [Real.sqrt_eq_rpow, Real.mul_rpow hΔ0.le hxp.le]
                have h3 : x ^ (-(3 : ℝ)) = (x ^ 3)⁻¹ := by rw [Real.rpow_neg hxp.le]; norm_cast
                have h5 : x ^ (-(5 : ℝ) / 2) = x ^ ((1:ℝ)/2) / x ^ 3 := by
                  rw [show (-(5:ℝ)/2 : ℝ) = (1:ℝ)/2 - 3 by ring, Real.rpow_sub hxp]; norm_cast
                rw [h3, h5, inv_pow]; field_simp
      _ = Δ⁻¹ ^ 2 * ((Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * (Δ ^ 2 / 2) +
            2 * Δ ^ ((1:ℝ)/2) * ((2 / 3) * Δ ^ ((3:ℝ)/2))) := by
          have hi3 := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1) (inv_pos.mpr hΔ0)).const_mul
            (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹))
          have hi5 := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/2 < -1) (inv_pos.mpr hΔ0)).const_mul
            (2 * Δ ^ ((1:ℝ)/2))
          rw [integral_const_mul]
          congr 1
          rw [integral_add hi3 hi5, integral_const_mul, integral_const_mul,
            integral_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1) (inv_pos.mpr hΔ0),
            integral_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/2 < -1) (inv_pos.mpr hΔ0)]
          have hp1 : Δ⁻¹ ^ (-(3 : ℝ) + 1) = Δ ^ 2 := by
            rw [show (-(3:ℝ) + 1 : ℝ) = -2 by norm_num, Real.rpow_neg (inv_pos.mpr hΔ0).le,
              Real.inv_rpow hΔ0.le, inv_inv]
            norm_cast
          have hp2 : Δ⁻¹ ^ (-(5 : ℝ) / 2 + 1) = Δ ^ ((3:ℝ)/2) := by
            rw [show (-(5:ℝ)/2 + 1 : ℝ) = -(3/2) by norm_num, Real.rpow_neg (inv_pos.mpr hΔ0).le,
              Real.inv_rpow hΔ0.le, inv_inv]
          rw [hp1, hp2]; norm_num; ring
          all_goals exact Or.inl trivial
      _ = (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) / 2 + 4 / 3 := by
          have hpow : Δ ^ ((1:ℝ)/2) * Δ ^ ((3:ℝ)/2) = Δ ^ 2 := by
            rw [← Real.rpow_add hΔ0]; norm_num
          have hcalc : Δ⁻¹ ^ 2 * (2 * Δ ^ ((1:ℝ)/2) * (2 / 3 * Δ ^ ((3:ℝ)/2))) = 4 / 3 := by
            have h1 : 2 * Δ ^ ((1:ℝ)/2) * (2 / 3 * Δ ^ ((3:ℝ)/2)) = (4 / 3) * (Δ ^ ((1:ℝ)/2) * Δ ^ ((3:ℝ)/2)) := by ring
            rw [h1, hpow, inv_pow]; field_simp
          rw [mul_add, hcalc, inv_pow]; field_simp
      _ ≤ 2 * (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) := by linarith
  calc _ ≤ ∫ x : ℝ, g x := hle_g
    _ = 2 * ((∫ x in Set.Ioc 0 Δ⁻¹, g x) + (∫ x in Set.Ioi Δ⁻¹, g x)) := by rw [h_even_int, hsplit_pos]
    _ ≤ 2 * ((Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) * Real.log (2 + Δ⁻¹) +
          2 * (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹))) := by linarith
    _ ≤ 16 * Real.log (2 + Δ⁻¹) * (Real.log (2 + |t|) + Real.log (2 + Δ⁻¹)) := by nlinarith

lemma int_decay_box0 (t : ℝ) :
    Integrable (fun v : ℝ => Real.log (2 + |v|) / (1 + |v - t|) ^ 2) ∧
    ∫ v : ℝ, Real.log (2 + |v|) / (1 + |v - t|) ^ 2 ≤ 16 * Real.log (2 + |t|) := by
  have hlog_t : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  let g : ℝ → ℝ := fun x => (Real.log (2 + |t|) + Real.log (2 + |x|)) / (1 + |x|) ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.add cont_log_two_add_abs).div
      ((continuous_const.add continuous_abs).pow 2)
      fun x => pow_ne_zero 2 (by linarith [abs_nonneg x])
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => by simp [g]
  have hdom : IntegrableOn (fun x : ℝ =>
      (Real.log (2 + |t|) - 1) * (1 + x) ^ (-(2:ℝ)) + 2 * (1 + x) ^ (-(3:ℝ)/2)) (Set.Ioi 0) :=
    ((integrableOn_one_add_rpow (by norm_num : -(2:ℝ) < -1)).1.const_mul _).add
      ((integrableOn_one_add_rpow (by norm_num : -(3:ℝ)/2 < -1)).1.const_mul _)
  have hg_pt : ∀ x : ℝ, 0 < x →
      g x ≤ (Real.log (2 + |t|) - 1) * (1 + x) ^ (-(2:ℝ)) + 2 * (1 + x) ^ (-(3:ℝ)/2) := fun x hx => by
    dsimp only [g]; rw [abs_of_pos hx]
    have hlog2 : Real.log (2 + x) ≤ 2 * (1 + x) ^ ((1:ℝ)/2) - 1 := by
      have h1 : 2 + x ≤ 2 * (1 + x) := by linarith
      have h2 := (Real.log_le_log (by linarith) h1).trans_eq (Real.log_mul (by norm_num) (by linarith))
      have h4 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
      have h3 : Real.log (1 + x) ≤ 2 * Real.sqrt (1 + x) - 2 := by
        have hsq : Real.log (1 + x) = 2 * Real.log (Real.sqrt (1 + x)) := by
          rw [Real.log_sqrt (by linarith)]; ring
        rw [hsq]; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 + x))]
      rw [← Real.sqrt_eq_rpow]; linarith
    have hp1 : (1 + x) ^ (-(2:ℝ)) = 1 / (1 + x) ^ 2 := by
      rw [Real.rpow_neg (by linarith), one_div]; norm_cast
    have hp2 : (1 + x) ^ (-(3:ℝ)/2) = (1 + x) ^ ((1:ℝ)/2) / (1 + x) ^ 2 := by
      rw [show (-(3:ℝ)/2 : ℝ) = (1:ℝ)/2 - 2 by ring, Real.rpow_sub (by linarith)]; norm_cast
    rw [hp1, hp2]
    calc (Real.log (2 + |t|) + Real.log (2 + x)) / (1 + x) ^ 2
        ≤ (Real.log (2 + |t|) - 1 + 2 * (1 + x) ^ ((1:ℝ)/2)) / (1 + x) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hg_pos : IntegrableOn g (Set.Ioi 0) :=
    hdom.mono' hg_cont.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (add_nonneg (by linarith) (Real.log_nonneg (by linarith [abs_nonneg x]))) (by positivity))]
      exact hg_pt x hx)
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]; exact le_or_gt x 0]
    refine IntegrableOn.union ?_ hg_pos
    have hneg : IntegrableOn g (Set.Iio 0) := by
      simpa [Set.preimage, hg_even] using hg_pos.comp_neg
    exact hneg.congr_set_ae Iio_ae_eq_Iic.symm
  have hf_cont : Continuous (fun v : ℝ => Real.log (2 + |v|) / (1 + |v - t|) ^ 2) :=
    cont_log_two_add_abs.div ((continuous_const.add (continuous_id.sub continuous_const).abs).pow 2)
      fun v => pow_ne_zero 2 (by linarith [abs_nonneg (v - t)])
  have hf_int : Integrable (fun v : ℝ => Real.log (2 + |v|) / (1 + |v - t|) ^ 2) := by
    refine (hg_int.comp_sub_right t).mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [abs_nonneg v])) (by positivity))]
    dsimp only [g]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have htri : |v| ≤ |t| + |v - t| := by
      have := abs_add_le t (v - t); simp only [add_sub_cancel] at this; exact this
    exact (Real.log_le_log (by linarith [abs_nonneg v]) (by linarith)).trans
      (log_two_add_mul_bound (abs_nonneg t) (abs_nonneg (v - t)))
  refine ⟨hf_int, ?_⟩
  have hpos_bd : ∫ x in Set.Ioi 0, g x ≤ Real.log (2 + |t|) + 3 := by
    calc ∫ x in Set.Ioi 0, g x
        ≤ ∫ x in Set.Ioi 0, ((Real.log (2 + |t|) - 1) * (1 + x) ^ (-(2:ℝ)) + 2 * (1 + x) ^ (-(3:ℝ)/2)) :=
          setIntegral_mono_on hg_pos hdom measurableSet_Ioi fun x hx => hg_pt x hx
      _ = (Real.log (2 + |t|) - 1) * (∫ x in Set.Ioi 0, (1 + x) ^ (-(2:ℝ))) +
            2 * (∫ x in Set.Ioi 0, (1 + x) ^ (-(3:ℝ)/2)) := by
          rw [integral_add ((integrableOn_one_add_rpow (by norm_num : -(2:ℝ) < -1)).1.const_mul _)
            ((integrableOn_one_add_rpow (by norm_num : -(3:ℝ)/2 < -1)).1.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (Real.log (2 + |t|) - 1) * 1 + 2 * 2 := by
          rw [(integrableOn_one_add_rpow (by norm_num : -(2:ℝ) < -1)).2,
            (integrableOn_one_add_rpow (by norm_num : -(3:ℝ)/2 < -1)).2]
          norm_num
      _ = Real.log (2 + |t|) + 3 := by ring
  have h_even_int : ∫ x : ℝ, g x = 2 * ∫ x in Set.Ioi 0, g x :=
    integral_even_eq_two_mul_Ioi hg_int hg_even
  calc _ ≤ ∫ v : ℝ, g (v - t) := integral_mono hf_int (hg_int.comp_sub_right t) fun v => by
        dsimp only [g]; refine div_le_div_of_nonneg_right ?_ (by positivity)
        have htri : |v| ≤ |t| + |v - t| := by
          have := abs_add_le t (v - t); simp only [add_sub_cancel] at this; exact this
        exact (Real.log_le_log (by linarith [abs_nonneg v]) (by linarith)).trans
          (log_two_add_mul_bound (abs_nonneg t) (abs_nonneg (v - t)))
    _ = ∫ x : ℝ, g x := integral_sub_right_eq_self g t
    _ = 2 * ∫ x in Set.Ioi 0, g x := h_even_int
    _ ≤ 16 * Real.log (2 + |t|) := by linarith [hpos_bd, hlog_t]

lemma int_decay_box1 {K a : ℝ} (hK : 2 ≤ K) (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (t : ℝ) :
    Integrable (fun v : ℝ => Real.log (2 + |v|) * Real.log (K + |v - t|) /
      ((1 + |v - t|) * (1 + a * |v - t|) ^ 4)) ∧
    ∫ v : ℝ, Real.log (2 + |v|) * Real.log (K + |v - t|) /
      ((1 + |v - t|) * (1 + a * |v - t|) ^ 4) ≤
      64 * (Real.log (K + a⁻¹)) ^ 2 * (Real.log (2 + |t|) + Real.log (K + a⁻¹)) := by
  set L := Real.log (K + a⁻¹)
  have hL_ge : (1 : ℝ) ≤ L := by
    have h6 : (6 : ℝ) ≤ K + a⁻¹ := by
      have : (4 : ℝ) ≤ a⁻¹ := (le_inv_comm₀ (by norm_num) ha0).mpr (by linarith)
      linarith
    have he : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
    exact (show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm).trans_le
      (Real.log_le_log (Real.exp_pos 1) (he.trans h6))
  have hlog_t : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hlog2_le_L : Real.log (2 + a⁻¹) ≤ L := Real.log_le_log (by positivity) (by linarith)
  set A := Real.log (2 + |t|) + L
  have hA_ge : (1 : ℝ) ≤ A := by linarith
  let g : ℝ → ℝ := fun x =>
    (Real.log (2 + |t|) + Real.log (2 + |x|)) * Real.log (K + |x|) / ((1 + |x|) * (1 + a * |x|) ^ 2)
  have hg_cont : Continuous g :=
    ((continuous_const.add cont_log_two_add_abs).mul (cont_log_add_abs (by linarith))).div
      ((continuous_const.add continuous_abs).mul ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2))
      fun x => mul_ne_zero (by linarith [abs_nonneg x])
        (pow_ne_zero 2 (by nlinarith [abs_nonneg x, ha0]))
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => by simp [g]
  have hI1 : IntegrableOn (fun x : ℝ => A * L / (1 + x)) (Set.Icc 0 a⁻¹) :=
    (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
      (fun x hx => by change (1 : ℝ) + x ≠ 0; linarith [hx.1])).integrableOn_Icc
  have hI2 : IntegrableOn (fun x : ℝ =>
      a⁻¹ ^ 2 * ((A * L) * x ^ (-(3:ℝ)) + 2 * (A + L) * a ^ ((1:ℝ)/2) * x ^ (-(5:ℝ)/2) +
        4 * a * x ^ (-(2:ℝ)))) (Set.Ioi a⁻¹) :=
    ((((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1) (inv_pos.mpr ha0)).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/2 < -1) (inv_pos.mpr ha0)).const_mul _)).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) (inv_pos.mpr ha0)).const_mul _)).const_mul _
  have hpt1 : ∀ x ∈ Set.Icc (0 : ℝ) a⁻¹, g x ≤ A * L / (1 + x) := fun x hx => by
    dsimp only [g]; rw [abs_of_nonneg hx.1]
    have hl1 : Real.log (2 + x) ≤ L := (Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])).trans hlog2_le_L
    have hl2 : Real.log (K + x) ≤ L := Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
    have hl2_nn : 0 ≤ Real.log (K + x) := Real.log_nonneg (by linarith [hx.1])
    have hl1_nn : 0 ≤ Real.log (2 + |t|) + Real.log (2 + x) := by
      linarith [Real.log_nonneg (show 1 ≤ 2 + x by linarith [hx.1])]
    have hsq : (1 : ℝ) ≤ (1 + a * x) ^ 2 := by nlinarith [mul_nonneg ha0.le hx.1]
    exact div_le_div₀ (by positivity) (by nlinarith) (by linarith [hx.1]) (by nlinarith [hx.1])
  have hpt2 : ∀ x ∈ Set.Ioi a⁻¹, g x ≤
      a⁻¹ ^ 2 * ((A * L) * x ^ (-(3:ℝ)) + 2 * (A + L) * a ^ ((1:ℝ)/2) * x ^ (-(5:ℝ)/2) +
        4 * a * x ^ (-(2:ℝ))) := fun x hx => by
    have hxp : 0 < x := lt_trans (inv_pos.mpr ha0) hx
    dsimp only [g]; rw [abs_of_pos hxp]
    have hden : a ^ 2 * x ^ 3 ≤ (1 + x) * (1 + a * x) ^ 2 := by nlinarith [mul_nonneg ha0.le hxp.le]
    have hl1 : Real.log (2 + |t|) + Real.log (2 + x) ≤ A + 2 * Real.sqrt (a * x) := by
      linarith [log_two_add_le_log_add_sqrt ha0 hxp.le, hlog2_le_L]
    have hl2 : Real.log (K + x) ≤ L + 2 * Real.sqrt (a * x) := log_add_le_log_add_sqrt (by linarith) ha0 hxp.le
    have hprod : (Real.log (2 + |t|) + Real.log (2 + x)) * Real.log (K + x) ≤
        A * L + 2 * (A + L) * Real.sqrt (a * x) + 4 * (a * x) := by
      have hnn1 : 0 ≤ Real.log (K + x) := Real.log_nonneg (by linarith)
      have hnn2 : 0 ≤ Real.log (2 + |t|) + Real.log (2 + x) := by
        linarith [Real.log_nonneg (show 1 ≤ 2 + x by linarith)]
      have hsq : Real.sqrt (a * x) * Real.sqrt (a * x) = a * x := Real.mul_self_sqrt (by positivity)
      nlinarith
    calc _ ≤ (A * L + 2 * (A + L) * Real.sqrt (a * x) + 4 * (a * x)) / (a ^ 2 * x ^ 3) :=
          div_le_div₀ (by positivity) hprod (by positivity) hden
      _ = _ := by
          rw [Real.sqrt_eq_rpow, Real.mul_rpow ha0.le hxp.le]
          have h3 : x ^ (-(3:ℝ)) = (x ^ 3)⁻¹ := by rw [Real.rpow_neg hxp.le]; norm_cast
          have h5 : x ^ (-(5:ℝ)/2) = x ^ ((1:ℝ)/2) / x ^ 3 := by
            rw [show (-(5:ℝ)/2 : ℝ) = (1:ℝ)/2 - 3 by ring, Real.rpow_sub hxp]; norm_cast
          have h2 : x ^ (-(2:ℝ)) = x / x ^ 3 := by
            rw [show (-(2:ℝ) : ℝ) = 1 - 3 by ring, Real.rpow_sub hxp, Real.rpow_one]; norm_cast
          rw [h3, h5, h2, inv_pow]; field_simp
  have hg_I1 : IntegrableOn g (Set.Icc 0 a⁻¹) :=
    hI1.mono' hg_cont.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith [Real.log_nonneg (show 1 ≤ 2 + |x| by linarith [abs_nonneg x])])
        (Real.log_nonneg (by linarith [abs_nonneg x]))) (by positivity))]
      exact hpt1 x hx)
  have hg_I2 : IntegrableOn g (Set.Ioi a⁻¹) :=
    hI2.mono' hg_cont.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by linarith [Real.log_nonneg (show 1 ≤ 2 + |x| by linarith [abs_nonneg x])])
        (Real.log_nonneg (by linarith [abs_nonneg x]))) (by positivity))]
      exact hpt2 x hx)
  have hg_pos : IntegrableOn g (Set.Ici 0) := by
    rw [show Set.Ici (0:ℝ) = Set.Icc 0 a⁻¹ ∪ Set.Ioi a⁻¹ by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor <;> intro h
      · by_cases hx : x ≤ a⁻¹ <;> [exact Or.inl ⟨h, hx⟩; exact Or.inr (by linarith)]
      · rcases h with h | h <;> linarith [inv_pos.mpr ha0]]
    exact hg_I1.union hg_I2
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ici 0 by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]; exact le_total x 0]
    exact IntegrableOn.union (by simpa [Set.preimage, hg_even] using hg_pos.comp_neg) hg_pos
  have hf_le : ∀ v : ℝ, Real.log (2 + |v|) * Real.log (K + |v - t|) /
      ((1 + |v - t|) * (1 + a * |v - t|) ^ 4) ≤ g (v - t) := fun v => by
    dsimp only [g]
    have hsq : (1 + a * |v - t|) ^ 2 ≤ (1 + a * |v - t|) ^ 4 :=
      pow_le_pow_right₀ (by linarith [mul_nonneg ha0.le (abs_nonneg (v - t))]) (by norm_num)
    have htri : |v| ≤ |t| + |v - t| := by
      have := abs_add_le t (v - t); simp only [add_sub_cancel] at this; exact this
    have hlog : Real.log (2 + |v|) ≤ Real.log (2 + |t|) + Real.log (2 + |v - t|) :=
      (Real.log_le_log (by linarith [abs_nonneg v]) (by linarith [htri])).trans
        (log_two_add_mul_bound (abs_nonneg t) (abs_nonneg (v - t)))
    have hnn_k : 0 ≤ Real.log (K + |v - t|) := Real.log_nonneg (by linarith [abs_nonneg (v - t)])
    have hnn_l : 0 ≤ Real.log (2 + |v|) := Real.log_nonneg (by linarith [abs_nonneg v])
    have hnn_sum : 0 ≤ Real.log (2 + |t|) + Real.log (2 + |v - t|) := by
      linarith [Real.log_nonneg (show 1 ≤ 2 + |v - t| by linarith [abs_nonneg (v - t)])]
    exact div_le_div₀ (mul_nonneg hnn_sum hnn_k) (mul_le_mul_of_nonneg_right hlog hnn_k) (by positivity)
      (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hf_cont : Continuous (fun v : ℝ => Real.log (2 + |v|) * Real.log (K + |v - t|) /
      ((1 + |v - t|) * (1 + a * |v - t|) ^ 4)) :=
    (cont_log_two_add_abs.mul ((cont_log_add_abs (by linarith)).comp (continuous_id.sub continuous_const))).div
      ((continuous_const.add (continuous_id.sub continuous_const).abs).mul
        ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 4))
      fun v => mul_ne_zero (by linarith [abs_nonneg (v - t)])
        (pow_ne_zero 4 (by nlinarith [abs_nonneg (v - t), ha0]))
  have hf_int : Integrable (fun v : ℝ => Real.log (2 + |v|) * Real.log (K + |v - t|) /
      ((1 + |v - t|) * (1 + a * |v - t|) ^ 4)) :=
    (hg_int.comp_sub_right t).mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg v]))
        (Real.log_nonneg (by linarith [abs_nonneg (v - t)]))) (by positivity))]
      exact hf_le v)
  refine ⟨hf_int, ?_⟩
  have hbd1 : ∫ x in Set.Ioc 0 a⁻¹, g x ≤ A * L * L := by
    calc _ ≤ ∫ x in Set.Ioc 0 a⁻¹, A * L / (1 + x) :=
          setIntegral_mono_on (hg_I1.mono_set Set.Ioc_subset_Icc_self) (hI1.mono_set Set.Ioc_subset_Icc_self)
            measurableSet_Ioc fun x hx => hpt1 x ⟨hx.1.le, hx.2⟩
      _ = A * L * Real.log (1 + a⁻¹) := by
          simp_rw [div_eq_mul_inv]; rw [integral_const_mul, integral_inv_one_add_Ioc (inv_pos.mpr ha0).le]
      _ ≤ A * L * L := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)
  have hbd2 : ∫ x in Set.Ioi a⁻¹, g x ≤ 8 * A * L := by
    calc _ ≤ ∫ x in Set.Ioi a⁻¹, a⁻¹ ^ 2 * ((A * L) * x ^ (-(3:ℝ)) +
            2 * (A + L) * a ^ ((1:ℝ)/2) * x ^ (-(5:ℝ)/2) + 4 * a * x ^ (-(2:ℝ))) :=
          setIntegral_mono_on hg_I2 hI2 measurableSet_Ioi hpt2
      _ = a⁻¹ ^ 2 * ((A * L) * (a ^ 2 / 2) + 2 * (A + L) * a ^ ((1:ℝ)/2) * ((2/3) * a ^ ((3:ℝ)/2)) +
            4 * a * a) := by
          have hi3 := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1) (inv_pos.mpr ha0)).const_mul (A * L)
          have hi5 := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/2 < -1) (inv_pos.mpr ha0)).const_mul (2 * (A + L) * a ^ ((1:ℝ)/2))
          have hi2 := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) (inv_pos.mpr ha0)).const_mul (4 * a)
          rw [integral_const_mul]
          congr 1
          rw [integral_add
            (f := fun x => A * L * x ^ (-(3:ℝ)) + 2 * (A + L) * a ^ ((1:ℝ)/2) * x ^ (-(5:ℝ)/2))
            (g := fun x => 4 * a * x ^ (-(2:ℝ))) (hi3.add hi5) hi2,
            integral_add (f := fun x => A * L * x ^ (-(3:ℝ)))
              (g := fun x => 2 * (A + L) * a ^ ((1:ℝ)/2) * x ^ (-(5:ℝ)/2)) hi3 hi5,
            integral_const_mul, integral_const_mul, integral_const_mul,
            integral_Ioi_rpow_of_lt (by norm_num : -(3:ℝ) < -1) (inv_pos.mpr ha0),
            integral_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/2 < -1) (inv_pos.mpr ha0),
            integral_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) (inv_pos.mpr ha0)]
          have hp1 : a⁻¹ ^ (-(3:ℝ) + 1) = a ^ 2 := by
            rw [show (-(3:ℝ)+1:ℝ) = -2 by norm_num, Real.rpow_neg (inv_pos.mpr ha0).le,
              Real.inv_rpow ha0.le, inv_inv]; norm_cast
          have hp2 : a⁻¹ ^ (-(5:ℝ)/2 + 1) = a ^ ((3:ℝ)/2) := by
            rw [show (-(5:ℝ)/2+1:ℝ) = -(3/2) by norm_num, Real.rpow_neg (inv_pos.mpr ha0).le,
              Real.inv_rpow ha0.le, inv_inv]
          have hp3 : a⁻¹ ^ (-(2:ℝ) + 1) = a := by
            rw [show (-(2:ℝ)+1:ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
          rw [hp1, hp2, hp3]; norm_num; ring
          all_goals exact Or.inl trivial
      _ = A * L / 2 + (4 / 3) * (A + L) + 4 := by
          have hp : a ^ ((1:ℝ)/2) * a ^ ((3:ℝ)/2) = a ^ 2 := by rw [← Real.rpow_add ha0]; norm_num
          have hmid : a⁻¹ ^ 2 * (2 * (A + L) * a ^ ((1:ℝ)/2) * (2 / 3 * a ^ ((3:ℝ)/2))) = (4 / 3) * (A + L) := by
            have h1 : 2 * (A + L) * a ^ ((1:ℝ)/2) * (2 / 3 * a ^ ((3:ℝ)/2)) =
                (4 / 3) * (A + L) * (a ^ ((1:ℝ)/2) * a ^ ((3:ℝ)/2)) := by ring
            rw [h1, hp, inv_pow]; field_simp
          rw [mul_add, mul_add, hmid, inv_pow]; field_simp
      _ ≤ 8 * A * L := by nlinarith
  have h_even_int : ∫ x : ℝ, g x = 2 * ∫ x in Set.Ioi 0, g x :=
    integral_even_eq_two_mul_Ioi hg_int hg_even
  have hsplit_pos : ∫ x in Set.Ioi 0, g x = (∫ x in Set.Ioc 0 a⁻¹, g x) + (∫ x in Set.Ioi a⁻¹, g x) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_I1.mono_set Set.Ioc_subset_Icc_self) hg_I2, Set.Ioc_union_Ioi_eq_Ioi (inv_pos.mpr ha0).le]
  calc _ ≤ ∫ v : ℝ, g (v - t) := integral_mono hf_int (hg_int.comp_sub_right t) hf_le
    _ = ∫ x : ℝ, g x := integral_sub_right_eq_self g t
    _ = 2 * ((∫ x in Set.Ioc 0 a⁻¹, g x) + (∫ x in Set.Ioi a⁻¹, g x)) := by rw [h_even_int, hsplit_pos]
    _ ≤ 2 * (A * L * L + 8 * A * L) := by linarith
    _ ≤ 64 * L ^ 2 * A := by nlinarith [mul_le_mul_of_nonneg_left (show L ≤ L ^ 2 by nlinarith) (by linarith : 0 ≤ A)]

lemma int_decay_box2 {K a : ℝ} (hK : 2 ≤ K) (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) (t : ℝ) :
    Integrable (fun v : ℝ => Real.log (2 + |v|) * (Real.log (K + |v - t|)) ^ 2 / (1 + a * |v - t|) ^ 4) ∧
    ∫ v : ℝ, Real.log (2 + |v|) * (Real.log (K + |v - t|)) ^ 2 / (1 + a * |v - t|) ^ 4 ≤
      128 * a⁻¹ * (Real.log (K + a⁻¹)) ^ 2 * (Real.log (2 + |t|) + Real.log (K + a⁻¹)) := by
  set L := Real.log (K + a⁻¹)
  have hL_ge : (1 : ℝ) ≤ L := by
    have h6 : (6 : ℝ) ≤ K + a⁻¹ := by
      have : (4 : ℝ) ≤ a⁻¹ := (le_inv_comm₀ (by norm_num) ha0).mpr (by linarith)
      linarith
    have he : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
    exact (show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm).trans_le
      (Real.log_le_log (Real.exp_pos 1) (he.trans h6))
  have hlog_t : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hlog2_le_L : Real.log (2 + a⁻¹) ≤ L := Real.log_le_log (by positivity) (by linarith)
  set A := Real.log (2 + |t|) + L
  have hA_ge : (1 : ℝ) ≤ A := by linarith
  let hdom_f : ℝ → ℝ := fun y =>
    A * L ^ 2 * (1 + |y|) ^ (-(4:ℝ)) + 6 * A * L * (1 + |y|) ^ (-(7:ℝ)/2) +
    32 * A * (1 + |y|) ^ (-(5:ℝ)/2)
  have hdom_even : ∀ y : ℝ, hdom_f (-y) = hdom_f y := fun y => by simp [hdom_f]
  have hdom_int : Integrable hdom_f := by
    have hpos_r : IntegrableOn (fun y : ℝ =>
        A * L ^ 2 * (1 + y) ^ (-(4:ℝ)) + 6 * A * L * (1 + y) ^ (-(7:ℝ)/2) +
        32 * A * (1 + y) ^ (-(5:ℝ)/2)) (Set.Ioi 0) :=
      (((integrableOn_one_add_rpow (by norm_num : -(4:ℝ) < -1)).1.const_mul _).add
        ((integrableOn_one_add_rpow (by norm_num : -(7:ℝ)/2 < -1)).1.const_mul _)).add
        ((integrableOn_one_add_rpow (by norm_num : -(5:ℝ)/2 < -1)).1.const_mul _)
    have hpos : IntegrableOn hdom_f (Set.Ioi 0) :=
      hpos_r.congr_fun (fun y hy => by simp [hdom_f, abs_of_pos (Set.mem_Ioi.mp hy)]) measurableSet_Ioi
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by
      ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]; exact le_or_gt y 0]
    exact IntegrableOn.union
      ((by simpa [Set.preimage, hdom_even] using hpos.comp_neg : IntegrableOn hdom_f (Set.Iio 0)).congr_set_ae Iio_ae_eq_Iic.symm)
      hpos
  have hf_le : ∀ v : ℝ, Real.log (2 + |v|) * (Real.log (K + |v - t|)) ^ 2 / (1 + a * |v - t|) ^ 4 ≤
      hdom_f (a * (v - t)) := fun v => by
    have hx : 0 ≤ |v - t| := abs_nonneg _
    have htri : |v| ≤ |t| + |v - t| := by
      have := abs_add_le t (v - t); simp only [add_sub_cancel] at this; exact this
    have hl1 : Real.log (2 + |v|) ≤ A + 2 * Real.sqrt (a * |v - t|) := by
      have h1 : Real.log (2 + |v|) ≤ Real.log (2 + |t|) + Real.log (2 + |v - t|) :=
        (Real.log_le_log (by linarith [abs_nonneg v]) (by linarith [htri])).trans
          (log_two_add_mul_bound (abs_nonneg t) hx)
      linarith [log_two_add_le_log_add_sqrt ha0 hx, hlog2_le_L]
    have hl2 : Real.log (K + |v - t|) ≤ L + 2 * Real.sqrt (a * |v - t|) :=
      log_add_le_log_add_sqrt (by linarith) ha0 hx
    have hl2_nn : 0 ≤ Real.log (K + |v - t|) := Real.log_nonneg (by linarith)
    have habs : |a * (v - t)| = a * |v - t| := by rw [abs_mul, abs_of_pos ha0]
    set y := |a * (v - t)|
    have hy0 : 0 ≤ y := abs_nonneg _
    set s := Real.sqrt y; set u := 1 + y
    have hs0 : 0 ≤ s := Real.sqrt_nonneg y
    have hu1 : 1 ≤ u := by linarith
    have hs_le : s ≤ u ^ ((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    have hsq : s ^ 2 = y := Real.sq_sqrt hy0
    have hLA : L ≤ A := by linarith
    have hnum_init : Real.log (2 + |v|) * (Real.log (K + |v - t|)) ^ 2 ≤ (A + 2 * s) * (L + 2 * s) ^ 2 := by
      have hs_eq : Real.sqrt (a * |v - t|) = s := by simp [s, y, habs]
      rw [hs_eq] at hl1 hl2
      exact mul_le_mul hl1 (pow_le_pow_left₀ hl2_nn hl2 2) (sq_nonneg _) (by positivity)
    have hnum : (A + 2 * s) * (L + 2 * s) ^ 2 ≤
        A * L ^ 2 + 6 * A * L * u ^ ((1:ℝ)/2) + 32 * A * u ^ ((3:ℝ)/2) := by
      have hss1 : s ^ 2 ≤ u ^ ((3:ℝ)/2) :=
        (by linarith : s ^ 2 ≤ u).trans (by simpa using Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num : (1:ℝ) ≤ 3/2))
      have hss2 : s ^ 3 ≤ u ^ ((3:ℝ)/2) := by
        calc s ^ 3 ≤ (u ^ ((1:ℝ)/2)) ^ 3 := pow_le_pow_left₀ hs0 hs_le 3
          _ = u ^ ((3:ℝ)/2) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]; norm_num
      have h1 : 2 * L ^ 2 * s ≤ 2 * A * L * s := by nlinarith [mul_nonneg hs0 (show 0 ≤ L by linarith)]
      have h2 : 8 * L * s ^ 2 ≤ 8 * A * s ^ 2 := by nlinarith [sq_nonneg s]
      have h3 : 8 * s ^ 3 ≤ 8 * A * s ^ 3 := by nlinarith [pow_nonneg hs0 3]
      have h4 : 6 * A * L * s ≤ 6 * A * L * u ^ ((1:ℝ)/2) := by
        exact mul_le_mul_of_nonneg_left hs_le (by positivity)
      have h5 : 16 * A * (s ^ 2 + s ^ 3) ≤ 32 * A * u ^ ((3:ℝ)/2) := by nlinarith
      have hexp : (A + 2 * s) * (L + 2 * s) ^ 2 =
          A * L ^ 2 + (4 * A * L + 2 * L ^ 2) * s + (4 * A + 8 * L) * s ^ 2 + 8 * s ^ 3 := by ring
      linarith [hexp, mul_nonneg (show 0 ≤ A by linarith) (sq_nonneg s),
        mul_nonneg (show 0 ≤ A by linarith) (pow_nonneg hs0 3)]
    have p1 : u ^ (-(4:ℝ)) = 1 / u ^ 4 := by rw [Real.rpow_neg (by linarith), one_div]; norm_cast
    have p2 : u ^ (-(7:ℝ)/2) = u ^ ((1:ℝ)/2) / u ^ 4 := by
      rw [show (-(7:ℝ)/2:ℝ) = (1:ℝ)/2 - 4 by ring, Real.rpow_sub (by linarith)]; norm_cast
    have p3 : u ^ (-(5:ℝ)/2) = u ^ ((3:ℝ)/2) / u ^ 4 := by
      rw [show (-(5:ℝ)/2:ℝ) = (3:ℝ)/2 - 4 by ring, Real.rpow_sub (by linarith)]; norm_cast
    dsimp only [hdom_f]
    rw [show 1 + |a * (v - t)| = u from rfl, p1, p2, p3,
      show 1 + a * |v - t| = u by simp [u, y, habs]]
    calc _ ≤ (A * L ^ 2 + 6 * A * L * u ^ ((1:ℝ)/2) + 32 * A * u ^ ((3:ℝ)/2)) / u ^ 4 :=
          div_le_div_of_nonneg_right (hnum_init.trans hnum) (by positivity)
      _ = _ := by ring
  have hcomp : Integrable (fun v : ℝ => hdom_f (a * (v - t))) :=
    (hdom_int.comp_mul_left' ha0.ne').comp_sub_right t
  have hf_cont : Continuous (fun v : ℝ => Real.log (2 + |v|) * (Real.log (K + |v - t|)) ^ 2 /
      (1 + a * |v - t|) ^ 4) :=
    (cont_log_two_add_abs.mul (((cont_log_add_abs (by linarith)).comp (continuous_id.sub continuous_const)).pow 2)).div
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 4)
      fun v => pow_ne_zero 4 (by nlinarith [abs_nonneg (v - t), ha0])
  have hf_int : Integrable (fun v : ℝ => Real.log (2 + |v|) * (Real.log (K + |v - t|)) ^ 2 /
      (1 + a * |v - t|) ^ 4) :=
    hcomp.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg v]))
        (sq_nonneg _)) (by positivity))]
      exact hf_le v)
  refine ⟨hf_int, ?_⟩
  have hpos_int : ∫ y in Set.Ioi 0, hdom_f y = A * L ^ 2 * (1 / 3) + 6 * A * L * (2 / 5) + 32 * A * (2 / 3) := by
    have hi4 := (integrableOn_one_add_rpow (by norm_num : -(4:ℝ) < -1)).1.const_mul (A * L ^ 2)
    have hi7 := (integrableOn_one_add_rpow (by norm_num : -(7:ℝ)/2 < -1)).1.const_mul (6 * A * L)
    have hi5 := (integrableOn_one_add_rpow (by norm_num : -(5:ℝ)/2 < -1)).1.const_mul (32 * A)
    have hcongr : ∫ y in Set.Ioi 0, hdom_f y =
        ∫ y in Set.Ioi 0, (A * L ^ 2 * (1 + y) ^ (-(4:ℝ)) + 6 * A * L * (1 + y) ^ (-(7:ℝ)/2) +
          32 * A * (1 + y) ^ (-(5:ℝ)/2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => by
        simp only [hdom_f, abs_of_pos (Set.mem_Ioi.mp hy)]
    rw [hcongr,
      integral_add
        (f := fun y => A * L ^ 2 * (1 + y) ^ (-(4:ℝ)) + 6 * A * L * (1 + y) ^ (-(7:ℝ)/2))
        (g := fun y => 32 * A * (1 + y) ^ (-(5:ℝ)/2)) (hi4.add hi7) hi5,
      integral_add (f := fun y => A * L ^ 2 * (1 + y) ^ (-(4:ℝ)))
        (g := fun y => 6 * A * L * (1 + y) ^ (-(7:ℝ)/2)) hi4 hi7,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (integrableOn_one_add_rpow (by norm_num : -(4:ℝ) < -1)).2,
      (integrableOn_one_add_rpow (by norm_num : -(7:ℝ)/2 < -1)).2,
      (integrableOn_one_add_rpow (by norm_num : -(5:ℝ)/2 < -1)).2]
    norm_num
  have heven_d : ∫ y : ℝ, hdom_f y = 2 * ∫ y in Set.Ioi 0, hdom_f y :=
    integral_even_eq_two_mul_Ioi hdom_int hdom_even
  calc _ ≤ ∫ v : ℝ, hdom_f (a * (v - t)) := integral_mono hf_int hcomp hf_le
    _ = ∫ x : ℝ, hdom_f (a * x) := integral_sub_right_eq_self (fun x => hdom_f (a * x)) t
    _ = a⁻¹ * ∫ y : ℝ, hdom_f y := by
        rw [Measure.integral_comp_mul_left hdom_f a, abs_of_pos (inv_pos.mpr ha0), smul_eq_mul]
    _ = 2 * a⁻¹ * (A * L ^ 2 * (1 / 3) + 6 * A * L * (2 / 5) + 32 * A * (2 / 3)) := by
        rw [heven_d, hpos_int]; ring
    _ ≤ 128 * a⁻¹ * L ^ 2 * A := by
        have h1 : A * L ≤ A * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        have h2 : A ≤ A * L ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
        have h3 : 2 * (A * L ^ 2 * (1 / 3) + 6 * A * L * (2 / 5) + 32 * A * (2 / 3)) ≤ 128 * L ^ 2 * A := by
          linarith
        calc 2 * a⁻¹ * (A * L ^ 2 * (1 / 3) + 6 * A * L * (2 / 5) + 32 * A * (2 / 3))
            = a⁻¹ * (2 * (A * L ^ 2 * (1 / 3) + 6 * A * L * (2 / 5) + 32 * A * (2 / 3))) := by ring
          _ ≤ a⁻¹ * (128 * L ^ 2 * A) := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr ha0).le
          _ = 128 * a⁻¹ * L ^ 2 * A := by ring

end BH04
end
