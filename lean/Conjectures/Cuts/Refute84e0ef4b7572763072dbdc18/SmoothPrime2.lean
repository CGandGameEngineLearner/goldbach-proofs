import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SmoothPrime
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHPrimeSum
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron2

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

def intervalPow (L U : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then ((Real.log (U / L) : ℝ) : ℂ) else ((U : ℂ) ^ z - (L : ℂ) ^ z) / z

lemma intervalPow_analyticAt {L U : ℝ} (hL : 0 < L) (hU : 0 < U) (z : ℂ) :
    AnalyticAt ℂ (intervalPow L U) z := by
  have hdiff_on : DifferentiableOn ℂ (intervalPow L U) Set.univ := fun w _ => by
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hw : w = 0
    · subst hw
      have hcont : ContinuousAt (intervalPow L U) 0 := by
        have hslope : Tendsto (fun u : ℂ => (Complex.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
          simpa [slope_def_field, Complex.exp_zero, div_eq_inv_mul] using
            (Complex.hasDerivAt_exp 0).tendsto_slope_zero
        have hid : Tendsto (fun u : ℂ => u) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        have ht : ∀ (r : ℝ), 0 < r → r ≠ 1 →
            Tendsto (fun u : ℂ => ((r : ℂ) ^ u - 1) / u) (𝓝[≠] 0) (𝓝 ((Real.log r : ℝ) : ℂ)) := fun r hr hr1 => by
          have hlr : ((Real.log r : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hr hr1)
          have hcomp : Tendsto (fun u : ℂ => ((Real.log r : ℝ) : ℂ) * u) (𝓝[≠] 0) (𝓝[≠] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa using (tendsto_const_nhds (x := ((Real.log r : ℝ) : ℂ))).mul hid)
              (by filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_ne_zero hlr hu)
          have hlim := (hslope.comp hcomp).const_mul ((Real.log r : ℝ) : ℂ)
          have hcongr : (fun u : ℂ => ((Real.log r : ℝ) : ℂ) * ((Complex.exp (((Real.log r : ℝ) : ℂ) * u) - 1) / (((Real.log r : ℝ) : ℂ) * u)))
              =ᶠ[𝓝[≠] 0] fun u => ((r : ℂ) ^ u - 1) / u := by
            filter_upwards [self_mem_nhdsWithin] with u _
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
              ← Complex.ofReal_log hr.le]
            field_simp
          simpa using hlim.congr' hcongr
        have ht' : ∀ (r : ℝ), 0 < r →
            Tendsto (fun u : ℂ => ((r : ℂ) ^ u - 1) / u) (𝓝[≠] 0) (𝓝 ((Real.log r : ℝ) : ℂ)) := fun r hr => by
          by_cases hr1 : r = 1
          · subst hr1; simp [Real.log_one]
          · exact ht r hr hr1
        have hlim : Tendsto (intervalPow L U) (𝓝[≠] 0) (𝓝 ((Real.log (U / L) : ℝ) : ℂ)) := by
          have := (ht' U hU).sub (ht' L hL)
          rw [← Complex.ofReal_sub, ← Real.log_div hU.ne' hL.ne'] at this
          refine this.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          have hu0 : u ≠ 0 := hu
          rw [intervalPow, ite_eq_right hu0]; ring
        rw [ContinuousAt, show intervalPow L U 0 = ((Real.log (U / L) : ℝ) : ℂ) from ite_eq_left rfl]
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        rcases Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε with ⟨δ, hδ, hδ'⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with u hu
        by_cases hu0 : u = 0
        · subst hu0; simp [intervalPow, hε]
        · exact hδ' hu0 (Metric.mem_ball.mp hu)
      have hd_nhds : ∀ᶠ u in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (intervalPow L U) u := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        have heq : intervalPow L U =ᶠ[𝓝 u] fun v => ((U : ℂ) ^ v - (L : ℂ) ^ v) / v := by
          filter_upwards [eventually_ne_nhds hu0] with v hv; rw [intervalPow, ite_eq_right hv]
        exact ((((differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hU]))).sub
          ((differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hL])))).div
          differentiableAt_id hu0).congr_of_eventuallyEq heq
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd_nhds hcont).differentiableAt
    · have heq : intervalPow L U =ᶠ[𝓝 w] fun v => ((U : ℂ) ^ v - (L : ℂ) ^ v) / v := by
        filter_upwards [eventually_ne_nhds hw] with v hv; simp [intervalPow, ite_eq_right hv]
      exact ((((differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hU]))).sub
        ((differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hL])))).div
        differentiableAt_id hw).congr_of_eventuallyEq heq
  exact hdiff_on.analyticOnNhd isOpen_univ z (Set.mem_univ z)

def smoothPrimeSum (L U Δ : ℝ) (s : ℂ) : ℂ :=
  ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
    ((step2 Δ (Real.log U - Real.log m) - step2 Δ (Real.log L - Real.log m) : ℝ) : ℂ)

lemma intervalPow_norm_bound {L U : ℝ} (hL : 0 < L) (hLU : L < U) (z : ℂ) :
    ‖intervalPow L U z‖ ≤
      (4 + 2 * Real.log (U / L)) * max (L ^ z.re) (U ^ z.re) / (1 + |z.im|) := by
  have hU : 0 < U := lt_trans hL hLU
  set M := max (L ^ z.re) (U ^ z.re)
  have hM_nn : 0 ≤ M := le_trans (Real.rpow_nonneg hL.le _) (le_max_left _ _)
  have hlog_nn : 0 ≤ Real.log (U / L) := Real.log_nonneg ((one_le_div hL).mpr hLU.le)
  by_cases him : 1 ≤ |z.im|
  · have hz : z ≠ 0 := fun h => by subst h; simp at him; linarith
    rw [intervalPow, ite_eq_right hz, norm_div]
    have hnum : ‖(U : ℂ) ^ z - (L : ℂ) ^ z‖ ≤ 2 * M := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hU, Complex.norm_cpow_eq_rpow_re_of_pos hL]
      linarith [le_max_left (L ^ z.re) (U ^ z.re), le_max_right (L ^ z.re) (U ^ z.re)]
    have hden : (1 + |z.im|) / 2 ≤ ‖z‖ := by linarith [Complex.abs_im_le_norm z]
    calc ‖(U : ℂ) ^ z - (L : ℂ) ^ z‖ / ‖z‖
        ≤ (2 * M) / ((1 + |z.im|) / 2) := div_le_div₀ (by linarith) hnum (by positivity) hden
      _ = 4 * M / (1 + |z.im|) := by field_simp; ring
      _ ≤ (4 + 2 * Real.log (U / L)) * M / (1 + |z.im|) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · push Not at him
    have hval : ‖intervalPow L U z‖ ≤ Real.log (U / L) * M := by
      by_cases hz : z = 0
      · subst hz; rw [intervalPow, ite_eq_left rfl, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
        simp [M]
      · rw [intervalPow, ite_eq_right hz]
        have hftc : ∫ t in (Real.log L)..(Real.log U), Complex.exp (z * (t : ℂ)) =
            ((U : ℂ) ^ z - (L : ℂ) ^ z) / z := by
          have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Real.log L) (b := Real.log U)
            (f := fun t : ℝ => Complex.exp (z * (t : ℂ)) / z)
            (f' := fun t : ℝ => Complex.exp (z * (t : ℂ)))
            (fun t _ => by
              have hl : HasDerivAt (fun v : ℝ => z * (v : ℂ)) z t := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
              exact (hl.cexp.div_const z).congr_deriv (by field_simp))
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          rw [hd, ← sub_div]; congr 1
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hU.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne'),
              ← Complex.ofReal_log hU.le, ← Complex.ofReal_log hL.le,
              mul_comm ((Real.log U : ℝ) : ℂ) z, mul_comm ((Real.log L : ℝ) : ℂ) z]
        rw [← hftc]
        have hle_lu : Real.log L ≤ Real.log U := Real.log_le_log hL hLU.le
        calc ‖∫ t in (Real.log L)..(Real.log U), Complex.exp (z * (t : ℂ))‖
            ≤ M * |Real.log U - Real.log L| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
              rw [Set.uIoc_of_le hle_lu] at ht
              rw [Complex.norm_exp, show (z * (t : ℂ)).re = z.re * t by simp]
              by_cases hsgn : 0 ≤ z.re
              · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hsgn)
                have hU_r : Real.exp (z.re * Real.log U) = U ^ z.re := by
                  rw [mul_comm, Real.exp_mul, Real.exp_log hU]
                rw [hU_r] at this
                exact this.trans (le_max_right _ _)
              · push Not at hsgn
                have := Real.exp_le_exp.mpr (by nlinarith [ht.1] : z.re * t ≤ z.re * Real.log L)
                have hL_r : Real.exp (z.re * Real.log L) = L ^ z.re := by
                  rw [mul_comm, Real.exp_mul, Real.exp_log hL]
                rw [hL_r] at this
                exact this.trans (le_max_left _ _)
          _ = Real.log (U / L) * M := by
              rw [abs_of_nonneg (sub_nonneg.mpr hle_lu), ← Real.log_div hU.ne' hL.ne', mul_comm]
    calc ‖intervalPow L U z‖ ≤ Real.log (U / L) * M := hval
      _ = 2 * Real.log (U / L) * M / 2 := by ring
      _ ≤ (4 + 2 * Real.log (U / L)) * M / (1 + |z.im|) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)

lemma norm_B1_div_bound {Δ σ t : ℝ} (hΔ : 0 < Δ) (hΔσ : Δ * |σ| ≤ 1) :
    ‖B1 Δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 6 / (1 + Δ * |t|) := by
  have h1 := norm_B1_le hΔ ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have him : |((σ : ℂ) + (t : ℂ) * Complex.I).im| = |t| := by simp
  rw [hre] at h1
  have hexp : Real.exp (Δ * |σ|) ≤ 3 := by
    have := Real.exp_le_exp.mpr hΔσ
    linarith [Real.exp_one_lt_d9]
  have hden : 1 + Δ * |t| ≤ 1 + Δ * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
    rw [him] at this; nlinarith
  calc ‖B1 Δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * Real.exp (Δ * |σ|) / (1 + Δ * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) := h1
    _ ≤ 2 * 3 / (1 + Δ * |t|) := div_le_div₀ (by norm_num) (by linarith) (by positivity) hden
    _ = 6 / (1 + Δ * |t|) := by norm_num

lemma integrable_inv_one_add_abs_sq : Integrable (fun t : ℝ => 1 / (1 + |t|) ^ 2) := by
  have h1_ind : Integrable ((Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ (-(2:ℝ)))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
  have heq_ind : (fun x : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ (-(2:ℝ))) (1 + x)) =
      (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => (1 + x) ^ (-(2:ℝ))) := by
    ext x; by_cases hx : 0 < x
    · simp [Set.indicator, hx, show 1 < 1 + x by linarith]
    · simp [Set.indicator, hx, show ¬(1 < 1 + x) by linarith]
  have hpos : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(2:ℝ))) (Set.Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp (by rw [← heq_ind]; exact h1_ind.comp_add_left 1)
  have hpos_abs : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(2:ℝ))) (Set.Ioi 0) :=
    hpos.congr_fun (fun t ht => by simp only [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
  have h1 : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2:ℝ))) := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]; exact le_or_gt t 0]
    exact IntegrableOn.union
      ((by simpa [Set.preimage, abs_neg] using hpos_abs.comp_neg :
        IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(2:ℝ))) (Set.Iio 0)).congr_set_ae Iio_ae_eq_Iic.symm)
      hpos_abs
  exact h1.congr (Filter.Eventually.of_forall fun t => by
    dsimp only; rw [Real.rpow_neg (by positivity), one_div]; norm_cast)

set_option maxHeartbeats 1600000 in
lemma smoothPrimeSum_formula (hRH : RiemannHypothesis) {L U Δ δ0 : ℝ}
    (hL : 1 ≤ L) (hLU : L < U) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 3) :
    smoothPrimeSum L U Δ s =
      (B1 Δ (1 - s)) ^ 2 * intervalPow L U (1 - s) +
      (1 / (2 * Real.pi)) * ∫ v : ℝ,
        (-(deriv Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) /
            Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I)) +
          1 / (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - 1)) *
        (B1 Δ (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)) ^ 2 *
        intervalPow L U (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s) := by
  have hL_pos : 0 < L := by linarith
  have hU_pos : 0 < U := by linarith
  let c : ℝ := max (2 - s.re) (1 / 2)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc_le_32 : c ≤ 2 := max_le (by linarith) (by norm_num)
  have hΔc : Δ * |c| ≤ 1 := by rw [abs_of_pos hc_pos]; nlinarith
  have hsc_ge : 2 ≤ s.re + c := by linarith [le_max_left (2 - s.re) (1 / 2)]
  have hsc_le : s.re + c ≤ 7 / 2 := by
    by_cases h : 2 - s.re ≤ 1 / 2
    · have hc' : c = 1 / 2 := max_eq_right h; linarith
    · push Not at h; have hc' : c = 2 - s.re := max_eq_left h.le; linarith
  let σ1 : ℝ := 1 / 2 + δ0 - s.re
  have hσ1_lt : σ1 < c := by unfold σ1; linarith
  let CLU : ℝ := (4 + 2 * Real.log (U / L)) * U ^ c
  have hCLU_nn : 0 ≤ CLU :=
    mul_nonneg (by linarith [Real.log_nonneg ((one_le_div hL_pos).mpr hLU.le)])
      (Real.rpow_nonneg hU_pos.le _)
  have hterm_eq : ∀ m : ℕ, 1 ≤ m →
      (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
        ((step2 Δ (Real.log U - Real.log m) - step2 Δ (Real.log L - Real.log m) : ℝ) : ℂ) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s + ((c : ℂ) + (t : ℂ) * Complex.I)) m *
        (B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
        intervalPow L U ((c : ℂ) + (t : ℂ) * Complex.I) := fun m hm => by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm0 : m ≠ 0 := by omega
    have hstepU := step2_eq_vertical_int hΔ0 hc_pos (w := Real.log U - Real.log m)
    have hstepL := step2_eq_vertical_int hΔ0 hc_pos (w := Real.log L - Real.log m)
    have hint_s : ∀ r : ℝ, 0 < r → Integrable (fun t : ℝ =>
        ((B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 / ((c : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((Real.log r - Real.log m : ℝ) : ℂ))) := fun r _ => by
      have hcont : Continuous (fun t : ℝ =>
          ((B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 / ((c : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * ((Real.log r - Real.log m : ℝ) : ℂ))) := by
        have hlin : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hB1c : Continuous (fun t : ℝ => B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) :=
          continuous_iff_continuousAt.mpr fun t =>
            ContinuousAt.comp (g := B1 Δ) (f := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I)
              (B1_analyticAt hΔ0 _).continuousAt hlin.continuousAt
        have hdiv : Continuous (fun t : ℝ =>
            (B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 / ((c : ℂ) + (t : ℂ) * Complex.I)) :=
          (hB1c.pow 2).div hlin fun t h0 => by
            have := congrArg Complex.re h0; simp at this; linarith
        exact hdiv.mul (Complex.continuous_exp.comp (hlin.mul continuous_const))
      have hdom := integrable_inv_one_add_abs_sq.const_mul (144 * Real.exp (c * (Real.log r - Real.log m)) / Δ)
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_exp]
      have hre : (((c : ℂ) + (t : ℂ) * Complex.I) * ((Real.log r - Real.log m : ℝ) : ℂ)).re =
          c * (Real.log r - Real.log m) := by
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_self, sub_zero, add_zero, Complex.add_im]
      rw [hre]
      have hb1 := norm_B1_div_bound hΔ0 hΔc (t := t)
      have hsq : ‖B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 36 / (1 + Δ * |t|) ^ 2 := by
        calc _ ≤ (6 / (1 + Δ * |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
          _ = 36 / (1 + Δ * |t|) ^ 2 := by field_simp; ring
      have hfrac : 36 / (1 + Δ * |t|) ^ 2 / ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤
          144 / (Δ * (1 + |t|) ^ 2) := by
        have hnz : 0 < ‖(c : ℂ) + (t : ℂ) * Complex.I‖ :=
          norm_pos_iff.mpr fun h0 => by have := congrArg Complex.re h0; simp at this; linarith
        rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) hnz) (by positivity)]
        have him : |t| ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
          simpa [Complex.add_im] using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * Complex.I)
        have hre_c : c ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
          simpa [Complex.add_re] using Complex.re_le_norm ((c : ℂ) + (t : ℂ) * Complex.I)
        have hc_ge : (1 / 2 : ℝ) ≤ c := le_max_right _ _
        have hnorm : 1 + |t| ≤ 4 * ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by linarith
        have hA : Δ * (1 + |t|) ≤ (1 + Δ * |t|) ^ 2 := by
          nlinarith [mul_nonneg hΔ0.le (abs_nonneg t), hΔ1]
        have hmul : Δ * (1 + |t|) ^ 2 ≤ (1 + Δ * |t|) ^ 2 * (4 * ‖(c : ℂ) + (t : ℂ) * Complex.I‖) :=
          (show Δ * (1 + |t|) ^ 2 = (Δ * (1 + |t|)) * (1 + |t|) by ring).trans_le
            (mul_le_mul hA hnorm (by linarith [abs_nonneg t]) (sq_nonneg _))
        linarith
      calc _ ≤ (144 / (Δ * (1 + |t|) ^ 2)) * Real.exp (c * (Real.log r - Real.log m)) :=
            mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hsq (norm_nonneg _)).trans hfrac)
              (Real.exp_pos _).le
        _ = _ := by field_simp
    rw [Complex.ofReal_sub, hstepU, hstepL, ← mul_sub, ← integral_sub (hint_s U hU_pos) (hint_s L hL_pos)]
    rw [show (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
          (1 / (2 * Real.pi) * ∫ t : ℝ, _) =
        (1 / (2 * Real.pi)) * ((ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) * ∫ t : ℝ, _) by ring]
    congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    set z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := fun h0 => by have := congrArg Complex.re h0; simp [z] at this; linarith
    have hexp_r : ∀ r : ℝ, 0 < r → Complex.exp (z * ((Real.log r - Real.log m : ℝ) : ℂ)) =
        (r : ℂ) ^ z * (m : ℂ) ^ (-z) := fun r hr => by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
        Complex.cpow_def_of_ne_zero (by simp; exact hm0),
        ← Complex.ofReal_log hr.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only
    rw [hexp_r U hU_pos, hexp_r L hL_pos, LSeries.term_of_ne_zero hm0, intervalPow, ite_eq_right hz_ne]
    have hmpow : (m : ℂ) ^ (-s) * (m : ℂ) ^ (-z) = ((m : ℂ) ^ (s + z))⁻¹ := by
      rw [← Complex.cpow_add _ _ (by simp; exact hm0), ← Complex.cpow_neg]
      congr 1; ring
    calc (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
          ((B1 Δ z) ^ 2 / z * ((U : ℂ) ^ z * (m : ℂ) ^ (-z)) -
           (B1 Δ z) ^ 2 / z * ((L : ℂ) ^ z * (m : ℂ) ^ (-z)))
        = (ArithmeticFunction.vonMangoldt m : ℂ) * ((m : ℂ) ^ (-s) * (m : ℂ) ^ (-z)) *
            (B1 Δ z) ^ 2 * (((U : ℂ) ^ z - (L : ℂ) ^ z) / z) := by ring
      _ = (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ (s + z) *
            (B1 Δ z) ^ 2 * (((U : ℂ) ^ z - (L : ℂ) ^ z) / z) := by
          rw [hmpow, ← div_eq_mul_inv (ArithmeticFunction.vonMangoldt m : ℂ) ((m : ℂ) ^ (s + z))]
      _ = _ := by rfl
  have hswap : smoothPrimeSum L U Δ s =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        (-(deriv riemannZeta (s + ((c : ℂ) + (t : ℂ) * Complex.I)) /
            riemannZeta (s + ((c : ℂ) + (t : ℂ) * Complex.I)))) *
        (B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
        intervalPow L U ((c : ℂ) + (t : ℂ) * Complex.I) := by
    let F : ℕ → ℝ → ℂ := fun m t =>
      LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s + ((c : ℂ) + (t : ℂ) * Complex.I)) m *
      (B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
      intervalPow L U ((c : ℂ) + (t : ℂ) * Complex.I)
    have hcongr_m : ∀ m : ℕ,
        (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
          ((step2 Δ (Real.log U - Real.log m) - step2 Δ (Real.log L - Real.log m) : ℝ) : ℂ) =
        (1 / (2 * Real.pi)) * ∫ t : ℝ, F m t := fun m => by
      by_cases hm0 : m = 0
      · subst hm0; simp [F, LSeries.term]
      · exact hterm_eq m (Nat.pos_of_ne_zero hm0)
    change ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
        ((step2 Δ (Real.log U - Real.log m) - step2 Δ (Real.log L - Real.log m) : ℝ) : ℂ) = _
    have h_step1 : ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
        ((step2 Δ (Real.log U - Real.log m) - step2 Δ (Real.log L - Real.log m) : ℝ) : ℂ) =
        ((1 / (2 * Real.pi) : ℂ)) * ∑' m : ℕ, ∫ t : ℝ, F m t := by
      calc _ = ∑' m : ℕ, ((1 / (2 * Real.pi) : ℂ)) * ∫ t : ℝ, F m t := tsum_congr hcongr_m
        _ = ((1 / (2 * Real.pi) : ℂ)) * ∑' m : ℕ, ∫ t : ℝ, F m t := tsum_mul_left
    refine h_step1.trans (congrArg (fun x : ℂ => (1 / (2 * Real.pi) : ℂ) * x) ?_)
    have hΛ_sum : Summable (fun m : ℕ => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) m‖) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num : (1 : ℝ) < (2 : ℂ).re)).norm
    have hker_int : Integrable (fun t : ℝ => (36 * CLU / Δ) * (1 / (1 + |t|) ^ 2)) :=
      integrable_inv_one_add_abs_sq.const_mul _
    have hF_bd : ∀ m t, ‖F m t‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) m‖ *
        ((36 * CLU / Δ) * (1 / (1 + |t|) ^ 2)) := fun m t => by
      dsimp only [F]; rw [norm_mul, norm_mul, norm_pow]
      have ht_le : ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s + ((c : ℂ) + (t : ℂ) * Complex.I)) m‖ ≤
          ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) m‖ := by
        by_cases hm0 : m = 0
        · subst hm0; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hm0, LSeries.term_of_ne_zero hm0, norm_div, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm0),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm0)]
          refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hm0) ?_
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.re_ofNat]
          linarith [hsc_ge]
      set z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
      have hb1 := norm_B1_div_bound hΔ0 hΔc (t := t)
      have hip := intervalPow_norm_bound hL_pos hLU z
      have hzre : z.re = c := by simp [z]
      have hzim : |z.im| = |t| := by simp [z]
      rw [hzre, hzim, max_eq_right (Real.rpow_le_rpow hL_pos.le hLU.le hc_pos.le)] at hip
      have hprod : ‖B1 Δ z‖ ^ 2 * ‖intervalPow L U z‖ ≤ (36 * CLU / Δ) * (1 / (1 + |t|) ^ 2) := by
        calc _ ≤ (6 / (1 + Δ * |t|)) ^ 2 * (CLU / (1 + |t|)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb1 2) hip (norm_nonneg _) (by positivity)
          _ = 36 * CLU / ((1 + Δ * |t|) ^ 2 * (1 + |t|)) := by field_simp; ring
          _ ≤ 36 * CLU / (Δ * (1 + |t|) ^ 2) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              have hA : Δ * (1 + |t|) ≤ (1 + Δ * |t|) ^ 2 := by
                nlinarith [mul_nonneg hΔ0.le (abs_nonneg t), hΔ1]
              have hmul : Δ * (1 + |t|) ^ 2 ≤ (1 + Δ * |t|) ^ 2 * (1 + |t|) :=
                (show Δ * (1 + |t|) ^ 2 = (Δ * (1 + |t|)) * (1 + |t|) by ring).trans_le
                  (mul_le_mul_of_nonneg_right hA (by linarith [abs_nonneg t]))
              linarith
          _ = (36 * CLU / Δ) * (1 / (1 + |t|) ^ 2) := by field_simp
      rw [mul_assoc]
      exact mul_le_mul ht_le hprod (by positivity) (norm_nonneg _)
    have hF_meas : ∀ m, AEStronglyMeasurable (F m) volume := fun m => by
      have hlin : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hB1c : Continuous (fun t : ℝ => (B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2) :=
        (continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := B1 Δ) (f := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I)
            (B1_analyticAt hΔ0 _).continuousAt hlin.continuousAt).pow 2
      have hIPc : Continuous (fun t : ℝ => intervalPow L U ((c : ℂ) + (t : ℂ) * Complex.I)) :=
        continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := intervalPow L U) (f := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I)
            (intervalPow_analyticAt hL_pos hU_pos _).continuousAt hlin.continuousAt
      have hT : Continuous (fun t : ℝ =>
          LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s + ((c : ℂ) + (t : ℂ) * Complex.I)) m) := by
        by_cases hm0 : m = 0
        · subst hm0; simpa [LSeries.term] using continuous_const
        · simp_rw [LSeries.term_of_ne_zero hm0]
          refine continuous_const.div ?_ fun t h0 => by
            have := (Complex.cpow_eq_zero_iff _ _).mp h0; exact absurd (by exact_mod_cast this.1) hm0
          exact Continuous.const_cpow (continuous_const.add hlin) (Or.inl (by simp; exact hm0))
      exact ((hT.mul hB1c).mul hIPc).aestronglyMeasurable
    have hF_int : ∀ m, Integrable (F m) volume := fun m =>
      (hker_int.const_mul _).mono' (hF_meas m) (Filter.Eventually.of_forall (hF_bd m))
    have hF_sum : ∑' m, ∫⁻ t, ‖F m t‖ₑ ≠ ⊤ := by
      have hle : ∀ m, ∫⁻ t, ‖F m t‖ₑ ≤
          ENNReal.ofReal (‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) m‖ *
            ∫ t : ℝ, (36 * CLU / Δ) * (1 / (1 + |t|) ^ 2)) := fun m => by
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hF_int m)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ t : ℝ, ‖F m t‖
            ≤ ∫ t : ℝ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) m‖ *
                ((36 * CLU / Δ) * (1 / (1 + |t|) ^ 2)) :=
              integral_mono (hF_int m).norm (hker_int.const_mul _) (hF_bd m)
          _ = _ := integral_const_mul _ _
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' m : ℕ,
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) m‖ *
          ∫ t : ℝ, (36 * CLU / Δ) * (1 / (1 + |t|) ^ 2))) ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (norm_nonneg _)
        (integral_nonneg fun _ => by positivity)) (hΛ_sum.mul_right _)]
      exact ENNReal.tsum_le_tsum hle
    have hts : (∑' m : ℕ, ∫ t : ℝ, F m t) = ∫ t : ℝ, ∑' m : ℕ, F m t :=
      (MeasureTheory.integral_tsum hF_meas hF_sum).symm
    refine hts.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
    have hre_gt : 1 < (s + ((c : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
    have hsum_t : (∑' m : ℕ, F m t) =
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s + ((c : ℂ) + (t : ℂ) * Complex.I)) *
        (B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
        intervalPow L U ((c : ℂ) + (t : ℂ) * Complex.I) := by
      dsimp only [F]
      rw [tsum_mul_right, tsum_mul_right]; rfl
    dsimp only
    rw [hsum_t, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre_gt]
    ring
  rw [hswap]
  let G : ℂ → ℂ := fun z => (B1 Δ z) ^ 2 * intervalPow L U z
  let r : ℂ := G (1 - s)
  let f : ℂ → ℂ := fun z =>
    if z = 1 - s then -(deriv Z 1 / Z 1) * G (1 - s) + deriv G (1 - s)
    else (-(deriv Z (s + z) / Z (s + z)) + 1 / (s + z - 1)) * G z
  have hf_diff : ∀ z : ℂ, σ1 ≤ z.re → z.re ≤ c → z ≠ 1 - s → DifferentiableAt ℂ f z := by
    intro z h1 _ hne
    have hsz_re : 1 / 2 < (s + z).re := by simp; unfold σ1 at h1; linarith
    have hsz_ne1 : s + z ≠ 1 := fun h => hne (by linear_combination h)
    have hZne : Z (s + z) ≠ 0 := Z_ne_zero_of_rh hRH hsz_re
    have hZan : DifferentiableAt ℂ (fun u => Z (s + u)) z :=
      DifferentiableAt.comp (g := Z) (f := fun u => s + u) z
        (Z_analyticAt (by linarith)).differentiableAt (differentiableAt_id.const_add s)
    have hdZ : DifferentiableAt ℂ (fun u => deriv Z (s + u)) z :=
      DifferentiableAt.comp (g := deriv Z) (f := fun u => s + u) z
        ((Z_analyticAt (by linarith)).deriv).differentiableAt (differentiableAt_id.const_add s)
    have hpart1_a : DifferentiableAt ℂ (fun u => -(deriv Z (s + u) / Z (s + u))) z :=
      (hdZ.div hZan hZne).neg
    have hpart1_b : DifferentiableAt ℂ (fun u => 1 / (s + u - 1)) z :=
      (differentiableAt_const (1 : ℂ)).div ((differentiableAt_id.const_add s).sub_const 1)
        (sub_ne_zero.mpr hsz_ne1)
    have hpart1 : DifferentiableAt ℂ (fun u => -(deriv Z (s + u) / Z (s + u)) + 1 / (s + u - 1)) z :=
      hpart1_a.add hpart1_b
    have hGd : DifferentiableAt ℂ G z :=
      ((B1_analyticAt hΔ0 z).differentiableAt.pow 2).mul
        (intervalPow_analyticAt hL_pos hU_pos z).differentiableAt
    have heq : f =ᶠ[𝓝 z] fun u => (-(deriv Z (s + u) / Z (s + u)) + 1 / (s + u - 1)) * G u := by
      filter_upwards [eventually_ne_nhds hne] with u hu; simp [f, ite_eq_right hu]
    exact (hpart1.mul hGd).congr_of_eventuallyEq heq
  have hres : ContinuousAt (fun z => f z - r / (z - (1 - s))) (1 - s) := by
    have hG_an : AnalyticAt ℂ G (1 - s) :=
      ((B1_analyticAt hΔ0 (1 - s)).pow 2).mul (intervalPow_analyticAt hL_pos hU_pos (1 - s))
    have hslope : ContinuousAt (fun z : ℂ => if z = 1 - s then deriv G (1 - s)
        else (G z - G (1 - s)) / (z - (1 - s))) (1 - s) := by
      have ht_raw := (hasDerivAt_iff_tendsto_slope.mp hG_an.differentiableAt.hasDerivAt)
      have ht' : Tendsto (fun z : ℂ => (G z - G (1 - s)) / (z - (1 - s))) (𝓝[≠] (1 - s)) (𝓝 (deriv G (1 - s))) :=
        ht_raw.congr fun z => by simp [slope_def_field]
      rw [ContinuousAt, ite_eq_left rfl]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      rcases Metric.tendsto_nhdsWithin_nhds.mp ht' ε hε with ⟨δ, hδ, hδ'⟩
      filter_upwards [Metric.ball_mem_nhds (1 - s) hδ] with z hz
      by_cases hz0 : z = 1 - s
      · subst hz0; simp [hε]
      · simp only [ite_eq_right hz0]; exact hδ' hz0 (Metric.mem_ball.mp hz)
    have hZ1 : Z (s + (1 - s)) ≠ 0 := by
      rw [show s + (1 - s) = 1 by ring]; exact Z_ne_zero_of_rh hRH (by norm_num)
    have hZan1 : AnalyticAt ℂ Z (s + (1 - s)) := by
      rw [show s + (1 - s) = 1 by ring]; exact Z_analyticAt (by norm_num)
    have hreg : ContinuousAt (fun z : ℂ => -(deriv Z (s + z) / Z (s + z)) * G z) (1 - s) :=
      ((((hZan1.deriv.differentiableAt.comp (1 - s) (differentiableAt_id.const_add s)).continuousAt.div
        (hZan1.differentiableAt.comp (1 - s) (differentiableAt_id.const_add s)).continuousAt
        hZ1).neg).mul hG_an.continuousAt)
    refine (hreg.add hslope).congr (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z = 1 - s
    · subst hz; simp [f, G, r]
    · simp only [f, G, r, ite_eq_right hz]
      dsimp only [Pi.add_apply]; rw [ite_eq_right hz]
      have hsub : s + z - 1 = z - (1 - s) := by ring
      rw [hsub]; ring
  let M_b : ℝ := (1200 / δ0 ^ 2) * (1 + Real.log (2 + |s.im|)) + 4
  let C_dec : ℝ := (M_b + 1200 / δ0 ^ 2) * 36 * (4 + 2 * Real.log (U / L)) *
    max (U ^ c) (L ^ σ1) / Δ ^ 2
  have hshift := vertical_shift_rect hσ1_lt (1 - s) r
    (by simp [σ1]; linarith) (by simp; linarith) hf_diff hres
    (C := C_dec) (T0 := |s.im| + 2) (by
      have h2_nn : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
      have hU_nn : 0 ≤ Real.log (U / L) := Real.log_nonneg ((one_le_div hL_pos).mpr hLU.le)
      have hM_nn : 0 ≤ max (U ^ c) (L ^ σ1) := le_trans (Real.rpow_nonneg hU_pos.le _) (le_max_left _ _)
      dsimp only [C_dec, M_b]; positivity)
    (by simp) (fun z h1 h2 ht => by
      have hz_ne1s : z ≠ 1 - s := fun he => by
        have := congrArg Complex.im he; simp at this
        rw [this, abs_neg] at ht; linarith
      have hsz_lo : 1 / 2 + δ0 ≤ (s + z).re := by simp; unfold σ1 at h1; linarith
      have hld := logDeriv_Z_bound_of_rh hRH hδ0 (by linarith) hsz_lo (by simp; linarith)
      have hsz_im : |(s + z).im| = |s.im + z.im| := by simp
      have hlog_bd : Real.log (2 + |s.im + z.im|) ≤
          Real.log (2 + |s.im|) + Real.log (2 + |z.im|) := by
        have htri : |s.im + z.im| ≤ |s.im| + |z.im| := abs_add_le _ _
        exact (Real.log_le_log (by linarith [abs_nonneg (s.im + z.im)]) (by linarith)).trans
          (log_two_add_mul_bound (abs_nonneg s.im) (abs_nonneg z.im))
      have hpole : ‖(1 : ℂ) / (s + z - 1)‖ ≤ 4 := by
        rw [norm_div, norm_one]
        have hge : (1 / 4 : ℝ) ≤ ‖s + z - 1‖ := by
          have h1' : |(s + z - 1).im| ≤ ‖s + z - 1‖ := Complex.abs_im_le_norm _
          have him : |z.im| - |s.im| ≤ |s.im + z.im| := by
            have := abs_sub_abs_le_abs_sub z.im (-s.im); simpa [sub_neg_eq_add, add_comm] using this
          simp only [Complex.sub_im, Complex.add_im, Complex.one_im, sub_zero] at h1'
          linarith
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hz_abs : Δ * |z.re| ≤ 1 := by
        have : |z.re| ≤ 4 := abs_le.mpr ⟨by unfold σ1 at h1; linarith, by linarith⟩
        nlinarith
      have hb1' : ‖B1 Δ z‖ ≤ 6 / (1 + Δ * |z.im|) := by
        simpa [Complex.re_add_im z] using norm_B1_div_bound hΔ0 hz_abs (t := z.im)
      have hip := intervalPow_norm_bound hL_pos hLU z
      have hmax_z : max (L ^ z.re) (U ^ z.re) ≤ max (U ^ c) (L ^ σ1) := by
        have h1Uc : (1 : ℝ) ≤ U ^ c := Real.one_le_rpow (by linarith : 1 ≤ U) hc_pos.le
        refine max_le ?_ ?_
        · by_cases hsgn : 0 ≤ z.re
          · exact (Real.rpow_le_rpow hL_pos.le hLU.le hsgn).trans
              ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ U) h2).trans (le_max_left _ _))
          · exact ((Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)).trans h1Uc).trans (le_max_left _ _)
        · by_cases hsgn : 0 ≤ z.re
          · exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ U) h2).trans (le_max_left _ _)
          · exact ((Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ U) (by linarith)).trans h1Uc).trans (le_max_left _ _)
      have hlog_z : Real.log (2 + |z.im|) ≤ 1 + 2 * (1 + |z.im|) := by
        have ha1 : 2 + |z.im| ≤ 2 * (1 + |z.im|) := by linarith [abs_nonneg z.im]
        have := (Real.log_le_log (by linarith [abs_nonneg z.im]) ha1).trans_eq
          (Real.log_mul (by norm_num) (by linarith [abs_nonneg z.im]))
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
          Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + |z.im| by positivity)]
      have hfac1 : ‖-(deriv Z (s + z) / Z (s + z)) + 1 / (s + z - 1)‖ ≤
          (M_b + 1200 / δ0 ^ 2) * (1 + |z.im|) := by
        rw [hsz_im] at hld
        have h1' : ‖-(deriv Z (s + z) / Z (s + z)) + 1 / (s + z - 1)‖ ≤
            (1200 / δ0 ^ 2) * (Real.log (2 + |s.im|) + Real.log (2 + |z.im|)) + 4 := by
          refine (norm_add_le _ _).trans ?_; rw [norm_neg]
          linarith [mul_le_mul_of_nonneg_left hlog_bd (show 0 ≤ 1200 / δ0 ^ 2 by positivity)]
        have hlog_z' : Real.log (2 + |z.im|) ≤ 1 + (1 + |z.im|) := by
          have ha1 : 2 + |z.im| ≤ 2 * (1 + |z.im|) := by linarith [abs_nonneg z.im]
          have := (Real.log_le_log (by linarith [abs_nonneg z.im]) ha1).trans_eq
            (Real.log_mul (by norm_num) (by linarith [abs_nonneg z.im]))
          linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
            Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + |z.im| by positivity)]
        have h2' : (1200 / δ0 ^ 2) * (Real.log (2 + |s.im|) + (1 + (1 + |z.im|))) + 4 ≤
            (M_b + 1200 / δ0 ^ 2) * (1 + |z.im|) := by
          have hMb_nn : 0 ≤ M_b := by
            dsimp only [M_b]
            have : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
            positivity
          have h1Mb : M_b ≤ M_b * (1 + |z.im|) := le_mul_of_one_le_right hMb_nn (by linarith [abs_nonneg z.im])
          have hsplit : (1200 / δ0 ^ 2) * (Real.log (2 + |s.im|) + (1 + (1 + |z.im|))) + 4 =
              M_b + (1200 / δ0 ^ 2) * (1 + |z.im|) := by dsimp only [M_b]; ring
          linarith
        linarith [mul_le_mul_of_nonneg_left hlog_z' (show 0 ≤ 1200 / δ0 ^ 2 by positivity)]
      have hden_bd : 1 / (1 + Δ * |z.im|) ^ 2 ≤ 1 / (Δ ^ 2 * z.im ^ 2) := by
        have hzim_pos : 1 ≤ |z.im| := by linarith [abs_nonneg s.im]
        have hz2 : 0 < z.im ^ 2 := by rw [← sq_abs]; nlinarith
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        rw [← sq_abs z.im]; nlinarith [mul_nonneg hΔ0.le (abs_nonneg z.im)]
      dsimp only [f]; rw [ite_eq_right hz_ne1s, norm_mul, norm_mul, norm_pow]
      have hsq : ‖B1 Δ z‖ ^ 2 ≤ 36 / (1 + Δ * |z.im|) ^ 2 := by
        calc _ ≤ (6 / (1 + Δ * |z.im|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1' 2
          _ = 36 / (1 + Δ * |z.im|) ^ 2 := by field_simp; ring
      have hfac_nn : 0 ≤ (M_b + 1200 / δ0 ^ 2) * (1 + |z.im|) := by
        unfold M_b
        have : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
        positivity
      have hprod := mul_le_mul (mul_le_mul hfac1 hsq (by positivity) hfac_nn)
        (hip.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax_z (by linarith [Real.log_nonneg ((one_le_div hL_pos).mpr hLU.le)]))
          (by positivity))) (norm_nonneg _) (by positivity)
      rw [← mul_assoc]
      refine hprod.trans ?_
      have hcancel : (M_b + 1200 / δ0 ^ 2) * (1 + |z.im|) * (36 / (1 + Δ * |z.im|) ^ 2) *
          ((4 + 2 * Real.log (U / L)) * max (U ^ c) (L ^ σ1) / (1 + |z.im|)) =
          (M_b + 1200 / δ0 ^ 2) * 36 * (4 + 2 * Real.log (U / L)) * max (U ^ c) (L ^ σ1) *
          (1 / (1 + Δ * |z.im|) ^ 2) := by
        have hpos : 1 + |z.im| ≠ 0 := by positivity
        field_simp [hpos]
      rw [hcancel]
      calc _ ≤ (M_b + 1200 / δ0 ^ 2) * 36 * (4 + 2 * Real.log (U / L)) * max (U ^ c) (L ^ σ1) *
              (1 / (Δ ^ 2 * z.im ^ 2)) :=
            mul_le_mul_of_nonneg_left hden_bd (by
              unfold M_b
              have : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
              have : 0 ≤ Real.log (U / L) := Real.log_nonneg ((one_le_div hL_pos).mpr hLU.le)
              have : 0 ≤ max (U ^ c) (L ^ σ1) := le_trans (Real.rpow_nonneg hU_pos.le _) (le_max_left _ _)
              positivity)
        _ = C_dec / z.im ^ 2 := by unfold C_dec; ring)
  have hcongr_c : ∫ t : ℝ, (-(deriv riemannZeta (s + ((c : ℂ) + (t : ℂ) * Complex.I)) /
        riemannZeta (s + ((c : ℂ) + (t : ℂ) * Complex.I)))) *
        (B1 Δ ((c : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
        intervalPow L U ((c : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => by
      have hre : 1 < (s + ((c : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
      have hne1 : s + ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hne1s : (c : ℂ) + (t : ℂ) * Complex.I ≠ 1 - s := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      dsimp only [f]; rw [ite_eq_right hne1s]
      rw [logDeriv_zeta_eq hne1 (Z_ne_zero_of_rh hRH (by linarith))]
      dsimp only [G]; ring)
  have hcongr_1 : ∫ t : ℝ, f ((σ1 : ℂ) + (t : ℂ) * Complex.I) =
      ∫ v : ℝ,
        (-(deriv Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) /
            Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I)) +
          1 / (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - 1)) *
        (B1 Δ (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)) ^ 2 *
        intervalPow L U (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s) := by
    rw [← MeasureTheory.integral_sub_right_eq_self (f := fun v : ℝ =>
        (-(deriv Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) /
            Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I)) +
          1 / (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - 1)) *
        (B1 Δ (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)) ^ 2 *
        intervalPow L U (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)) (-s.im)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have heq : s + ((σ1 : ℂ) + (t : ℂ) * Complex.I) = ((1 / 2 + δ0 : ℝ) : ℂ) + ((t - (-s.im) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [σ1] <;> ring
    have hne1s : (σ1 : ℂ) + (t : ℂ) * Complex.I ≠ 1 - s := fun h => by
      have := congrArg Complex.re h; simp [σ1] at this; linarith
    dsimp only [f]; rw [ite_eq_right hne1s]
    rw [heq, show ((1 / 2 + δ0 : ℝ) : ℂ) + ((t - (-s.im) : ℝ) : ℂ) * Complex.I - s =
        (σ1 : ℂ) + (t : ℂ) * Complex.I by rw [← heq]; ring]
    dsimp only [G]; ring
  rw [hcongr_c, eq_add_of_sub_eq hshift.2.2, hcongr_1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [r, G]
  rw [mul_add, ← mul_assoc, show (1 : ℂ) / (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ)) = 1 by field_simp [hpi],
    one_mul]

set_option maxHeartbeats 800000 in
lemma smoothPrimeSum_error_bound (hRH : RiemannHypothesis) {L U Δ δ0 : ℝ}
    (hL : 2 ≤ L) (hLU : L < U) (hU2 : U ≤ 4 * L) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 3) :
    ‖smoothPrimeSum L U Δ s - (B1 Δ (1 - s)) ^ 2 * intervalPow L U (1 - s)‖ ≤
      (400000 / δ0 ^ 2) * (4 + 2 * Real.log (U / L)) *
      (4 * L ^ (1 / 2 + δ0 - s.re)) * Real.log (2 + Δ⁻¹) *
      (Real.log (2 + |s.im|) + Real.log (2 + Δ⁻¹)) := by
  rw [smoothPrimeSum_formula hRH (by linarith) hLU hΔ0 hΔ1 hδ0 hδ1 hlo hhi, add_sub_cancel_left]
  rw [norm_mul, show ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]]
  have hL_pos : 0 < L := by linarith
  have hU_pos : 0 < U := by linarith
  have hΔre : Δ * |1 / 2 + δ0 - s.re| ≤ 1 := by
    have : |1 / 2 + δ0 - s.re| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hlog_ge : (1 : ℝ) ≤ Real.log (2 + Δ⁻¹) := by
    have h6 : (6 : ℝ) ≤ 2 + Δ⁻¹ := by
      have : (4 : ℝ) ≤ Δ⁻¹ := (le_inv_comm₀ (by norm_num) hΔ0).mpr (by linarith)
      linarith
    have he : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
    exact (show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm).trans_le
      (Real.log_le_log (Real.exp_pos 1) (he.trans h6))
  have hlog_t : (1 / 2 : ℝ) ≤ Real.log (2 + |s.im|) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]))
  have hint_d := int_decay_a hΔ0 hΔ1 s.im
  set K0 := (1208 / δ0 ^ 2) * 36 * (4 + 2 * Real.log (U / L)) * (4 * L ^ (1 / 2 + δ0 - s.re))
  have hpt : ∀ v : ℝ,
      ‖(-(deriv Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) /
            Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I)) +
          1 / (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - 1)) *
        (B1 Δ (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)) ^ 2 *
        intervalPow L U (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)‖ ≤
      K0 * (Real.log (2 + |v|) / ((1 + |v - s.im|) * (1 + Δ * |v - s.im|) ^ 2)) := fun v => by
    set w : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I
    have hld := logDeriv_Z_bound_of_rh hRH hδ0 (by linarith) (s := w) (by simp [w]) (by simp [w]; linarith)
    have hpole : ‖(1 : ℂ) / (w - 1)‖ ≤ 4 := by
      rw [norm_div, norm_one]
      have : (1 / 4 : ℝ) ≤ ‖w - 1‖ := by
        have hre_le := Complex.abs_re_le_norm (w - 1)
        have hre_eq : (w - 1).re = δ0 - 1 / 2 := by
          rw [Complex.sub_re, show w.re = 1 / 2 + δ0 by simp [w], Complex.one_re]; ring
        rw [hre_eq, abs_of_nonpos (by linarith)] at hre_le; linarith
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hlogv : (1 / 2 : ℝ) ≤ Real.log (2 + |v|) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by linarith [abs_nonneg v]))
    have hf1 : ‖-(deriv Z w / Z w) + 1 / (w - 1)‖ ≤ (1208 / δ0 ^ 2) * Real.log (2 + |v|) := by
      refine (norm_add_le _ _).trans ?_; rw [norm_neg]
      have hwim : |w.im| = |v| := by simp [w]
      rw [hwim] at hld
      have h4 : 4 ≤ (8 / δ0 ^ 2) * Real.log (2 + |v|) := by
        have hinv : (1 : ℝ) ≤ 1 / δ0 ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
        have h8 : (8 : ℝ) ≤ 8 / δ0 ^ 2 := by
          calc (8 : ℝ) = 8 * 1 := by ring
            _ ≤ 8 * (1 / δ0 ^ 2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
            _ = 8 / δ0 ^ 2 := by ring
        calc (4 : ℝ) = 8 * (1 / 2) := by norm_num
          _ ≤ (8 / δ0 ^ 2) * Real.log (2 + |v|) := mul_le_mul h8 hlogv (by norm_num) (by positivity)
      have hadd : (1200 / δ0 ^ 2) * Real.log (2 + |v|) + (8 / δ0 ^ 2) * Real.log (2 + |v|) =
          (1208 / δ0 ^ 2) * Real.log (2 + |v|) := by ring
      linarith
    have hw_sub : w - s = ((1 / 2 + δ0 - s.re : ℝ) : ℂ) + ((v - s.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [w]
      · simp [w]
    have hb1 : ‖B1 Δ (w - s)‖ ^ 2 ≤ 36 / (1 + Δ * |v - s.im|) ^ 2 := by
      rw [hw_sub]
      calc _ ≤ (6 / (1 + Δ * |v - s.im|)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_B1_div_bound hΔ0 hΔre) 2
        _ = 36 / (1 + Δ * |v - s.im|) ^ 2 := by field_simp; ring
    have hip := intervalPow_norm_bound hL_pos hLU (w - s)
    have hws_re : (w - s).re = 1 / 2 + δ0 - s.re := by simp [w]
    have hws_im : |(w - s).im| = |v - s.im| := by simp [w]
    have hmax_le : max (L ^ (1 / 2 + δ0 - s.re)) (U ^ (1 / 2 + δ0 - s.re)) ≤ 4 * L ^ (1 / 2 + δ0 - s.re) := by
      refine max_le (by linarith [Real.rpow_nonneg hL_pos.le (1 / 2 + δ0 - s.re)]) ?_
      by_cases hsgn : 0 ≤ 1 / 2 + δ0 - s.re
      · have h1 := Real.rpow_le_rpow hU_pos.le hU2 hsgn
        rw [Real.mul_rpow (by norm_num) hL_pos.le] at h1
        have h4 : (4 : ℝ) ^ (1 / 2 + δ0 - s.re) ≤ 4 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) (by linarith : 1/2 + δ0 - s.re ≤ 1)
        exact h1.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hL_pos.le _))
      · exact (Real.rpow_le_rpow_of_nonpos hL_pos hLU.le (by linarith)).trans
          (by linarith [Real.rpow_nonneg hL_pos.le (1 / 2 + δ0 - s.re)])
    rw [hws_re, hws_im] at hip
    have hip' : ‖intervalPow L U (w - s)‖ ≤
        (4 + 2 * Real.log (U / L)) * (4 * L ^ (1 / 2 + δ0 - s.re)) / (1 + |v - s.im|) :=
      hip.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax_le
          (by linarith [Real.log_nonneg ((one_le_div hL_pos).mpr hLU.le)]))
        (by positivity))
    rw [norm_mul, norm_mul, norm_pow]
    calc _ ≤ ((1208 / δ0 ^ 2) * Real.log (2 + |v|)) * (36 / (1 + Δ * |v - s.im|) ^ 2) *
            ((4 + 2 * Real.log (U / L)) * (4 * L ^ (1 / 2 + δ0 - s.re)) / (1 + |v - s.im|)) := by
          refine mul_le_mul (mul_le_mul hf1 hb1 (by positivity) (by positivity)) hip' (norm_nonneg _) (by positivity)
      _ = K0 * (Real.log (2 + |v|) / ((1 + |v - s.im|) * (1 + Δ * |v - s.im|) ^ 2)) := by
          unfold K0; field_simp
  have hint_norm : Integrable (fun v : ℝ =>
      ‖(-(deriv Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) /
            Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I)) +
          1 / (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - 1)) *
        (B1 Δ (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)) ^ 2 *
        intervalPow L U (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)‖) := by
    have hcont : Continuous (fun v : ℝ =>
        (-(deriv Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) /
              Z ((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I)) +
            1 / (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - 1)) *
          (B1 Δ (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)) ^ 2 *
          intervalPow L U (((1 / 2 + δ0 : ℝ) + (v : ℂ) * Complex.I) - s)) := by
      rw [continuous_iff_continuousAt]; intro v
      set w : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I
      have hZne : Z w ≠ 0 := Z_ne_zero_of_rh hRH (by simp [w]; linarith)
      have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr fun h => by have := congrArg Complex.re h; simp [w] at this; linarith
      have hline : ContinuousAt (fun t : ℝ => ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) v :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have h1 : ContinuousAt (fun t : ℝ => -(deriv Z (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          Z (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
          1 / ((((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) v :=
        ((((Z_analyticAt (by simp [w]; linarith)).deriv.continuousAt.comp hline).div
          ((Z_analyticAt (by simp [w]; linarith)).continuousAt.comp hline) hZne).neg).add
          (continuousAt_const.div (hline.sub continuousAt_const) hw1)
      have hsub : ContinuousAt (fun t : ℝ => ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I - s) v :=
        hline.sub continuousAt_const
      have h2 : ContinuousAt (fun t : ℝ => (B1 Δ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I - s)) ^ 2) v :=
        (ContinuousAt.comp (g := B1 Δ)
          (f := fun t : ℝ => ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I - s)
          (B1_analyticAt hΔ0 (w - s)).continuousAt hsub).pow 2
      have h3 : ContinuousAt (fun t : ℝ => intervalPow L U (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I - s)) v :=
        ContinuousAt.comp (g := intervalPow L U)
          (f := fun t : ℝ => ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I - s)
          (intervalPow_analyticAt hL_pos hU_pos (w - s)).continuousAt hsub
      exact (h1.mul h2).mul h3
    exact ((hint_d.1.const_mul K0).mono' hcont.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hpt v))
  have hK0_nn : 0 ≤ K0 := by
    unfold K0
    exact mul_nonneg (mul_nonneg (by positivity)
      (by linarith [Real.log_nonneg ((one_le_div hL_pos).mpr hLU.le)]))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hL_pos.le (1 / 2 + δ0 - s.re)))
  calc 1 / (2 * Real.pi) * ‖∫ v : ℝ, _‖
      ≤ 1 / (2 * Real.pi) * ∫ v : ℝ, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ 1 / (2 * Real.pi) * (K0 * (16 * Real.log (2 + Δ⁻¹) * (Real.log (2 + |s.im|) + Real.log (2 + Δ⁻¹)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∫ v : ℝ, K0 * (Real.log (2 + |v|) / ((1 + |v - s.im|) * (1 + Δ * |v - s.im|) ^ 2)) :=
              integral_mono hint_norm (hint_d.1.const_mul K0) hpt
          _ = K0 * ∫ v : ℝ, _ := integral_const_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hint_d.2 hK0_nn
    _ ≤ (400000 / δ0 ^ 2) * (4 + 2 * Real.log (U / L)) *
          (4 * L ^ (1 / 2 + δ0 - s.re)) * Real.log (2 + Δ⁻¹) *
          (Real.log (2 + |s.im|) + Real.log (2 + Δ⁻¹)) := by
        have hpi : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hfac : 1 / (2 * Real.pi) * (1208 * 36 * 16) ≤ 400000 := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
        have hrest_nn : 0 ≤ (4 + 2 * Real.log (U / L)) * (4 * L ^ (1 / 2 + δ0 - s.re)) *
            Real.log (2 + Δ⁻¹) * (Real.log (2 + |s.im|) + Real.log (2 + Δ⁻¹)) / δ0 ^ 2 := by
          have : 0 ≤ Real.log (U / L) := Real.log_nonneg ((one_le_div hL_pos).mpr hLU.le)
          positivity
        have hlhs : 1 / (2 * Real.pi) * (K0 * (16 * Real.log (2 + Δ⁻¹) * (Real.log (2 + |s.im|) + Real.log (2 + Δ⁻¹)))) =
            (1 / (2 * Real.pi) * (1208 * 36 * 16)) *
            ((4 + 2 * Real.log (U / L)) * (4 * L ^ (1 / 2 + δ0 - s.re)) *
              Real.log (2 + Δ⁻¹) * (Real.log (2 + |s.im|) + Real.log (2 + Δ⁻¹)) / δ0 ^ 2) := by
          unfold K0; ring
        rw [hlhs]
        calc _ ≤ 400000 * ((4 + 2 * Real.log (U / L)) * (4 * L ^ (1 / 2 + δ0 - s.re)) *
                Real.log (2 + Δ⁻¹) * (Real.log (2 + |s.im|) + Real.log (2 + Δ⁻¹)) / δ0 ^ 2) :=
              mul_le_mul_of_nonneg_right hfac hrest_nn
          _ = _ := by ring

end BH04
end
