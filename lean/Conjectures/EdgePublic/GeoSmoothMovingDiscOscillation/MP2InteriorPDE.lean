import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Interior

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Gauge-invariant PDE consequence of `first_var_P` for rescaled fields on `ball 0 R`:
    given `div A = 0` on `ball 0 R`, we get the pointwise real & imaginary GL PDEs:
    `Δ u = -2 (a v_x + b v_y) + (a² + b²) u - (1/2) (1 - u² - v²) u`,
    `Δ v =  2 (a u_x + b u_y) + (a² + b²) v - (1/2) (1 - u² - v²) v`. -/
lemma gl_pde_of_weak_coulomb {R : ℝ} (hR : 0 < R)
    {u v a b : ℂ → ℝ}
    (hu : ContDiff ℝ smTop u) (hv : ContDiff ℝ smTop v)
    (ha : ContDiff ℝ smTop a) (hb : ContDiff ℝ smTop b)
    (hdiv : ∀ w ∈ Metric.ball (0 : ℂ) R, dx a w + dy b w = 0)
    (hweak : ∀ V : ℂ → ℂ, ContDiff ℝ smTop V → HasCompactSupport V →
      tsupport V ⊆ Metric.ball (0 : ℂ) R →
      let P : ℂ → ℂ := fun w => (u w : ℂ) + Complex.I * (v w : ℂ)
      let W : Field := (P, a, b)
      let V' : Field := (V, a, b)
      ∫ w in Metric.ball (0 : ℂ) R,
        ((covX W w * starRingEnd ℂ (covX V' w)).re +
         (covY W w * starRingEnd ℂ (covY V' w)).re -
         (1 / 2) * (1 - ‖P w‖ ^ 2) * (P w * starRingEnd ℂ (V w)).re) = 0) :
    ∀ w ∈ Metric.ball (0 : ℂ) R,
      dx (dx u) w + dy (dy u) w =
        -2 * (a w * dx v w + b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
        (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w ∧
      dx (dx v) w + dy (dy v) w =
        2 * (a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
        (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w := by
  let P : ℂ → ℂ := fun w => (u w : ℂ) + Complex.I * (v w : ℂ)
  have hP_cd : ContDiff ℝ smTop P :=
    (Complex.ofRealCLM.contDiff.comp hu).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hv))
  have hcov_re_im : ∀ (p q : ℂ → ℝ), ContDiff ℝ smTop p → ContDiff ℝ smTop q → ∀ w,
      let Z : Field := (fun z => (p z : ℂ) + Complex.I * (q z : ℂ), a, b)
      (covX Z w).re = dx p w + a w * q w ∧
      (covX Z w).im = dx q w - a w * p w ∧
      (covY Z w).re = dy p w + b w * q w ∧
      (covY Z w).im = dy q w - b w * p w := fun p q hp hq w => by
    have hdx_Z : deriv (fun t : ℝ => (p (w + (t : ℂ)) : ℂ) + Complex.I * (q (w + (t : ℂ)) : ℂ)) 0 =
        (dx p w : ℂ) + Complex.I * (dx q w : ℂ) := by
      have h1 : HasDerivAt (fun t : ℝ => (p (w + (t : ℂ)) : ℂ)) (dx p w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_x_comp (hp.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hp.differentiable smTop_ne_zero w)).symm)
      have h2 : HasDerivAt (fun t : ℝ => (q (w + (t : ℂ)) : ℂ)) (dx q w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_x_comp (hq.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hq.differentiable smTop_ne_zero w)).symm)
      exact (h1.add (h2.const_mul Complex.I)).deriv
    have hdy_Z : deriv (fun t : ℝ => (p (w + Complex.I * (t : ℂ)) : ℂ) + Complex.I * (q (w + Complex.I * (t : ℂ)) : ℂ)) 0 =
        (dy p w : ℂ) + Complex.I * (dy q w : ℂ) := by
      have h1 : HasDerivAt (fun t : ℝ => (p (w + Complex.I * (t : ℂ)) : ℂ)) (dy p w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_y_comp (hp.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hp.differentiable smTop_ne_zero w)).symm)
      have h2 : HasDerivAt (fun t : ℝ => (q (w + Complex.I * (t : ℂ)) : ℂ)) (dy q w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_y_comp (hq.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hq.differentiable smTop_ne_zero w)).symm)
      exact (h1.add (h2.const_mul Complex.I)).deriv
    dsimp only [covX, covY]
    rw [hdx_Z, hdy_Z]
    refine ⟨by simp, by simp, by simp, by simp⟩
  -- For any real `φ ∈ C_c^∞(ball 0 R)`, test with `V = φ` (real part) and `V = i φ` (imag part)!
  have hfund : ∀ F : ℂ → ℝ, Continuous F →
      (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : ℂ) R → ∫ w : ℂ, F w * φ w = 0) →
      ∀ w ∈ Metric.ball (0 : ℂ) R, F w = 0 := fun F hFc h0 w₀ hw₀ => by
    by_contra hne
    have hpos : 0 < |F w₀| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.mp hFc.continuousAt (|F w₀| / 2) (half_pos hpos)
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w₀ hw₀
    let r₂ := min δ ρ / 2
    have hr₂_pos : 0 < r₂ := by positivity
    let φ : ℂ → ℝ := fun z => radCut (r₂ / 2) r₂ (z - w₀)
    have hφ_cd : ContDiff ℝ smTop φ := (contDiff_radCut _ _).comp (contDiff_id.sub contDiff_const)
    have hφ_ts : tsupport φ ⊆ Metric.closedBall w₀ r₂ := by
      refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
      by_contra hn
      have hge : r₂ ≤ ‖z - w₀‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hn)).le
      exact hz (radCut_zero_of_ge (by positivity) (by linarith only [hr₂_pos]) hge)
    have hφ_sub : tsupport φ ⊆ Metric.ball (0 : ℂ) R :=
      hφ_ts.trans fun z hz => hρsub (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by
        dsimp [r₂]; linarith only [min_le_right δ ρ, hρ, hδ]))
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w₀ r₂)
        ((subset_tsupport φ).trans hφ_ts)
    have hI := h0 φ hφ_cd hφ_cs hφ_sub
    have hφ_nn : ∀ z, 0 ≤ φ z := fun z => (radCut_mem_Icc _ _ _).1
    have hφ_eq1 : ∀ z ∈ Metric.closedBall w₀ (r₂ / 2), φ z = 1 := fun z hz =>
      radCut_one_of_le (by positivity) (by linarith only [hr₂_pos])
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    have hsign : ∀ s : ℝ, (s = 1 ∨ s = -1) → (∀ z ∈ Metric.closedBall w₀ r₂, |F w₀| / 2 ≤ s * F z) → False :=
      fun s hs hbd => by
        have hint : Integrable (fun z => s * (F z * φ z)) :=
          ((continuous_const.mul (hFc.mul hφ_cd.continuous)).integrable_of_hasCompactSupport
            ((hφ_cs.mul_left).comp_left (mul_zero s)))
        have hzero : ∫ z : ℂ, s * (F z * φ z) = 0 := by rw [integral_const_mul, hI, mul_zero]
        have hlo : (volume (Metric.closedBall w₀ (r₂ / 2))).toReal * (|F w₀| / 2) ≤
            ∫ z : ℂ, s * (F z * φ z) := by
          calc (volume (Metric.closedBall w₀ (r₂ / 2))).toReal * (|F w₀| / 2)
              = ∫ _z in Metric.closedBall w₀ (r₂ / 2), |F w₀| / 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real]
            _ ≤ ∫ z in Metric.closedBall w₀ (r₂ / 2), s * (F z * φ z) :=
                setIntegral_mono_on (integrableOn_const (measure_closedBall_lt_top (x := w₀) (r := r₂ / 2)).ne)
                  hint.integrableOn measurableSet_closedBall fun z hz => by
                    rw [hφ_eq1 z hz, mul_one]
                    exact hbd z (Metric.closedBall_subset_closedBall (by linarith only [hr₂_pos]) hz)
            _ ≤ ∫ z : ℂ, s * (F z * φ z) := by
                refine setIntegral_le_integral hint (Filter.Eventually.of_forall fun z => ?_)
                by_cases hm : z ∈ Metric.closedBall w₀ r₂
                · have hnn1 : 0 ≤ |F w₀| / 2 * φ z := mul_nonneg (by linarith only [hpos]) (hφ_nn z)
                  have hle1 : |F w₀| / 2 * φ z ≤ s * F z * φ z := mul_le_mul_of_nonneg_right (hbd z hm) (hφ_nn z)
                  show 0 ≤ s * (F z * φ z); linarith only [hnn1, hle1]
                · have : φ z = 0 := by by_contra h'; exact hm (hφ_ts (subset_tsupport φ h'))
                  simp [this]
        have hvp : 0 < (volume (Metric.closedBall w₀ (r₂ / 2))).toReal :=
          ENNReal.toReal_pos (lt_of_lt_of_le (Metric.measure_ball_pos volume w₀ (half_pos hr₂_pos))
            (measure_mono Metric.ball_subset_closedBall)).ne' (measure_closedBall_lt_top (x := w₀) (r := r₂ / 2)).ne
        linarith only [hlo, hzero, mul_pos hvp (half_pos hpos)]
    by_cases hfp : 0 < F w₀
    · refine hsign 1 (Or.inl rfl) fun z hz => ?_
      have hd : dist z w₀ < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp [r₂]; linarith only [min_le_left δ ρ, hδ, hρ])
      have h1 := hδp hd; rw [Real.dist_eq, abs_of_pos hfp] at h1
      rw [one_mul, abs_of_pos hfp]; linarith only [(abs_lt.mp h1).1]
    · have hfn : F w₀ < 0 := lt_of_le_of_ne (not_lt.mp hfp) hne
      refine hsign (-1) (Or.inr rfl) fun z hz => ?_
      have hd : dist z w₀ < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp [r₂]; linarith only [min_le_left δ ρ, hδ, hρ])
      have h1 := hδp hd; rw [Real.dist_eq, abs_of_neg hfn] at h1
      rw [neg_one_mul, abs_of_neg hfn]; linarith only [(abs_lt.mp h1).2]
  -- Helper: IBP identity for `u, v, a, b` against real `φ ∈ C_c^∞(ball 0 R)`
  have hreal_test : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : ℂ) R →
      ∫ w : ℂ, (-(dx (dx u) w + dy (dy u) w) - 2 * (a w * dx v w + b w * dy v w) +
        (a w ^ 2 + b w ^ 2) * u w - (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w) * φ w = 0 := by
    intro φ hφ hφ_cs hφ_sub
    have h0 := hweak (fun w => (φ w : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)
      (hφ_cs.comp_left Complex.ofReal_zero)
      ((closure_minimal (s := Function.support fun w => (φ w : ℂ)) (fun w hw => subset_tsupport φ fun h => hw (by simp [h])) (isClosed_tsupport φ)).trans hφ_sub)
    dsimp only at h0
    have hrew_int : ∫ w in Metric.ball (0 : ℂ) R,
        ((covX (P, a, b) w * starRingEnd ℂ (covX (fun z => (φ z : ℂ), a, b) w)).re +
         (covY (P, a, b) w * starRingEnd ℂ (covY (fun z => (φ z : ℂ), a, b) w)).re -
         (1 / 2) * (1 - ‖P w‖ ^ 2) * (P w * starRingEnd ℂ (φ w : ℂ)).re) =
        ∫ w : ℂ, ((dx u w + a w * v w) * dx φ w + (dy u w + b w * v w) * dy φ w +
          ((-a w * dx v w - b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
           (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w) * φ w) := by
      have hpt : ∀ w : ℂ,
          ((covX (P, a, b) w * starRingEnd ℂ (covX (fun z => (φ z : ℂ), a, b) w)).re +
           (covY (P, a, b) w * starRingEnd ℂ (covY (fun z => (φ z : ℂ), a, b) w)).re -
           (1 / 2) * (1 - ‖P w‖ ^ 2) * (P w * starRingEnd ℂ (φ w : ℂ)).re) =
          ((dx u w + a w * v w) * dx φ w + (dy u w + b w * v w) * dy φ w +
           ((-a w * dx v w - b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
            (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w) * φ w) := fun w => by
        obtain ⟨hx1, hx2, hy1, hy2⟩ := hcov_re_im u v hu hv w
        obtain ⟨fx1, fx2, fy1, fy2⟩ := hcov_re_im φ (fun _ => 0) hφ contDiff_const w
        simp only [Complex.ofReal_zero, mul_zero, add_zero] at fx1 fx2 fy1 fy2
        have hd0x : dx (fun _ : ℂ => (0 : ℝ)) w = 0 := by simp [dx, deriv_const]
        have hd0y : dy (fun _ : ℂ => (0 : ℝ)) w = 0 := by simp [dy, deriv_const]
        have hPn : ‖P w‖ ^ 2 = u w ^ 2 + v w ^ 2 := by
          dsimp [P]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [hPn, Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.conj_re, Complex.conj_im, Complex.conj_re, Complex.conj_im]
        rw [show (covX (P, a, b) w).re = dx u w + a w * v w from hx1,
            show (covX (P, a, b) w).im = dx v w - a w * u w from hx2,
            show (covY (P, a, b) w).re = dy u w + b w * v w from hy1,
            show (covY (P, a, b) w).im = dy v w - b w * u w from hy2,
            fx1, fx2, fy1, fy2, hd0x, hd0y]
        simp only [P, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ => hpt w]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have hev : φ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hw (hφ_sub hm)
      have hφ0 : φ w = 0 := by by_contra hn; exact hw (hφ_sub (subset_tsupport φ hn))
      simp [hφ0, dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev]
    rw [show ∫ w in Metric.ball (0 : ℂ) R, _ = _ from hrew_int] at h0
    -- Apply `ibp_x_univ` and `ibp_y_univ`!
    have hix := ibp_x_univ hφ (hu.add (ha.mul hv)) hφ_cs
    have hiy := ibp_y_univ hφ (hu.add (hb.mul hv)) hφ_cs
    have hi1 : Integrable (fun w => (dx u w + a w * v w) * dx φ w) :=
      (((contDiff_dx hu).add (ha.mul hv)).continuous.mul (contDiff_dx hφ).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_dx hφ_cs).mul_left
    have hi2 : Integrable (fun w => (dy u w + b w * v w) * dy φ w) :=
      (((contDiff_dy hu).add (hb.mul hv)).continuous.mul (contDiff_dy hφ).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_dy hφ_cs).mul_left
    have hrest_cd : ContDiff ℝ smTop (fun w => (-a w * dx v w - b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
        (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w) :=
      ((((ha.neg.mul (contDiff_dx hv)).sub (hb.mul (contDiff_dy hv))).add
        (((ha.pow 2).add (hb.pow 2)).mul hu)).sub
        ((contDiff_const.mul ((contDiff_const.sub (hu.pow 2)).sub (hv.pow 2))).mul hu))
    have hi3 : Integrable (fun w => ((-a w * dx v w - b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
        (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w) * φ w) :=
      (hrest_cd.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
    have hix' : ∫ w, (dx u w + a w * v w) * dx φ w = -∫ w, dx (fun z => dx u z + a z * v z) w * φ w := by
      have hix1 := ibp_x_univ hφ ((contDiff_dx hu).add (ha.mul hv)) hφ_cs
      have hc1 : (fun w => (dx u w + a w * v w) * dx φ w) = fun w => dx φ w * (dx u w + a w * v w) := funext fun w => mul_comm _ _
      have hc2 : (fun w => dx (fun z => dx u z + a z * v z) w * φ w) = fun w => φ w * dx (fun z => dx u z + a z * v z) w := funext fun w => mul_comm _ _
      rw [hc1, hc2]; linarith only [hix1]
    have hiy' : ∫ w, (dy u w + b w * v w) * dy φ w = -∫ w, dy (fun z => dy u z + b z * v z) w * φ w := by
      have hiy1 := ibp_y_univ hφ ((contDiff_dy hu).add (hb.mul hv)) hφ_cs
      have hc1 : (fun w => (dy u w + b w * v w) * dy φ w) = fun w => dy φ w * (dy u w + b w * v w) := funext fun w => mul_comm _ _
      have hc2 : (fun w => dy (fun z => dy u z + b z * v z) w * φ w) = fun w => φ w * dy (fun z => dy u z + b z * v z) w := funext fun w => mul_comm _ _
      rw [hc1, hc2]; linarith only [hiy1]
    have hs1 := integral_add (μ := volume) (hi1.add hi2) hi3
    have hs2 := integral_add (μ := volume) hi1 hi2
    dsimp only [Pi.add_apply] at hs1 hs2
    have hcomb : ∫ w, (-(dx (fun z => dx u z + a z * v z) w) - dy (fun z => dy u z + b z * v z) w +
        ((-a w * dx v w - b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
         (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w)) * φ w = 0 := by
      have hia : Integrable (fun w => dx (fun z => dx u z + a z * v z) w * φ w) :=
        ((contDiff_dx ((contDiff_dx hu).add (ha.mul hv))).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
      have hib : Integrable (fun w => dy (fun z => dy u z + b z * v z) w * φ w) :=
        ((contDiff_dy ((contDiff_dy hu).add (hb.mul hv))).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
      have hrw : (fun w => (-(dx (fun z => dx u z + a z * v z) w) - dy (fun z => dy u z + b z * v z) w +
          ((-a w * dx v w - b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
           (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w)) * φ w) =
          fun w => (-(dx (fun z => dx u z + a z * v z) w * φ w) - dy (fun z => dy u z + b z * v z) w * φ w) +
          ((-a w * dx v w - b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
           (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w) * φ w := funext fun w => by ring
      rw [hrw]
      have ha1 := integral_add (μ := volume) (hia.neg.sub hib) hi3
      have ha2 := integral_sub (μ := volume) hia.neg hib
      have ha3 := integral_neg (μ := volume) (fun w => dx (fun z => dx u z + a z * v z) w * φ w)
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at ha1 ha2 ha3
      linarith only [h0, hs1, hs2, hix', hiy', ha1, ha2, ha3]
    convert hcomb using 2; ext w
    by_cases hm : w ∈ Metric.ball (0 : ℂ) R
    · have hdx_a : dx (fun z => dx u z + a z * v z) w = dx (dx u) w + dx (fun z => a z * v z) w := by
        dsimp [dx]; exact (((hasDerivAt_x_comp ((contDiff_dx hu).differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv ((contDiff_dx hu).differentiable smTop_ne_zero w)).symm).add
          ((hasDerivAt_x_comp ((ha.mul hv).differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv ((ha.mul hv).differentiable smTop_ne_zero w)).symm)).deriv
      have hdy_a : dy (fun z => dy u z + b z * v z) w = dy (dy u) w + dy (fun z => b z * v z) w := by
        dsimp [dy]; exact (((hasDerivAt_y_comp ((contDiff_dy hu).differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv ((contDiff_dy hu).differentiable smTop_ne_zero w)).symm).add
          ((hasDerivAt_y_comp ((hb.mul hv).differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv ((hb.mul hv).differentiable smTop_ne_zero w)).symm)).deriv
      rw [hdx_a, hdy_a, EL.dx_mul ha hv w, EL.dy_mul hb hv w]
      have hd0 := hdiv w hm
      congr 1; linear_combination v w * hd0
    · have : φ w = 0 := by by_contra hn; exact hm (hφ_sub (subset_tsupport φ hn))
      simp [this]
  have himag_test : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : ℂ) R →
      ∫ w : ℂ, (-(dx (dx v) w + dy (dy v) w) + 2 * (a w * dx u w + b w * dy u w) +
        (a w ^ 2 + b w ^ 2) * v w - (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w) * φ w = 0 := by
    intro φ hφ hφ_cs hφ_sub
    have h0 := hweak (fun w => Complex.I * (φ w : ℂ)) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ))
      (hφ_cs.comp_left (g := fun r : ℝ => Complex.I * (r : ℂ)) (by simp))
      ((closure_minimal (s := Function.support fun w => Complex.I * (φ w : ℂ)) (fun w hw => subset_tsupport φ (fun hf => hw (by simp [hf]))) (isClosed_tsupport φ)).trans hφ_sub)
    dsimp only at h0
    -- Identical calculation to `hreal_test` with `V = i φ`!
    have hrew_int : ∫ w in Metric.ball (0 : ℂ) R,
        ((covX (P, a, b) w * starRingEnd ℂ (covX (fun z => Complex.I * (φ z : ℂ), a, b) w)).re +
         (covY (P, a, b) w * starRingEnd ℂ (covY (fun z => Complex.I * (φ z : ℂ), a, b) w)).re -
         (1 / 2) * (1 - ‖P w‖ ^ 2) * (P w * starRingEnd ℂ (Complex.I * (φ w : ℂ))).re) =
        ∫ w : ℂ, ((dx v w - a w * u w) * dx φ w + (dy v w - b w * u w) * dy φ w +
          ((a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
           (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w) * φ w) := by
      have hpt : ∀ w : ℂ,
          ((covX (P, a, b) w * starRingEnd ℂ (covX (fun z => Complex.I * (φ z : ℂ), a, b) w)).re +
           (covY (P, a, b) w * starRingEnd ℂ (covY (fun z => Complex.I * (φ z : ℂ), a, b) w)).re -
           (1 / 2) * (1 - ‖P w‖ ^ 2) * (P w * starRingEnd ℂ (Complex.I * (φ w : ℂ))).re) =
          ((dx v w - a w * u w) * dx φ w + (dy v w - b w * u w) * dy φ w +
           ((a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
            (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w) * φ w) := fun w => by
        obtain ⟨hx1, hx2, hy1, hy2⟩ := hcov_re_im u v hu hv w
        obtain ⟨fx1, fx2, fy1, fy2⟩ := hcov_re_im (fun _ => 0) φ contDiff_const hφ w
        simp only [Complex.ofReal_zero, zero_add] at fx1 fx2 fy1 fy2
        have hd0x : dx (fun _ : ℂ => (0 : ℝ)) w = 0 := by simp [dx, deriv_const]
        have hd0y : dy (fun _ : ℂ => (0 : ℝ)) w = 0 := by simp [dy, deriv_const]
        have hPn : ‖P w‖ ^ 2 = u w ^ 2 + v w ^ 2 := by
          dsimp [P]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [hPn, Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.conj_re, Complex.conj_im, Complex.conj_re, Complex.conj_im]
        rw [show (covX (P, a, b) w).re = dx u w + a w * v w from hx1,
            show (covX (P, a, b) w).im = dx v w - a w * u w from hx2,
            show (covY (P, a, b) w).re = dy u w + b w * v w from hy1,
            show (covY (P, a, b) w).im = dy v w - b w * u w from hy2,
            fx1, fx2, fy1, fy2, hd0x, hd0y]
        simp only [P, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ => hpt w]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have hev : φ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hw (hφ_sub hm)
      have hφ0 : φ w = 0 := by by_contra hn; exact hw (hφ_sub (subset_tsupport φ hn))
      simp [hφ0, dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev]
    rw [show ∫ w in Metric.ball (0 : ℂ) R, _ = _ from hrew_int] at h0
    have hix := ibp_x_univ hφ (hv.sub (ha.mul hu)) hφ_cs
    have hiy := ibp_y_univ hφ (hv.sub (hb.mul hu)) hφ_cs
    have hi1 : Integrable (fun w => (dx v w - a w * u w) * dx φ w) :=
      (((contDiff_dx hv).sub (ha.mul hu)).continuous.mul (contDiff_dx hφ).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_dx hφ_cs).mul_left
    have hi2 : Integrable (fun w => (dy v w - b w * u w) * dy φ w) :=
      (((contDiff_dy hv).sub (hb.mul hu)).continuous.mul (contDiff_dy hφ).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_dy hφ_cs).mul_left
    have hrest_cd : ContDiff ℝ smTop (fun w => (a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
        (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w) :=
      ((((ha.mul (contDiff_dx hu)).add (hb.mul (contDiff_dy hu))).add
        (((ha.pow 2).add (hb.pow 2)).mul hv)).sub
        ((contDiff_const.mul ((contDiff_const.sub (hu.pow 2)).sub (hv.pow 2))).mul hv))
    have hi3 : Integrable (fun w => ((a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
        (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w) * φ w) :=
      (hrest_cd.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
    have hix' : ∫ w, (dx v w - a w * u w) * dx φ w = -∫ w, dx (fun z => dx v z - a z * u z) w * φ w := by
      have hix1 := ibp_x_univ hφ ((contDiff_dx hv).sub (ha.mul hu)) hφ_cs
      have hc1 : (fun w => (dx v w - a w * u w) * dx φ w) = fun w => dx φ w * (dx v w - a w * u w) := funext fun w => mul_comm _ _
      have hc2 : (fun w => dx (fun z => dx v z - a z * u z) w * φ w) = fun w => φ w * dx (fun z => dx v z - a z * u z) w := funext fun w => mul_comm _ _
      rw [hc1, hc2]; linarith only [hix1]
    have hiy' : ∫ w, (dy v w - b w * u w) * dy φ w = -∫ w, dy (fun z => dy v z - b z * u z) w * φ w := by
      have hiy1 := ibp_y_univ hφ ((contDiff_dy hv).sub (hb.mul hu)) hφ_cs
      have hc1 : (fun w => (dy v w - b w * u w) * dy φ w) = fun w => dy φ w * (dy v w - b w * u w) := funext fun w => mul_comm _ _
      have hc2 : (fun w => dy (fun z => dy v z - b z * u z) w * φ w) = fun w => φ w * dy (fun z => dy v z - b z * u z) w := funext fun w => mul_comm _ _
      rw [hc1, hc2]; linarith only [hiy1]
    have hs1 := integral_add (μ := volume) (hi1.add hi2) hi3
    have hs2 := integral_add (μ := volume) hi1 hi2
    dsimp only [Pi.add_apply] at hs1 hs2
    have hia : Integrable (fun w => dx (fun z => dx v z - a z * u z) w * φ w) :=
      ((contDiff_dx ((contDiff_dx hv).sub (ha.mul hu))).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
    have hib : Integrable (fun w => dy (fun z => dy v z - b z * u z) w * φ w) :=
      ((contDiff_dy ((contDiff_dy hv).sub (hb.mul hu))).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
    have hcomb : ∫ w, (-(dx (fun z => dx v z - a z * u z) w) - dy (fun z => dy v z - b z * u z) w +
        ((a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
         (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w)) * φ w = 0 := by
      have hrw : (fun w => (-(dx (fun z => dx v z - a z * u z) w) - dy (fun z => dy v z - b z * u z) w +
          ((a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
           (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w)) * φ w) =
          fun w => (-(dx (fun z => dx v z - a z * u z) w * φ w) - dy (fun z => dy v z - b z * u z) w * φ w) +
          ((a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
           (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w) * φ w := funext fun w => by ring
      rw [hrw]
      have ha1 := integral_add (μ := volume) (hia.neg.sub hib) hi3
      have ha2 := integral_sub (μ := volume) hia.neg hib
      have ha3 := integral_neg (μ := volume) (fun w => dx (fun z => dx v z - a z * u z) w * φ w)
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at ha1 ha2 ha3
      linarith only [h0, hs1, hs2, hix', hiy', ha1, ha2, ha3]
    convert hcomb using 2; ext w
    by_cases hm : w ∈ Metric.ball (0 : ℂ) R
    · have hdx_s : dx (fun z => dx v z - a z * u z) w = dx (dx v) w - dx (fun z => a z * u z) w := by
        dsimp [dx]; exact (((hasDerivAt_x_comp ((contDiff_dx hv).differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv ((contDiff_dx hv).differentiable smTop_ne_zero w)).symm).sub
          ((hasDerivAt_x_comp ((ha.mul hu).differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv ((ha.mul hu).differentiable smTop_ne_zero w)).symm)).deriv
      have hdy_s : dy (fun z => dy v z - b z * u z) w = dy (dy v) w - dy (fun z => b z * u z) w := by
        dsimp [dy]; exact (((hasDerivAt_y_comp ((contDiff_dy hv).differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv ((contDiff_dy hv).differentiable smTop_ne_zero w)).symm).sub
          ((hasDerivAt_y_comp ((hb.mul hu).differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv ((hb.mul hu).differentiable smTop_ne_zero w)).symm)).deriv
      rw [hdx_s, hdy_s, EL.dx_mul ha hu w, EL.dy_mul hb hu w]
      have hd0 := hdiv w hm
      congr 1; linear_combination -(u w * hd0)
    · have : φ w = 0 := by by_contra hn; exact hm (hφ_sub (subset_tsupport φ hn))
      simp [this]
  intro w hw
  have h1 := hfund (fun z => -(dx (dx u) z + dy (dy u) z) - 2 * (a z * dx v z + b z * dy v z) +
      (a z ^ 2 + b z ^ 2) * u z - (1 / 2) * (1 - u z ^ 2 - v z ^ 2) * u z)
    (((((contDiff_dx (contDiff_dx hu)).add (contDiff_dy (contDiff_dy hu))).neg.sub
      (contDiff_const.mul ((ha.mul (contDiff_dx hv)).add (hb.mul (contDiff_dy hv))))).add
      (((ha.pow 2).add (hb.pow 2)).mul hu)).sub
      ((contDiff_const.mul ((contDiff_const.sub (hu.pow 2)).sub (hv.pow 2))).mul hu) |>.continuous)
    hreal_test w hw
  have h2 := hfund (fun z => -(dx (dx v) z + dy (dy v) z) + 2 * (a z * dx u z + b z * dy u z) +
      (a z ^ 2 + b z ^ 2) * v z - (1 / 2) * (1 - u z ^ 2 - v z ^ 2) * v z)
    (((((contDiff_dx (contDiff_dx hv)).add (contDiff_dy (contDiff_dy hv))).neg.add
      (contDiff_const.mul ((ha.mul (contDiff_dx hu)).add (hb.mul (contDiff_dy hu))))).add
      (((ha.pow 2).add (hb.pow 2)).mul hv)).sub
      ((contDiff_const.mul ((contDiff_const.sub (hu.pow 2)).sub (hv.pow 2))).mul hv) |>.continuous)
    himag_test w hw
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

end GeoMovingDisc
