import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusFourier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusElliptic
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorReg
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegLinear
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace Compact

open EL IntProj TorusH IntReg StrictPos

/-! ### Part 1: Local Sobolev helpers for the Ginzburg–Landau bootstrap -/

lemma localHs_mono_r {z₀ : ℂ} {r₀ r₁ r₂ : ℝ} {m : ℕ} {f : ℂ → ℂ}
    (hr : r₁ ≤ r₂) (h : LocalHs z₀ r₀ m f r₂) : LocalHs z₀ r₀ m f r₁ := by
  obtain ⟨g, hl, hs, ha⟩ := h
  exact ⟨g, hl, hs, ha.mono fun _ hp hlt => hp (lt_of_lt_of_le hlt hr)⟩

lemma localHs_neg_fun_l {z₀ : ℂ} {r₀ r : ℝ} {m : ℕ} {f : ℂ → ℂ}
    (h : LocalHs z₀ r₀ m f r) : LocalHs z₀ r₀ m (fun z => -f z) r := by
  obtain ⟨g, hl, hs, ha⟩ := h
  refine ⟨fun p => -g p, hl.neg, ?_, ha.mono fun _ hp hlt => by simp [hp hlt]⟩
  have : fcoeff2 (fun p => -g p) = fun k => -fcoeff2 g k := funext fun k => by
    unfold fcoeff2; simp only [mul_neg, integral_neg]
  rw [this]; exact inHs_neg_fun hs

lemma integral_mul_dx_univ_c {f : ℂ → ℂ} {φ : ℂ → ℝ}
    (hf : ContDiff ℝ smTop f) (hφ : ContDiff ℝ smTop φ) (hcs : HasCompactSupport φ) :
    ∫ z, f z * (dx φ z : ℂ) = -∫ z, deriv (fun t : ℝ => f (z + (t : ℂ))) 0 * (φ z : ℂ) := by
  have hre_d : ∀ z, (deriv (fun t : ℝ => f (z + (t : ℂ))) 0).re = dx (fun w => (f w).re) z := fun z => by
    rw [deriv_x_eq_fderiv (hf.differentiable smTop_ne_zero z), dx_eq_fderiv ((contDiff_re hf).differentiable smTop_ne_zero z)]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.reCLM.hasFDerivAt.comp z (hf.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
  have him_d : ∀ z, (deriv (fun t : ℝ => f (z + (t : ℂ))) 0).im = dx (fun w => (f w).im) z := fun z => by
    rw [deriv_x_eq_fderiv (hf.differentiable smTop_ne_zero z), dx_eq_fderiv ((contDiff_im hf).differentiable smTop_ne_zero z)]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (Complex.imCLM.hasFDerivAt.comp z (hf.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
  have hi1 : Integrable (fun z => f z * (dx φ z : ℂ)) volume :=
    ((hf.continuous.mul (Complex.continuous_ofReal.comp (contDiff_dx hφ).continuous)).continuousOn.integrableOn_compact hcs.isCompact).integrable_indicator hcs.isCompact.isClosed.measurableSet
      |>.congr (Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ tsupport φ
        · simp [hz]
        · simp [hz, dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) fun _ hw => image_eq_zero_of_notMem_tsupport hw)])
  have hdc : Continuous (fun z => deriv (fun t : ℝ => f (z + (t : ℂ))) 0) :=
    ((hf.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_x_eq_fderiv (hf.differentiable smTop_ne_zero z)).symm
  have hi2 : Integrable (fun z => deriv (fun t : ℝ => f (z + (t : ℂ))) 0 * (φ z : ℂ)) volume :=
    ((hdc.mul (Complex.continuous_ofReal.comp hφ.continuous)).continuousOn.integrableOn_compact hcs.isCompact).integrable_indicator hcs.isCompact.isClosed.measurableSet
      |>.congr (Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ tsupport φ
        · simp [hz]
        · simp [hz, image_eq_zero_of_notMem_tsupport hz])
  apply Complex.ext
  · have h1 : (∫ z, f z * (dx φ z : ℂ)).re = ∫ z, (f z * (dx φ z : ℂ)).re := (Complex.reCLM.integral_comp_comm hi1).symm
    have h2 : (∫ z, deriv (fun t : ℝ => f (z + (t : ℂ))) 0 * (φ z : ℂ)).re =
        ∫ z, (deriv (fun t : ℝ => f (z + (t : ℂ))) 0 * (φ z : ℂ)).re := (Complex.reCLM.integral_comp_comm hi2).symm
    rw [h1, Complex.neg_re, h2]
    simpa [Complex.mul_re, hre_d] using integral_mul_dx_univ (contDiff_re hf) hφ hcs
  · have h1 : (∫ z, f z * (dx φ z : ℂ)).im = ∫ z, (f z * (dx φ z : ℂ)).im := (Complex.imCLM.integral_comp_comm hi1).symm
    have h2 : (∫ z, deriv (fun t : ℝ => f (z + (t : ℂ))) 0 * (φ z : ℂ)).im =
        ∫ z, (deriv (fun t : ℝ => f (z + (t : ℂ))) 0 * (φ z : ℂ)).im := (Complex.imCLM.integral_comp_comm hi2).symm
    rw [h1, Complex.neg_im, h2]
    simpa [Complex.mul_im, him_d] using integral_mul_dx_univ (contDiff_im hf) hφ hcs

lemma integral_mul_dy_univ_c {f : ℂ → ℂ} {φ : ℂ → ℝ}
    (hf : ContDiff ℝ smTop f) (hφ : ContDiff ℝ smTop φ) (hcs : HasCompactSupport φ) :
    ∫ z, f z * (dy φ z : ℂ) = -∫ z, deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ) := by
  have hre_d : ∀ z, (deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0).re = dy (fun w => (f w).re) z := fun z => by
    rw [deriv_y_eq_fderiv (hf.differentiable smTop_ne_zero z), dy_eq_fderiv ((contDiff_re hf).differentiable smTop_ne_zero z)]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.reCLM.hasFDerivAt.comp z (hf.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
  have him_d : ∀ z, (deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0).im = dy (fun w => (f w).im) z := fun z => by
    rw [deriv_y_eq_fderiv (hf.differentiable smTop_ne_zero z), dy_eq_fderiv ((contDiff_im hf).differentiable smTop_ne_zero z)]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (Complex.imCLM.hasFDerivAt.comp z (hf.differentiable smTop_ne_zero z).hasFDerivAt).fderiv).symm
  have hi1 : Integrable (fun z => f z * (dy φ z : ℂ)) volume :=
    ((hf.continuous.mul (Complex.continuous_ofReal.comp (contDiff_dy hφ).continuous)).continuousOn.integrableOn_compact hcs.isCompact).integrable_indicator hcs.isCompact.isClosed.measurableSet
      |>.congr (Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ tsupport φ
        · simp [hz]
        · simp [hz, dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) fun _ hw => image_eq_zero_of_notMem_tsupport hw)])
  have hdc : Continuous (fun z => deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0) :=
    ((hf.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun z => (deriv_y_eq_fderiv (hf.differentiable smTop_ne_zero z)).symm
  have hi2 : Integrable (fun z => deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ)) volume :=
    ((hdc.mul (Complex.continuous_ofReal.comp hφ.continuous)).continuousOn.integrableOn_compact hcs.isCompact).integrable_indicator hcs.isCompact.isClosed.measurableSet
      |>.congr (Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ tsupport φ
        · simp [hz]
        · simp [hz, image_eq_zero_of_notMem_tsupport hz])
  apply Complex.ext
  · have h1 : (∫ z, f z * (dy φ z : ℂ)).re = ∫ z, (f z * (dy φ z : ℂ)).re := (Complex.reCLM.integral_comp_comm hi1).symm
    have h2 : (∫ z, deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ)).re =
        ∫ z, (deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ)).re := (Complex.reCLM.integral_comp_comm hi2).symm
    rw [h1, Complex.neg_re, h2]
    simpa [Complex.mul_re, hre_d] using integral_mul_dy_univ (contDiff_re hf) hφ hcs
  · have h1 : (∫ z, f z * (dy φ z : ℂ)).im = ∫ z, (f z * (dy φ z : ℂ)).im := (Complex.imCLM.integral_comp_comm hi1).symm
    have h2 : (∫ z, deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ)).im =
        ∫ z, (deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ)).im := (Complex.imCLM.integral_comp_comm hi2).symm
    rw [h1, Complex.neg_im, h2]
    simpa [Complex.mul_im, him_d] using integral_mul_dy_univ (contDiff_im hf) hφ hcs

lemma ae_eq_of_integral_mul_eq_zero_ball {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict (Metric.ball z₀ r)))
    (h0 : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
      ∫ z in Metric.ball z₀ r, f z * (φ z : ℂ) = 0) :
    f =ᵐ[volume.restrict (Metric.ball z₀ r)] 0 := by
  have hsub : ∀ r' : ℝ, 0 < r' → r' < r → f =ᵐ[volume.restrict (Metric.ball z₀ r')] 0 := by
    intro r' hr' hr'r
    obtain ⟨ζ, hζ_cd, hζ_cs, hζ_one, hζ_out, hζ_ts⟩ := exists_radial_cutoff z₀ hr' (show r' < (r' + r) / 2 by linarith)
    have hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r := hζ_ts.trans (Metric.ball_subset_ball (by linarith))
    let fe : ℂ → ℂ := (Metric.ball z₀ r).indicator f
    have hfe_lp : MemLp fe 2 volume := by
      have hm : MeasurableSet (Metric.ball z₀ r) := measurableSet_ball
      exact (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hf
    let v : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r p) : ℂ) * fe (toC_sq z₀ r p)
    have hpc : ContDiff ℝ smTop (perWrap z₀ r (fun z => (ζ z : ℂ))) :=
      contDiff_perWrap hr (show 0 < r - (r' + r) / 2 by linarith) (Complex.ofRealCLM.contDiff.comp hζ_cd)
        (fun z hz => by simp [hζ_out z (by linarith)])
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpc.continuous.continuousOn
    have hv_lp : MemLp v 2 μT2 :=
      (memLp_bdd_mul (memLp_toC_sq hr (hfe_lp.restrict (sqIoc z₀ r))) hpc.continuous.aestronglyMeasurable
        (ae_mem_μT2.mono fun p hp => hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩)).ae_eq
        (ae_mem_μT2.mono fun p hp => by
          rw [perWrap_eq_on_Icc z₀ r (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2)
            (fun z hz => by simp [hζ_out z (by linarith)])])
    have hfc0 : ∀ k : ℤ × ℤ, fcoeff2 v k = 0 := fun k => by
      have hek_cd : ContDiff ℝ smTop (fun z => e2 (-k) (ofC_sq z₀ r z)) :=
        (contDiff_e2 (-k)).comp (contDiff_ofC_sq z₀ r)
      let φ₁ : ℂ → ℝ := fun z => ζ z * (e2 (-k) (ofC_sq z₀ r z)).re
      let φ₂ : ℂ → ℝ := fun z => ζ z * (e2 (-k) (ofC_sq z₀ r z)).im
      have hφ₁_cd : ContDiff ℝ smTop φ₁ := hζ_cd.mul (Complex.reCLM.contDiff.comp hek_cd)
      have hφ₂_cd : ContDiff ℝ smTop φ₂ := hζ_cd.mul (Complex.imCLM.contDiff.comp hek_cd)
      have hi1 := integrableOn_mul_ofReal_cont hf hφ₁_cd.continuous
      have hi2 := integrableOn_mul_ofReal_cont hf hφ₂_cd.continuous
      have hsum : ∫ z in sqIoc z₀ r, fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) = 0 := by
        have heq : ∫ z in sqIoc z₀ r, fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) =
            ∫ z in Metric.ball z₀ r, f z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) := by
          rw [← integral_indicator (sqIoc_measurableSet z₀ r), ← integral_indicator Metric.isOpen_ball.measurableSet]
          congr 1; ext z; by_cases hz : z ∈ Metric.ball z₀ r
          · rw [Set.indicator_of_mem (ball_subset_sqIoc z₀ r hz), Set.indicator_of_mem hz]; simp [fe, hz]
          · rw [Set.indicator_of_notMem hz]; by_cases hsq : z ∈ sqIoc z₀ r <;> simp [hsq, fe, hz]
        rw [heq]
        have hsp : ∫ z in Metric.ball z₀ r, f z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) =
            (∫ z in Metric.ball z₀ r, f z * (φ₁ z : ℂ)) + Complex.I * ∫ z in Metric.ball z₀ r, f z * (φ₂ z : ℂ) := by
          rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul Complex.I)]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
        rw [hsp, h0 φ₁ hφ₁_cd hζ_cs.mul_right ((tsupport_mul_sub_left _ _).trans hζ_sub),
            h0 φ₂ hφ₂_cd hζ_cs.mul_right ((tsupport_mul_sub_left _ _).trans hζ_sub)]; simp
      have hfc_eq : fcoeff2 v k = (↑(twoPi ^ 2) : ℂ)⁻¹ * (↑((Real.pi / r) ^ 2) : ℂ) *
          ∫ z in sqIoc z₀ r, fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) := by
        have hme : MeasurableEmbedding (toC_sq z₀ r) :=
          (Homeomorph.mk ⟨toC_sq z₀ r, ofC_sq z₀ r, ofC_toC_sq hr, toC_ofC_sq hr⟩
            (continuous_toC_sq z₀ r) (by unfold ofC_sq; fun_prop)).measurableEmbedding
        unfold fcoeff2
        rw [show (fun p => e2 (-k) p * v p) = (fun z => fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ))) ∘ toC_sq z₀ r from by
              ext p; simp only [Function.comp_apply, v, φ₁, φ₂, ofC_toC_sq hr, Complex.ofReal_mul]
              have he : ((e2 (-k) p).re : ℂ) + Complex.I * ((e2 (-k) p).im : ℂ) = e2 (-k) p := by apply Complex.ext <;> simp
              conv_lhs => rw [← he]
              ring]
        have hF_aesm : AEStronglyMeasurable (fun z => fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)))
            (Measure.map (toC_sq z₀ r) μT2) := by
          rw [map_toC_sq (z₀ := z₀) hr]
          have h1 : AEStronglyMeasurable fe (volume.restrict (sqIoc z₀ r)) := hfe_lp.aestronglyMeasurable.restrict
          have h2 : Continuous (fun z => (φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) :=
            (Complex.continuous_ofReal.comp hφ₁_cd.continuous).add
              (continuous_const.mul (Complex.continuous_ofReal.comp hφ₂_cd.continuous))
          exact (h1.mul h2.aestronglyMeasurable).mono_ac Measure.smul_absolutelyContinuous
        have hmap_i : integral μT2 ((fun z => fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ))) ∘ toC_sq z₀ r) =
            ∫ y, fe y * ((φ₁ y : ℂ) + Complex.I * (φ₂ y : ℂ)) ∂Measure.map (toC_sq z₀ r) μT2 :=
          (integral_map (μ := μT2) hme.measurable.aemeasurable hF_aesm).symm
        rw [hmap_i,
            map_toC_sq (z₀ := z₀) hr, integral_smul_measure, Complex.real_smul, ENNReal.toReal_ofReal (by positivity)]
        ring
      rw [hfc_eq, hsum, mul_zero]
    have hv0 := fcoeff2_eq_zero_imp_integral_sq_zero hv_lp hfc0
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((memLp_two_iff_integrable_sq hv_lp.aestronglyMeasurable.norm).mp hv_lp.norm)).mp hv0
    have hsub_ae : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r p - z₀‖ < r' → v p = 0 :=
      hae0.mono fun p hp _ => norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
    filter_upwards [ae_ofC_eq_of_ae_toC hr hr'r.le (u := fun _ => (0 : ℂ)) hsub_ae, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzb
    dsimp [v, fe] at hz; rw [toC_ofC_sq hr] at hz
    have hzb' : z ∈ Metric.ball z₀ r := Metric.ball_subset_ball hr'r.le hzb
    rw [hζ_one z (by rw [Metric.mem_ball, dist_eq_norm] at hzb; exact hzb.le), Set.indicator_of_mem hzb'] at hz
    simpa using hz
  have hcov : Metric.ball z₀ r = ⋃ n : ℕ, Metric.ball z₀ (r * (1 - 1 / ((n : ℝ) + 2))) := by
    ext z; simp only [Metric.mem_ball, Set.mem_iUnion]; constructor
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist z z₀))
      refine ⟨n, ?_⟩
      have hd : 0 < r - dist z z₀ := sub_pos.mpr hlt
      have h1 : r / (n + 2 : ℝ) < r - dist z z₀ := by
        have := (div_lt_iff₀ hd).mp (by linarith : r / (r - dist z z₀) < (n : ℝ) + 2)
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      linarith [show r * (1 - 1 / ((n : ℝ) + 2)) = r - r / ((n : ℝ) + 2) by ring]
    · rintro ⟨n, hlt⟩
      exact hlt.trans (mul_lt_of_lt_one_right hr (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]))
  change ∀ᵐ z ∂volume.restrict (Metric.ball z₀ r), f z = 0
  rw [ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
  have hsub_u : {z | ¬ f z = 0} ∩ Metric.ball z₀ r ⊆
      ⋃ n : ℕ, ({z | ¬ f z = 0} ∩ Metric.ball z₀ (r * (1 - 1 / ((n : ℝ) + 2)))) :=
    fun z ⟨h1, h2⟩ => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov ▸ h2); exact Set.mem_iUnion.mpr ⟨n, h1, hn⟩
  refine measure_mono_null hsub_u (measure_iUnion_null fun n => ?_)
  have hn_pos : 0 < r * (1 - 1 / ((n : ℝ) + 2)) :=
    mul_pos hr (by have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith); linarith)
  have hn_lt : r * (1 - 1 / ((n : ℝ) + 2)) < r :=
    mul_lt_of_lt_one_right hr (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
  have h := ae_iff.mp (hsub _ hn_pos hn_lt)
  rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h

lemma localHs_zero_of_memLp {z₀ : ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r ≤ r₀)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict (Metric.ball z₀ r₀))) :
    LocalHs z₀ r₀ 0 f r := by
  let fe : ℂ → ℂ := (Metric.ball z₀ r₀).indicator f
  have hfe_lp : MemLp fe 2 volume := by
    have hm : MeasurableSet (Metric.ball z₀ r₀) := measurableSet_ball
    exact (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hf
  have hg_lp : MemLp (fun p => fe (toC_sq z₀ r₀ p)) 2 μT2 :=
    memLp_toC_sq hr₀ (hfe_lp.restrict (sqIoc z₀ r₀))
  refine ⟨fun p => fe (toC_sq z₀ r₀ p), hg_lp,
    (hasSum_sq_fcoeff2 hg_lp).summable.congr fun k => by simp,
    Filter.Eventually.of_forall fun p hlt => Set.indicator_of_mem
      (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hlt hr)) f⟩

lemma localHs_cut_mul' {z₀ : ℂ} {r₀ r' : ℝ} (hr₀ : 0 < r₀) (hr' : r' < r₀)
    {m : ℕ} {f : ℂ → ℂ} {c : ℂ → ℝ} (hc : ContDiff ℝ smTop c)
    (hct : tsupport c ⊆ Metric.ball z₀ r') (hf_m : LocalHs z₀ r₀ m f r') :
    MemLp (fun p => (c (toC_sq z₀ r₀ p) : ℂ) * f (toC_sq z₀ r₀ p)) 2 μT2 ∧
    InHs m (fcoeff2 (fun p => (c (toC_sq z₀ r₀ p) : ℂ) * f (toC_sq z₀ r₀ p))) := by
  obtain ⟨gf, hgf_l2, hgf_s, hgf_ae⟩ := hf_m
  have hvan : ∀ z, r' ≤ ‖z - z₀‖ → (c z : ℂ) = 0 := fun z hz => by
    have : c z = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have hb := Metric.mem_ball.mp (hct hm); rw [dist_eq_norm] at hb; linarith
    simp [this]
  have hpc : ContDiff ℝ smTop (perWrap z₀ r₀ (fun z => (c z : ℂ))) :=
    contDiff_perWrap hr₀ (show 0 < r₀ - r' by linarith) (Complex.ofRealCLM.contDiff.comp hc)
      (fun z hz => hvan z (by linarith))
  have hEq : (fun p => (c (toC_sq z₀ r₀ p) : ℂ) * f (toC_sq z₀ r₀ p)) =ᵐ[μT2]
      fun p => perWrap z₀ r₀ (fun z => (c z : ℂ)) p * gf p := by
    filter_upwards [ae_mem_μT2, hgf_ae] with p hp hgp
    rw [perWrap_eq_on_Icc z₀ r₀ (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2)
      (fun z hz => hvan z (by linarith))]
    by_cases hlt : ‖toC_sq z₀ r₀ p - z₀‖ < r'
    · rw [hgp hlt]
    · simp [hvan (toC_sq z₀ r₀ p) (le_of_not_gt hlt)]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpc.continuous.continuousOn
  have hlp_p : MemLp (fun p => perWrap z₀ r₀ (fun z => (c z : ℂ)) p * gf p) 2 μT2 :=
    memLp_bdd_mul hgf_l2 hpc.continuous.aestronglyMeasurable
      (ae_mem_μT2.mono fun p hp => hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩)
  exact ⟨hlp_p.ae_eq hEq.symm, by
    rw [fcoeff2_congr_ae hEq]
    exact inHs_smooth_mul hpc (perWrap_isPer2 z₀ r₀ _) (hgf_l2.integrable one_le_two) hgf_s⟩

lemma localHs_bdd_ae {z₀ : ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r ≤ r₀)
    {f : ℂ → ℂ} (hf : LocalHs z₀ r₀ 2 f r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r)), ‖f z‖ ≤ M := by
  obtain ⟨g, hg_lp, hg_s, hg_ae⟩ := hf
  have hsum : Summable (fun k => ‖fcoeff2 g k‖) := summable_norm_of_inHs le_rfl hg_s
  let w : ℝ × ℝ → ℂ := torusEval (fcoeff2 g)
  have hw_cont : Continuous w := continuous_torusEval hsum
  have hw_ae : w =ᵐ[μT2] g := by
    have h0 := fcoeff2_eq_zero_imp_integral_sq_zero ((memLp_μT2_of_cont hw_cont).sub hg_lp) fun k => by
      change fcoeff2 (fun p => w p - g p) k = 0
      rw [fcoeff2_sub (integrable_μT2_of_cont hw_cont) (hg_lp.integrable one_le_two) k,
        fcoeff2_torusEval hsum k, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((memLp_two_iff_integrable_sq ((memLp_μT2_of_cont hw_cont).sub hg_lp).aestronglyMeasurable.norm).mp
        ((memLp_μT2_of_cont hw_cont).sub hg_lp).norm)).mp h0
    filter_upwards [hae0] with p hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
  let M : ℝ := ∑' k : ℤ × ℤ, ‖fcoeff2 g k‖
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hw_bd : ∀ p, ‖w p‖ ≤ M := fun p =>
    (norm_tsum_le_tsum_norm (hsum.congr fun k => by rw [norm_mul, norm_e2, mul_one])).trans_eq
      (tsum_congr fun k => by rw [norm_mul, norm_e2, mul_one])
  refine ⟨M, hM_nn, ?_⟩
  have hsub_ae : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → w p = f (toC_sq z₀ r₀ p) := by
    filter_upwards [hw_ae, hg_ae] with p h1 h2 hlt
    exact h1.trans (h2 hlt)
  filter_upwards [ae_ofC_eq_of_ae_toC hr₀ hr hsub_ae] with z hz
  rw [← hz]; exact hw_bd _

lemma localHs_succ_of_weakGrad {z₀ : ℂ} {r₀ r r' : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hrr' : r < r') (hr' : r' < r₀)
    {m : ℕ} {u ux uy : ℂ → ℂ}
    (hwg : HasWeakGrad (Metric.ball z₀ r₀) u ux uy)
    (hu_l2 : MemLp u 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hux_l2 : MemLp ux 2 (volume.restrict (Metric.ball z₀ r₀)))
    (huy_l2 : MemLp uy 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hu_m : LocalHs z₀ r₀ m u r') (hux_m : LocalHs z₀ r₀ m ux r')
    (huy_m : LocalHs z₀ r₀ m uy r') :
    LocalHs z₀ r₀ (m + 1) u r := by
  obtain ⟨ζ, hζ_cd, hζ_supp, hζ_one, _, hζ_ts⟩ := exists_radial_cutoff z₀ hr hrr'
  have hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r₀ := hζ_ts.trans (Metric.ball_subset_ball hr'.le)
  have hdx_ts : tsupport (dx ζ) ⊆ Metric.ball z₀ r' := (tsupport_dx_subset ζ).trans hζ_ts
  have hdy_ts : tsupport (dy ζ) ⊆ Metric.ball z₀ r' := (tsupport_dy_subset ζ).trans hζ_ts
  let sc := r₀ / Real.pi
  have hsc_pos : 0 < sc := div_pos hr₀ Real.pi_pos
  have hsc_ne : sc ≠ 0 := hsc_pos.ne'
  let U : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  let Ux : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * ux (toC_sq z₀ r₀ p) +
    (dx ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  let Uy : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * uy (toC_sq z₀ r₀ p) +
    (dy ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  have hwd := fcoeff2_weak_deriv_mul hr₀ hwg hu_l2 hux_l2 huy_l2 hζ_cd hζ_supp hζ_sub
  have htU := localHs_cut_mul' hr₀ hr' hζ_cd hζ_ts hu_m
  have htUx1 := localHs_cut_mul' hr₀ hr' hζ_cd hζ_ts hux_m
  have htUx2 := localHs_cut_mul' hr₀ hr' (contDiff_dx hζ_cd) hdx_ts hu_m
  have htUy1 := localHs_cut_mul' hr₀ hr' hζ_cd hζ_ts huy_m
  have htUy2 := localHs_cut_mul' hr₀ hr' (contDiff_dy hζ_cd) hdy_ts hu_m
  have hUx_s : InHs m (fcoeff2 Ux) := by
    have heq : fcoeff2 Ux = fun k => fcoeff2 _ k + fcoeff2 _ k :=
      funext fun k => fcoeff2_add (htUx1.1.integrable one_le_two) (htUx2.1.integrable one_le_two) k
    rw [heq]; exact inHs_add htUx1.2 htUx2.2
  have hUy_s : InHs m (fcoeff2 Uy) := by
    have heq : fcoeff2 Uy = fun k => fcoeff2 _ k + fcoeff2 _ k :=
      funext fun k => fcoeff2_add (htUy1.1.integrable one_le_two) (htUy2.1.integrable one_le_two) k
    rw [heq]; exact inHs_add htUy1.2 htUy2.2
  have hU_succ : InHs (m + 1) (fcoeff2 U) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le _) (sq_nonneg _))
      (fun k => ?_) (htU.2.add ((hUx_s.add hUy_s).mul_left (sc ^ 2)))
    have hx := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hwd k).1
    have hy := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hwd k).2
    have hkx : ‖fcoeff2 Ux k‖ ^ 2 = (k.1 : ℝ) ^ 2 * sc⁻¹ ^ 2 * ‖fcoeff2 U k‖ ^ 2 := by
      have : ‖Complex.I * (k.1 : ℂ) * ((sc⁻¹ : ℝ) : ℂ) * fcoeff2 U k‖ ^ 2 = (k.1 : ℝ) ^ 2 * sc⁻¹ ^ 2 * ‖fcoeff2 U k‖ ^ 2 := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
          norm_inv, Real.norm_of_nonneg hsc_pos.le, mul_pow, sq_abs]
      exact hx.trans (by simpa [sc, Real.pi_pos.le, hr₀.le] using this)
    have hky : ‖fcoeff2 Uy k‖ ^ 2 = (k.2 : ℝ) ^ 2 * sc⁻¹ ^ 2 * ‖fcoeff2 U k‖ ^ 2 := by
      have : ‖Complex.I * (k.2 : ℂ) * ((sc⁻¹ : ℝ) : ℂ) * fcoeff2 U k‖ ^ 2 = (k.2 : ℝ) ^ 2 * sc⁻¹ ^ 2 * ‖fcoeff2 U k‖ ^ 2 := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
          norm_inv, Real.norm_of_nonneg hsc_pos.le, mul_pow, sq_abs]
      exact hy.trans (by simpa [sc, Real.pi_pos.le, hr₀.le] using this)
    have hsc2 : sc ^ 2 * sc⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hsc_ne, one_pow]
    have hident : wt k ^ (m + 1) * ‖fcoeff2 U k‖ ^ 2 =
        wt k ^ m * ‖fcoeff2 U k‖ ^ 2 + sc ^ 2 * (wt k ^ m * ‖fcoeff2 Ux k‖ ^ 2 + wt k ^ m * ‖fcoeff2 Uy k‖ ^ 2) := by
      rw [pow_succ, hkx, hky]
      have hwt : wt k = 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := rfl
      rw [hwt]
      have : sc ^ 2 * (sc⁻¹ ^ 2 * (k.1 : ℝ) ^ 2 + sc⁻¹ ^ 2 * (k.2 : ℝ) ^ 2) = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        linear_combination ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * hsc2
      calc (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ m * (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖fcoeff2 U k‖ ^ 2
          = (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ m * ‖fcoeff2 U k‖ ^ 2 +
            (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ m * ‖fcoeff2 U k‖ ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by ring
        _ = (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ m * ‖fcoeff2 U k‖ ^ 2 +
            (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ m * ‖fcoeff2 U k‖ ^ 2 *
              (sc ^ 2 * (sc⁻¹ ^ 2 * (k.1 : ℝ) ^ 2 + sc⁻¹ ^ 2 * (k.2 : ℝ) ^ 2)) := by rw [this]
        _ = _ := by ring
    exact hident.le
  exact ⟨U, htU.1, hU_succ, Filter.Eventually.of_forall fun p hlt => by dsimp [U]; rw [hζ_one _ hlt.le]; simp⟩

lemma localHs_derivs_of_weakGrad {z₀ : ℂ} {r₀ r r' : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hrr' : r < r') (hr' : r' < r₀)
    {m : ℕ} {u ux uy : ℂ → ℂ}
    (hwg : HasWeakGrad (Metric.ball z₀ r₀) u ux uy)
    (hu_l2 : MemLp u 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hux_l2 : MemLp ux 2 (volume.restrict (Metric.ball z₀ r₀)))
    (huy_l2 : MemLp uy 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hu_s : LocalHs z₀ r₀ (m + 1) u r') :
    LocalHs z₀ r₀ m ux r ∧ LocalHs z₀ r₀ m uy r := by
  obtain ⟨ζ, hζ_cd, hζ_supp, hζ_one, _, hζ_ts⟩ := exists_radial_cutoff z₀ hr hrr'
  have hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r₀ := hζ_ts.trans (Metric.ball_subset_ball hr'.le)
  have hdx_ts : tsupport (dx ζ) ⊆ Metric.ball z₀ r' := (tsupport_dx_subset ζ).trans hζ_ts
  have hdy_ts : tsupport (dy ζ) ⊆ Metric.ball z₀ r' := (tsupport_dy_subset ζ).trans hζ_ts
  let sc := r₀ / Real.pi
  let U : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  let Ux : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * ux (toC_sq z₀ r₀ p) +
    (dx ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  let Uy : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * uy (toC_sq z₀ r₀ p) +
    (dy ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  have hwd := fcoeff2_weak_deriv_mul hr₀ hwg hu_l2 hux_l2 huy_l2 hζ_cd hζ_supp hζ_sub
  have htU := localHs_cut_mul' hr₀ hr' hζ_cd hζ_ts hu_s
  have htUx1 := localHs_cut_mul' hr₀ hr' hζ_cd hζ_ts (localHs_zero_of_memLp hr₀ hr'.le hux_l2)
  have htUx2 := localHs_cut_mul' hr₀ hr' (contDiff_dx hζ_cd) hdx_ts (localHs_mono (Nat.zero_le _) le_rfl hu_s)
  have htUy1 := localHs_cut_mul' hr₀ hr' hζ_cd hζ_ts (localHs_zero_of_memLp hr₀ hr'.le huy_l2)
  have htUy2 := localHs_cut_mul' hr₀ hr' (contDiff_dy hζ_cd) hdy_ts (localHs_mono (Nat.zero_le _) le_rfl hu_s)
  have hUx_s : InHs m (fcoeff2 Ux) := by
    have heq : fcoeff2 Ux = fun k => ((sc⁻¹ : ℝ) : ℂ) * (Complex.I * (k.1 : ℂ) * fcoeff2 U k) :=
      funext fun k => by have h := (hwd k).1; dsimp [Ux, U, sc]; rw [h]; rw [Complex.ofReal_inv]; ring
    rw [heq]; exact inHs_smul _ (inHs_mul_k1 htU.2)
  have hUy_s : InHs m (fcoeff2 Uy) := by
    have heq : fcoeff2 Uy = fun k => ((sc⁻¹ : ℝ) : ℂ) * (Complex.I * (k.2 : ℂ) * fcoeff2 U k) :=
      funext fun k => by have h := (hwd k).2; dsimp [Uy, U, sc]; rw [h]; rw [Complex.ofReal_inv]; ring
    rw [heq]; exact inHs_smul _ (inHs_mul_k2 htU.2)
  have hUx_on : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → Ux p = ux (toC_sq z₀ r₀ p) :=
    Filter.Eventually.of_forall fun p hlt => by
      dsimp [Ux]; rw [hζ_one _ hlt.le]
      have hd0 : dx ζ (toC_sq z₀ r₀ p) = 0 := by
        have hev : (fun w => ζ w - 1) =ᶠ[nhds (toC_sq z₀ r₀ p)] 0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm]))
            fun w hw => sub_eq_zero.mpr (hζ_one w (by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le))
        have h := dx_zero_of_ev_zero hev
        change deriv (fun t : ℝ => ζ (toC_sq z₀ r₀ p + (t : ℂ)) - 1) 0 = 0 at h
        unfold dx; simpa [deriv_sub_const] using h
      rw [hd0]; simp
  have hUy_on : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → Uy p = uy (toC_sq z₀ r₀ p) :=
    Filter.Eventually.of_forall fun p hlt => by
      dsimp [Uy]; rw [hζ_one _ hlt.le]
      have hd0 : dy ζ (toC_sq z₀ r₀ p) = 0 := by
        have hev : (fun w => ζ w - 1) =ᶠ[nhds (toC_sq z₀ r₀ p)] 0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm]))
            fun w hw => sub_eq_zero.mpr (hζ_one w (by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le))
        have h := dy_zero_of_ev_zero hev
        change deriv (fun t : ℝ => ζ (toC_sq z₀ r₀ p + Complex.I * (t : ℂ)) - 1) 0 = 0 at h
        unfold dy; simpa [deriv_sub_const] using h
      rw [hd0]; simp
  exact ⟨⟨Ux, htUx1.1.add htUx2.1, hUx_s, hUx_on⟩, ⟨Uy, htUy1.1.add htUy2.1, hUy_s, hUy_on⟩⟩

lemma localHs_congr_ae {z₀ : ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (_hr : r ≤ r₀)
    {m : ℕ} {f g : ℂ → ℂ} (hfg : f =ᵐ[volume.restrict (Metric.ball z₀ r)] g)
    (hf : LocalHs z₀ r₀ m f r) : LocalHs z₀ r₀ m g r := by
  obtain ⟨u, hulp, hus, huae⟩ := hf
  have hme : MeasurableEmbedding (toC_sq z₀ r₀) :=
    (Homeomorph.mk ⟨toC_sq z₀ r₀, ofC_sq z₀ r₀, ofC_toC_sq hr₀, toC_ofC_sq hr₀⟩
      (continuous_toC_sq z₀ r₀) (by unfold ofC_sq; fun_prop)).measurableEmbedding
  have hnull : volume ({z | f z ≠ g z} ∩ Metric.ball z₀ r) = 0 := by
    have := ae_iff.mp hfg; rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at this
  obtain ⟨T, hsubT, hTm, hT0⟩ := exists_measurable_superset_of_null hnull
  have h1 := congrArg (fun μ => μ T) (map_toC_sq (z₀ := z₀) hr₀)
  rw [Measure.map_apply hme.measurable hTm, smul_apply, smul_eq_mul,
      Measure.restrict_apply hTm, measure_mono_null Set.inter_subset_left hT0, mul_zero] at h1
  have hae_p : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → f (toC_sq z₀ r₀ p) = g (toC_sq z₀ r₀ p) := by
    have : ∀ᵐ p ∂μT2, p ∉ toC_sq z₀ r₀ ⁻¹' T := ae_iff.mpr (by
      simpa only [not_not, Set.ofPred_mem_eq] using h1)
    exact this.mono fun p hp hlt => by
      by_contra hne
      exact hp (hsubT ⟨hne, Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt)⟩)
  exact ⟨u, hulp, hus, by filter_upwards [huae, hae_p] with p h1 h2 hlt; exact (h1 hlt).trans (h2 hlt)⟩

lemma localHs_alg_mul {z₀ : ℂ} {r₀ r : ℝ} {m : ℕ} (hm : 1 ≤ m) {f₁ f₂ : ℂ → ℂ}
    (h1 : LocalHs z₀ r₀ (m + 1) f₁ r) (h2 : LocalHs z₀ r₀ m f₂ r) :
    LocalHs z₀ r₀ m (fun z => f₁ z * f₂ z) r := by
  by_cases hm1 : m = 1
  · subst hm1; exact localHs_mul_two_one h1 h2
  · exact localHs_mul (by omega) (localHs_mono (by omega) le_rfl h1) h2

lemma weak_lap_A_of_curl_div {z₀ : ℂ} {r₀ : ℝ} (_hr₀ : 0 < r₀)
    {A₁ A₂ A₁x A₁y A₂x A₂y : ℂ → ℂ} {Bf Bx By : ℂ → ℝ}
    (hAg_l2 : MemLp A₁x 2 (volume.restrict (Metric.ball z₀ r₀)) ∧
              MemLp A₁y 2 (volume.restrict (Metric.ball z₀ r₀)) ∧
              MemLp A₂x 2 (volume.restrict (Metric.ball z₀ r₀)) ∧
              MemLp A₂y 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hB_l2 : MemLp (fun z => (Bf z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hwgA1 : HasWeakGrad (Metric.ball z₀ r₀) A₁ A₁x A₁y)
    (hwgA2 : HasWeakGrad (Metric.ball z₀ r₀) A₂ A₂x A₂y)
    (hwgB : HasWeakGrad (Metric.ball z₀ r₀) (fun z => (Bf z : ℂ)) (fun z => (Bx z : ℂ)) (fun z => (By z : ℂ)))
    (hcurl : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)), A₂x z - A₁y z = (Bf z : ℂ))
    (hdiv : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)), A₁x z + A₂y z = 0) :
    (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀, (A₁x z * (dx φ z : ℂ) + A₁y z * (dy φ z : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, (-(By z : ℂ)) * (φ z : ℂ)) ∧
    (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀, (A₂x z * (dx φ z : ℂ) + A₂y z * (dy φ z : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, (Bx z : ℂ) * (φ z : ℂ)) := by
  let O := Metric.ball z₀ r₀
  have hcomm : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → ∀ z, dx (dy φ) z = dy (dx φ) z :=
    fun φ hφ z => dx_dy_comm hφ z
  constructor <;> intro φ hφ hcs hts
  · have h1 : ∫ z in O, A₁x z * (dx φ z : ℂ) = -∫ z in O, A₂y z * (dx φ z : ℂ) := by
      have ha : ∀ᵐ z ∂(volume.restrict O), A₁x z * (dx φ z : ℂ) = -(A₂y z * (dx φ z : ℂ)) :=
        hdiv.mono fun z hz => by rw [eq_neg_of_add_eq_zero_left hz]; ring
      rw [integral_congr_ae ha, integral_neg]
    have h2 : -∫ z in O, A₂y z * (dx φ z : ℂ) = ∫ z in O, A₂ z * (dy (dx φ) z : ℂ) :=
      (hwgA2.2 (dx φ) (contDiff_dx hφ) (hasCompactSupport_dx hcs) ((tsupport_dx_subset φ).trans hts)).symm
    have h3 : ∫ z in O, A₂ z * (dy (dx φ) z : ℂ) = ∫ z in O, A₂ z * (dx (dy φ) z : ℂ) :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by rw [hcomm φ hφ z]
    have h4 : ∫ z in O, A₂ z * (dx (dy φ) z : ℂ) = -∫ z in O, A₂x z * (dy φ z : ℂ) :=
      hwgA2.1 (dy φ) (contDiff_dy hφ) (hasCompactSupport_dy hcs) ((tsupport_dy_subset φ).trans hts)
    have h5 : ∫ z in O, A₂x z * (dy φ z : ℂ) = (∫ z in O, (Bf z : ℂ) * (dy φ z : ℂ)) + ∫ z in O, A₁y z * (dy φ z : ℂ) := by
      have ha : ∀ᵐ z ∂(volume.restrict O), A₂x z * (dy φ z : ℂ) = (Bf z : ℂ) * (dy φ z : ℂ) + A₁y z * (dy φ z : ℂ) :=
        hcurl.mono fun z hz => by rw [show A₂x z = (Bf z : ℂ) + A₁y z by linear_combination hz]; ring
      rw [integral_congr_ae ha, integral_add (integrableOn_mul_ofReal_cont hB_l2 (contDiff_dy hφ).continuous)
        (integrableOn_mul_ofReal_cont hAg_l2.2.1 (contDiff_dy hφ).continuous)]
    have h6 : ∫ z in O, (Bf z : ℂ) * (dy φ z : ℂ) = -∫ z in O, (By z : ℂ) * (φ z : ℂ) := hwgB.2 φ hφ hcs hts
    have hadd_i := integral_add (integrableOn_mul_ofReal_cont hAg_l2.1 (contDiff_dx hφ).continuous)
      (integrableOn_mul_ofReal_cont hAg_l2.2.1 (contDiff_dy hφ).continuous)
    have hneg : ∫ z in O, -(By z : ℂ) * (φ z : ℂ) = -∫ z in O, (By z : ℂ) * (φ z : ℂ) := by
      rw [← integral_neg]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
    change ∫ z in O, (A₁x z * (dx φ z : ℂ) + A₁y z * (dy φ z : ℂ)) = -∫ z in O, -(By z : ℂ) * (φ z : ℂ)
    rw [show ∫ z in O, (A₁x z * (dx φ z : ℂ) + A₁y z * (dy φ z : ℂ)) =
        (∫ z in O, A₁x z * (dx φ z : ℂ)) + ∫ z in O, A₁y z * (dy φ z : ℂ) from hadd_i,
        h1, h2, h3, h4, h5, h6, hneg]; ring
  · have h1 : ∫ z in O, A₂y z * (dy φ z : ℂ) = -∫ z in O, A₁x z * (dy φ z : ℂ) := by
      have ha : ∀ᵐ z ∂(volume.restrict O), A₂y z * (dy φ z : ℂ) = -(A₁x z * (dy φ z : ℂ)) :=
        hdiv.mono fun z hz => by rw [eq_neg_of_add_eq_zero_right hz]; ring
      rw [integral_congr_ae ha, integral_neg]
    have h2 : -∫ z in O, A₁x z * (dy φ z : ℂ) = ∫ z in O, A₁ z * (dx (dy φ) z : ℂ) :=
      (hwgA1.1 (dy φ) (contDiff_dy hφ) (hasCompactSupport_dy hcs) ((tsupport_dy_subset φ).trans hts)).symm
    have h3 : ∫ z in O, A₁ z * (dx (dy φ) z : ℂ) = ∫ z in O, A₁ z * (dy (dx φ) z : ℂ) :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by rw [hcomm φ hφ z]
    have h4 : ∫ z in O, A₁ z * (dy (dx φ) z : ℂ) = -∫ z in O, A₁y z * (dx φ z : ℂ) :=
      hwgA1.2 (dx φ) (contDiff_dx hφ) (hasCompactSupport_dx hcs) ((tsupport_dx_subset φ).trans hts)
    have h5 : ∫ z in O, A₁y z * (dx φ z : ℂ) = (∫ z in O, A₂x z * (dx φ z : ℂ)) - ∫ z in O, (Bf z : ℂ) * (dx φ z : ℂ) := by
      have ha : ∀ᵐ z ∂(volume.restrict O), A₁y z * (dx φ z : ℂ) = A₂x z * (dx φ z : ℂ) - (Bf z : ℂ) * (dx φ z : ℂ) :=
        hcurl.mono fun z hz => by rw [show A₁y z = A₂x z - (Bf z : ℂ) by linear_combination -hz]; ring
      rw [integral_congr_ae ha, integral_sub (integrableOn_mul_ofReal_cont hAg_l2.2.2.1 (contDiff_dx hφ).continuous)
        (integrableOn_mul_ofReal_cont hB_l2 (contDiff_dx hφ).continuous)]
    have h6 : ∫ z in O, (Bf z : ℂ) * (dx φ z : ℂ) = -∫ z in O, (Bx z : ℂ) * (φ z : ℂ) := hwgB.1 φ hφ hcs hts
    have hadd_i := integral_add (integrableOn_mul_ofReal_cont hAg_l2.2.2.1 (contDiff_dx hφ).continuous)
      (integrableOn_mul_ofReal_cont hAg_l2.2.2.2 (contDiff_dy hφ).continuous)
    change ∫ z in O, (A₂x z * (dx φ z : ℂ) + A₂y z * (dy φ z : ℂ)) = -∫ z in O, (Bx z : ℂ) * (φ z : ℂ)
    rw [show ∫ z in O, (A₂x z * (dx φ z : ℂ) + A₂y z * (dy φ z : ℂ)) =
        (∫ z in O, A₂x z * (dx φ z : ℂ)) + ∫ z in O, A₂y z * (dy φ z : ℂ) from hadd_i,
        h1, h2, h3, h4, h5, h6]; ring

end Compact
end GeoFreeBdy
