import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusFourier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusElliptic
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorReg

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntReg

open TorusH

private lemma memLp_indicator_of_restrict {s : Set ℂ} (hs : MeasurableSet s)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict s)) : MemLp (s.indicator f) 2 volume := by
  change eLpNorm (s.indicator f) 2 volume < ⊤
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  exact hf.eLpNorm_lt_top

lemma ae_ofC_eq_of_ae_toC {z₀ : ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r ≤ r₀)
    {g : ℝ × ℝ → ℂ} {u : ℂ → ℂ}
    (h : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r → g p = u (toC_sq z₀ r₀ p)) :
    ∀ᵐ z ∂volume.restrict (Metric.ball z₀ r), g (ofC_sq z₀ r₀ z) = u z := by
  have hme : MeasurableEmbedding (toC_sq z₀ r₀) :=
    (Homeomorph.mk ⟨toC_sq z₀ r₀, ofC_sq z₀ r₀, ofC_toC_sq hr₀, toC_ofC_sq hr₀⟩
      (continuous_toC_sq z₀ r₀) (by unfold ofC_sq; fun_prop)).measurableEmbedding
  have hnull_p : μT2 {p : ℝ × ℝ | ‖toC_sq z₀ r₀ p - z₀‖ < r ∧ g p ≠ u (toC_sq z₀ r₀ p)} = 0 := by
    have h' : ∀ᵐ p ∂μT2, ¬ (‖toC_sq z₀ r₀ p - z₀‖ < r ∧ g p ≠ u (toC_sq z₀ r₀ p)) :=
      h.mono fun p hp ⟨hlt, hne⟩ => hne (hp hlt)
    rw [ae_iff] at h'
    simpa only [not_not] using h'
  obtain ⟨T, hsubT, hTm, hT0⟩ := exists_measurable_superset_of_null hnull_p
  have hm_img : MeasurableSet (toC_sq z₀ r₀ '' T) := hme.measurableSet_image.mpr hTm
  have h1 := congrArg (fun μ => μ (toC_sq z₀ r₀ '' T)) (map_toC_sq (z₀ := z₀) hr₀)
  rw [Measure.map_apply hme.measurable hm_img, hme.injective.preimage_image, hT0,
    smul_apply, smul_eq_mul, Measure.restrict_apply hm_img] at h1
  have hvol0 : volume (toC_sq z₀ r₀ '' T ∩ sqIoc z₀ r₀) = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_left ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
  rw [ae_iff]
  change (volume.restrict (Metric.ball z₀ r)) {z | ¬ g (ofC_sq z₀ r₀ z) = u z} = 0
  rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
  refine measure_mono_null (fun z ⟨hne, hzb⟩ => ?_) hvol0
  refine ⟨⟨ofC_sq z₀ r₀ z, hsubT ⟨?_, ?_⟩, toC_ofC_sq hr₀ z⟩,
    ball_subset_sqIoc z₀ r₀ (Metric.ball_subset_ball hr hzb)⟩
  · simpa [toC_ofC_sq hr₀, Metric.mem_ball, dist_eq_norm] using hzb
  · simpa [toC_ofC_sq hr₀] using hne

lemma aestronglyMeasurable_comp_ofC {z₀ : ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r ≤ r₀)
    {g : ℝ × ℝ → ℂ} (hg : AEStronglyMeasurable g μT2) :
    AEStronglyMeasurable (fun z => g (ofC_sq z₀ r₀ z)) (volume.restrict (Metric.ball z₀ r)) := by
  have hof : Measurable (ofC_sq z₀ r₀) := by unfold ofC_sq; fun_prop
  have hme : MeasurableEmbedding (toC_sq z₀ r₀) :=
    (Homeomorph.mk ⟨toC_sq z₀ r₀, ofC_sq z₀ r₀, ofC_toC_sq hr₀, toC_ofC_sq hr₀⟩
      (continuous_toC_sq z₀ r₀) (by unfold ofC_sq; fun_prop)).measurableEmbedding
  have hac : Measure.map (ofC_sq z₀ r₀) (volume.restrict (Metric.ball z₀ r)) ≪ μT2 := by
    intro s hs0
    obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs0
    have hmt : MeasurableSet (toC_sq z₀ r₀ '' t) := hme.measurableSet_image.mpr htm
    have h1 := congrArg (fun μ => μ (toC_sq z₀ r₀ '' t)) (map_toC_sq (z₀ := z₀) hr₀)
    rw [Measure.map_apply hme.measurable hmt, hme.injective.preimage_image, ht0,
      smul_apply, smul_eq_mul, Measure.restrict_apply hmt] at h1
    have hvol0 : volume (toC_sq z₀ r₀ '' t ∩ sqIoc z₀ r₀) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
    refine measure_mono_null hst ?_
    rw [Measure.map_apply hof htm, Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
    refine measure_mono_null (fun z hz => by
      exact ⟨⟨ofC_sq z₀ r₀ z, hz.1, toC_ofC_sq hr₀ z⟩,
       ball_subset_sqIoc z₀ r₀ (Metric.ball_subset_ball hr hz.2)⟩) hvol0
  exact hg.comp_quasiMeasurePreserving ⟨hof.aemeasurable, hac⟩

/-- Fundamental lemma on a ball for `L²` functions tested against `C_c^∞(B(z₀, r))`. -/
private lemma ae_eq_zero_of_integral_mul_eq_zero {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict (Metric.ball z₀ r)))
    (h0 : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
      ∫ z in Metric.ball z₀ r, f z * (φ z : ℂ) = 0) :
    f =ᵐ[volume.restrict (Metric.ball z₀ r)] 0 := by
  have hsub : ∀ r' : ℝ, 0 < r' → r' < r → f =ᵐ[volume.restrict (Metric.ball z₀ r')] 0 := by
    intro r' hr' hr'r
    obtain ⟨ζ, hζ_cd, hζ_cs, hζ_one, hζ_out, hζ_ts⟩ := exists_radial_cutoff z₀ hr' (show r' < (r' + r) / 2 by linarith)
    have hζ_sub : tsupport ζ ⊆ Metric.ball z₀ r :=
      hζ_ts.trans (Metric.ball_subset_ball (by linarith))
    let fe : ℂ → ℂ := (Metric.ball z₀ r).indicator f
    have hfe_lp : MemLp fe 2 volume := memLp_indicator_of_restrict Metric.isOpen_ball.measurableSet hf
    let v : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r p) : ℂ) * fe (toC_sq z₀ r p)
    have hpc : ContDiff ℝ smTop (perWrap z₀ r (fun z => (ζ z : ℂ))) :=
      contDiff_perWrap hr (show 0 < r - (r' + r) / 2 by linarith) (Complex.ofRealCLM.contDiff.comp hζ_cd)
        (fun z hz => by simp [hζ_out z (by linarith)])
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpc.continuous.continuousOn
    have hv_lp : MemLp v 2 μT2 := by
      refine (memLp_bdd_mul (memLp_toC_sq hr (hfe_lp.restrict (sqIoc z₀ r))) hpc.continuous.aestronglyMeasurable
        (ae_mem_μT2.mono fun p hp => hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩)).ae_eq ?_
      filter_upwards [ae_mem_μT2] with p hp
      rw [perWrap_eq_on_Icc z₀ r (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2)
        (fun z hz => by simp [hζ_out z (by linarith)])]
    have hfc0 : ∀ k : ℤ × ℤ, fcoeff2 v k = 0 := fun k => by
      have hek_cd : ContDiff ℝ smTop (fun z => e2 (-k) (ofC_sq z₀ r z)) :=
        (contDiff_e2 (-k)).comp (contDiff_ofC_sq z₀ r)
      let φ₁ : ℂ → ℝ := fun z => ζ z * (e2 (-k) (ofC_sq z₀ r z)).re
      let φ₂ : ℂ → ℝ := fun z => ζ z * (e2 (-k) (ofC_sq z₀ r z)).im
      have hφ₁_cd : ContDiff ℝ smTop φ₁ := hζ_cd.mul (Complex.reCLM.contDiff.comp hek_cd)
      have hφ₂_cd : ContDiff ℝ smTop φ₂ := hζ_cd.mul (Complex.imCLM.contDiff.comp hek_cd)
      have hφ₁_cs : HasCompactSupport φ₁ := hζ_cs.mul_right
      have hφ₂_cs : HasCompactSupport φ₂ := hζ_cs.mul_right
      have hφ₁_ts : tsupport φ₁ ⊆ Metric.ball z₀ r := (tsupport_mul_sub_left _ _).trans hζ_sub
      have hφ₂_ts : tsupport φ₂ ⊆ Metric.ball z₀ r := (tsupport_mul_sub_left _ _).trans hζ_sub
      have hi_f1 : IntegrableOn (fun z => f z * (φ₁ z : ℂ)) (Metric.ball z₀ r) :=
        integrableOn_mul_ofReal_cont hf hφ₁_cd.continuous
      have hi_f2 : IntegrableOn (fun z => f z * (φ₂ z : ℂ)) (Metric.ball z₀ r) :=
        integrableOn_mul_ofReal_cont hf hφ₂_cd.continuous
      have hsum_z : ∫ z in sqIoc z₀ r, fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) = 0 := by
        rw [setIntegral_congr_fun (sqIoc_measurableSet z₀ r) (fun z _ => rfl)]
        have hsup : ∫ z in sqIoc z₀ r, fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) =
            ∫ z in Metric.ball z₀ r, f z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ)) := by
          rw [← integral_indicator (sqIoc_measurableSet z₀ r), ← integral_indicator Metric.isOpen_ball.measurableSet]
          congr 1; ext z
          by_cases hz : z ∈ Metric.ball z₀ r
          · rw [Set.indicator_of_mem (ball_subset_sqIoc z₀ r hz), Set.indicator_of_mem hz]
            dsimp [fe]; rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz]
            by_cases hsq : z ∈ sqIoc z₀ r
            · rw [Set.indicator_of_mem hsq]; dsimp [fe]; rw [Set.indicator_of_notMem hz]; simp
            · rw [Set.indicator_of_notMem hsq]
        rw [hsup]
        have heq_s : (fun z => f z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ))) =
            fun z => f z * (φ₁ z : ℂ) + Complex.I * (f z * (φ₂ z : ℂ)) := funext fun z => by ring
        rw [heq_s, integral_add hi_f1 (hi_f2.const_mul Complex.I), integral_const_mul,
          h0 φ₁ hφ₁_cd hφ₁_cs hφ₁_ts, h0 φ₂ hφ₂_cd hφ₂_cs hφ₂_ts]; simp
      unfold fcoeff2
      have hrew : (fun p => e2 (-k) p * v p) =
          fun p => (fun z => fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ))) (toC_sq z₀ r p) := by
        ext p; dsimp [v, φ₁, φ₂]; rw [ofC_toC_sq hr]
        have hreim : ((e2 (-k) p).re : ℂ) + Complex.I * ((e2 (-k) p).im : ℂ) = e2 (-k) p := by
          simpa [mul_comm] using Complex.re_add_im (e2 (-k) p)
        calc e2 (-k) p * ((ζ (toC_sq z₀ r p) : ℂ) * fe (toC_sq z₀ r p))
            = fe (toC_sq z₀ r p) * ((ζ (toC_sq z₀ r p) : ℂ) * (((e2 (-k) p).re : ℂ) + Complex.I * ((e2 (-k) p).im : ℂ))) := by
              rw [hreim]; ring
          _ = fe (toC_sq z₀ r p) * ((ζ (toC_sq z₀ r p) * (e2 (-k) p).re : ℝ) +
                Complex.I * ((ζ (toC_sq z₀ r p) * (e2 (-k) p).im : ℝ) : ℂ)) := by push_cast; ring
      rw [hrew, integral_toC_sq_eq (z₀ := z₀) hr (fun z => fe z * ((φ₁ z : ℂ) + Complex.I * (φ₂ z : ℂ))) (by
        have h1 := (hfe_lp.restrict (sqIoc z₀ r)).aestronglyMeasurable
        exact h1.mul ((Complex.continuous_ofReal.comp hφ₁_cd.continuous).add
          (continuous_const.mul (Complex.continuous_ofReal.comp hφ₂_cd.continuous))).aestronglyMeasurable),
        hsum_z, smul_zero, mul_zero]
    have hsq0 := fcoeff2_eq_zero_imp_integral_sq_zero hv_lp hfc0
    have hv_ae0 : v =ᵐ[μT2] 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _)
        ((memLp_two_iff_integrable_sq hv_lp.aestronglyMeasurable.norm).mp hv_lp.norm)).mp hsq0
      filter_upwards [hae] with p hp
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
    have htoC_ae : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r p - z₀‖ < r' → (0 : ℂ) = f (toC_sq z₀ r p) :=
      hv_ae0.mono fun p hp hlt => by
        dsimp [v, fe] at hp
        rw [hζ_one _ hlt.le, Set.indicator_of_mem (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith))] at hp
        simpa using hp.symm
    exact (ae_ofC_eq_of_ae_toC hr hr'r.le htoC_ae).mono fun _ hz => hz.symm
  have hcov : Metric.ball z₀ r = ⋃ n : ℕ, Metric.ball z₀ (r * (1 - 1 / ((n : ℝ) + 2))) := by
    ext z; simp only [Set.mem_iUnion, Metric.mem_ball]; constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist z z₀))
      refine ⟨n, ?_⟩
      have hpos : 0 < r - dist z z₀ := by linarith
      have h1 : r / ((n : ℝ) + 2) < r - dist z z₀ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hn
        nlinarith
      have : r * (1 - 1 / ((n : ℝ) + 2)) = r - r / ((n : ℝ) + 2) := by ring
      linarith
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
  change ∀ᵐ z ∂volume.restrict (Metric.ball z₀ r), f z = 0
  rw [ae_iff]
  rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]; rw [show {z | ¬f z = 0} ∩ Metric.ball z₀ r = ⋃ n : ℕ, {z | ¬f z = 0} ∩ Metric.ball z₀ (r * (1 - 1 / ((n : ℝ) + 2))) by rw [← Set.inter_iUnion, ← hcov]]
  refine measure_iUnion_null fun n => ?_
  have hrn_pos : 0 < r * (1 - 1 / ((n : ℝ) + 2)) := by
    have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  have hrn_lt : r * (1 - 1 / ((n : ℝ) + 2)) < r := by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have h := hsub (r * (1 - 1 / ((n : ℝ) + 2))) hrn_pos hrn_lt
  change ∀ᵐ z ∂volume.restrict (Metric.ball z₀ (r * (1 - 1 / ((n : ℝ) + 2)))), f z = 0 at h
  rw [ae_iff] at h
  rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h

/-- Integration by parts on a ball against a smooth function with compact support in the ball. -/
private lemma integral_mul_dx_ball {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ} {φ : ℂ → ℝ}
    (hu : ContDiff ℝ smTop u) (hφ : ContDiff ℝ smTop φ)
    (hφ_cs : HasCompactSupport φ) (hφ_ts : tsupport φ ⊆ Metric.ball z₀ r) :
    ∫ z in Metric.ball z₀ r, u z * dx φ z = -∫ z in Metric.ball z₀ r, dx u z * φ z := by
  let f : ℂ → ℝ := fun z => u z * φ z
  have hf_cd : ContDiff ℝ smTop f := hu.mul hφ
  have hf_ts : tsupport f ⊆ Metric.ball z₀ r := (closure_minimal (fun z hz => by by_contra hnc; exact hz (by change u z * φ z = 0; rw [image_eq_zero_of_notMem_tsupport hnc, mul_zero])) (isClosed_tsupport φ)).trans hφ_ts
  have hdxf_eq : ∀ z, dx f z = dx u z * φ z + u z * dx φ z := fun z => by
    exact dx_mul_real (hu.differentiable smTop_ne_zero) (hφ.differentiable smTop_ne_zero) z
  have hdxf_zero : ∀ z ∉ Metric.ball z₀ r, dx f z = 0 := fun z hz => by
    have hnc : z ∉ tsupport f := fun hm => hz (hf_ts hm)
    exact dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnc)
      fun w hw => image_eq_zero_of_notMem_tsupport hw)
  have hdxf_int : Integrable (dx f) volume :=
    (contDiff_dx hf_cd).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hφ_cs.mul_left).isCompact fun z hz => by
        by_contra hnc
        apply hz; change dx f z = 0; exact dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnc)
          fun w hw => image_eq_zero_of_notMem_tsupport hw))
  have hsum0 : ∫ z in Metric.ball z₀ r, dx f z = 0 := by
    rw [show ∫ z in Metric.ball z₀ r, dx f z = ∫ z : ℂ, dx f z from
      setIntegral_eq_integral_of_forall_compl_eq_zero hdxf_zero]
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (g := dx f)]
    have hme_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by apply Complex.ext <;> simp
    change ∫ p : ℝ × ℝ, dx f (Complex.measurableEquivRealProd.symm p) ∂volume = 0
    simp_rw [hme_eq]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    rw [integral_prod_symm (fun p : ℝ × ℝ => dx f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ((Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hdxf_int).congr (Filter.Eventually.of_forall fun p => by dsimp only [Function.comp_apply]; rw [hme_eq]))]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.zero_apply]
    let g : ℝ → ℝ := fun x => f (x + y * Complex.I)
    let R : ℝ := ‖z₀‖ + r + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hgf : ∀ x : ℝ, HasDerivAt g (dx f ((x : ℂ) + y * Complex.I)) x := fun x => by
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
      have hd := (hf_cd.differentiable smTop_ne_zero ((x : ℂ) + y * Complex.I)).hasFDerivAt.comp_hasDerivAt x hlin
      exact hd.congr_deriv (dx_eq_fderiv (hf_cd.differentiable smTop_ne_zero _)).symm
    have hg0 : ∀ x, R ≤ |x| → g x = 0 := fun x hx => by
      dsimp [g]; refine image_eq_zero_of_notMem_tsupport fun hm => ?_
      have hb := Metric.mem_ball.mp (hf_ts hm); rw [dist_eq_norm] at hb
      have hre : |x| ≤ ‖(x : ℂ) + y * Complex.I‖ := by
        simpa [Complex.add_re, Complex.mul_re] using Complex.abs_re_le_norm ((x : ℂ) + y * Complex.I)
      have htri : ‖(x : ℂ) + y * Complex.I‖ ≤ ‖(x : ℂ) + y * Complex.I - z₀‖ + ‖z₀‖ := by
        simpa using norm_add_le ((x : ℂ) + y * Complex.I - z₀) z₀
      linarith
    have hdg0 : ∀ x, R ≤ |x| → dx f (x + y * Complex.I) = 0 := fun x hx =>
      hdxf_zero _ fun hm => by
        have hb := Metric.mem_ball.mp hm; rw [dist_eq_norm] at hb
        have hre : |x| ≤ ‖(x : ℂ) + y * Complex.I‖ := by
          simpa [Complex.add_re, Complex.mul_re] using Complex.abs_re_le_norm ((x : ℂ) + y * Complex.I)
        have htri : ‖(x : ℂ) + y * Complex.I‖ ≤ ‖(x : ℂ) + y * Complex.I - z₀‖ + ‖z₀‖ := by
          simpa using norm_add_le ((x : ℂ) + y * Complex.I - z₀) z₀
        linarith
    change ∫ x : ℝ, dx f ((x : ℂ) + (y : ℂ) * Complex.I) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) (fun x hx => by
      apply hdg0; rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)]
    rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hgf x)
      (((contDiff_dx hf_cd).continuous.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable _ _)]
    rw [hg0 R (by rw [abs_of_pos hR]), hg0 (-R) (by rw [abs_neg, abs_of_pos hR]), sub_self]
  have hi1 : IntegrableOn (fun z => dx u z * φ z) (Metric.ball z₀ r) :=
    (((contDiff_dx hu).continuous.mul hφ.continuous).continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set Metric.ball_subset_closedBall
  have hi2 : IntegrableOn (fun z => u z * dx φ z) (Metric.ball z₀ r) :=
    ((hu.continuous.mul (contDiff_dx hφ).continuous).continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set Metric.ball_subset_closedBall
  simp_rw [hdxf_eq] at hsum0
  rw [integral_add hi1 hi2] at hsum0; linarith

private lemma integral_mul_dy_ball {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {u : ℂ → ℝ} {φ : ℂ → ℝ}
    (hu : ContDiff ℝ smTop u) (hφ : ContDiff ℝ smTop φ)
    (hφ_cs : HasCompactSupport φ) (hφ_ts : tsupport φ ⊆ Metric.ball z₀ r) :
    ∫ z in Metric.ball z₀ r, u z * dy φ z = -∫ z in Metric.ball z₀ r, dy u z * φ z := by
  let f : ℂ → ℝ := fun z => u z * φ z
  have hf_cd : ContDiff ℝ smTop f := hu.mul hφ
  have hf_ts : tsupport f ⊆ Metric.ball z₀ r := (closure_minimal (fun z hz => by by_contra hnc; exact hz (by change u z * φ z = 0; rw [image_eq_zero_of_notMem_tsupport hnc, mul_zero])) (isClosed_tsupport φ)).trans hφ_ts
  have hdyf_eq : ∀ z, dy f z = dy u z * φ z + u z * dy φ z := fun z => by
    exact dy_mul_real (hu.differentiable smTop_ne_zero) (hφ.differentiable smTop_ne_zero) z
  have hdyf_zero : ∀ z ∉ Metric.ball z₀ r, dy f z = 0 := fun z hz => by
    have hnc : z ∉ tsupport f := fun hm => hz (hf_ts hm)
    exact dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnc)
      fun w hw => image_eq_zero_of_notMem_tsupport hw)
  have hdyf_int : Integrable (dy f) volume :=
    (contDiff_dy hf_cd).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hφ_cs.mul_left).isCompact fun z hz => by
        by_contra hnc
        apply hz; exact dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hnc)
          fun w hw => image_eq_zero_of_notMem_tsupport hw))
  have hsum0 : ∫ z in Metric.ball z₀ r, dy f z = 0 := by
    rw [show ∫ z in Metric.ball z₀ r, dy f z = ∫ z : ℂ, dy f z from
      setIntegral_eq_integral_of_forall_compl_eq_zero hdyf_zero]
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (g := dy f)]
    have hme_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p => by apply Complex.ext <;> simp
    change ∫ p : ℝ × ℝ, dy f (Complex.measurableEquivRealProd.symm p) ∂volume = 0
    simp_rw [hme_eq]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    rw [integral_prod (fun p : ℝ × ℝ => dy f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ((Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hdyf_int).congr (Filter.Eventually.of_forall fun p => by dsimp only [Function.comp_apply]; rw [hme_eq]))]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.zero_apply]
    let g : ℝ → ℝ := fun y => f (x + y * Complex.I)
    let R : ℝ := ‖z₀‖ + r + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hgf : ∀ y : ℝ, HasDerivAt g (dy f ((x : ℂ) + (y : ℂ) * Complex.I)) y := fun y => by
      have hlin : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      have hd := (hf_cd.differentiable smTop_ne_zero ((x : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.comp_hasDerivAt y hlin
      exact hd.congr_deriv (dy_eq_fderiv (hf_cd.differentiable smTop_ne_zero _)).symm
    have hg0 : ∀ y, R ≤ |y| → g y = 0 := fun y hy => by
      dsimp [g]; refine image_eq_zero_of_notMem_tsupport fun hm => ?_
      have hb := Metric.mem_ball.mp (hf_ts hm); rw [dist_eq_norm] at hb
      have him : |y| ≤ ‖(x : ℂ) + y * Complex.I‖ := by
        simpa [Complex.add_im, Complex.mul_im] using Complex.abs_im_le_norm ((x : ℂ) + y * Complex.I)
      have htri : ‖(x : ℂ) + y * Complex.I‖ ≤ ‖(x : ℂ) + y * Complex.I - z₀‖ + ‖z₀‖ := by
        simpa using norm_add_le ((x : ℂ) + y * Complex.I - z₀) z₀
      linarith
    have hdg0 : ∀ y, R ≤ |y| → dy f (x + y * Complex.I) = 0 := fun y hy =>
      hdyf_zero _ fun hm => by
        have hb := Metric.mem_ball.mp hm; rw [dist_eq_norm] at hb
        have him : |y| ≤ ‖(x : ℂ) + y * Complex.I‖ := by
          simpa [Complex.add_im, Complex.mul_im] using Complex.abs_im_le_norm ((x : ℂ) + y * Complex.I)
        have htri : ‖(x : ℂ) + y * Complex.I‖ ≤ ‖(x : ℂ) + y * Complex.I - z₀‖ + ‖z₀‖ := by
          simpa using norm_add_le ((x : ℂ) + y * Complex.I - z₀) z₀
        linarith
    change ∫ y : ℝ, dy f ((x : ℂ) + (y : ℂ) * Complex.I) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) (fun y hy => by
      apply hdg0; rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)]
    rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hgf y)
      (((contDiff_dy hf_cd).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)]
    rw [hg0 R (by rw [abs_of_pos hR]), hg0 (-R) (by rw [abs_neg, abs_of_pos hR]), sub_self]
  have hi1 : IntegrableOn (fun z => dy u z * φ z) (Metric.ball z₀ r) :=
    (((contDiff_dy hu).continuous.mul hφ.continuous).continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set Metric.ball_subset_closedBall
  have hi2 : IntegrableOn (fun z => u z * dy φ z) (Metric.ball z₀ r) :=
    ((hu.continuous.mul (contDiff_dy hφ).continuous).continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set Metric.ball_subset_closedBall
  simp_rw [hdyf_eq] at hsum0
  rw [integral_add hi1 hi2] at hsum0; linarith

private lemma eq_zero_on_ball_of_integral_mul_eq_zero {z₀ : ℂ} {r : ℝ}
    {F : ℂ → ℝ} (hF : ContinuousOn F (Metric.ball z₀ r))
    (h0 : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
      ∫ z in Metric.ball z₀ r, F z * φ z = 0) :
    ∀ z ∈ Metric.ball z₀ r, F z = 0 := by
  have hpos : ∀ {G : ℂ → ℝ}, ContinuousOn G (Metric.ball z₀ r) →
      (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r →
        ∫ z in Metric.ball z₀ r, G z * φ z = 0) →
      ∀ z ∈ Metric.ball z₀ r, ¬ 0 < G z := fun {G} hG hG0 z hz hGz => by
    obtain ⟨δ, hδ, hG_pos⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (Metric.isOpen_ball.mem_nhds hz))
      (G z / 2) (by linarith)
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    let ρ : ℝ := min δ ε / 2
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρ_sub : Metric.ball z ρ ⊆ Metric.ball z₀ r :=
      (Metric.ball_subset_ball (by dsimp [ρ]; linarith [min_le_right δ ε])).trans hball_sub
    obtain ⟨ζ, hζ_cd, hζ_cs, hζ_one, _, hζ_ts⟩ := exists_radial_cutoff z (show 0 < ρ / 2 by linarith) (by linarith : ρ / 2 < ρ)
    let φ : ℂ → ℝ := fun w => ζ w ^ 2
    have hφ_cd : ContDiff ℝ smTop φ := hζ_cd.pow 2
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact hζ_cs.isCompact fun w hw => by
        by_contra hnc; exact hw (by simp [φ, image_eq_zero_of_notMem_tsupport hnc])
    have hφ_ts : tsupport φ ⊆ Metric.ball z₀ r :=
      Set.Subset.trans (closure_minimal (fun w hw => by
        by_contra hnc; apply hw; simp [φ, image_eq_zero_of_notMem_tsupport hnc])
        (isClosed_tsupport ζ)) (hζ_ts.trans hρ_sub)
    have hφ_nn : ∀ w, 0 ≤ φ w := fun w => sq_nonneg _
    have hG_lo : ∀ w ∈ Metric.ball z ρ, G z / 2 ≤ G w := fun w hw => by
      have hd : dist w z < δ := (Metric.mem_ball.mp hw).trans_le (by dsimp [ρ]; linarith [min_le_left δ ε])
      have := hG_pos hd; rw [Real.dist_eq, abs_lt] at this; linarith
    have hint_f : IntegrableOn (fun w => G w * φ w) (Metric.ball z₀ r) := by
      have hcz : ContinuousOn (fun w => G w * φ w) (tsupport φ) := (hG.mono hφ_ts).mul hφ_cd.continuous.continuousOn
      obtain ⟨M, hM⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn hcz
      refine (integrableOn_const (μ := volume) (C := max M 0) (hs := (measure_ball_lt_top (μ := volume) (x := z₀) (r := r)).ne)).mono'
        ((hG.aestronglyMeasurable Metric.isOpen_ball.measurableSet).mul hφ_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w _
      by_cases hm : w ∈ tsupport φ
      · exact (hM w hm).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hm, mul_zero, norm_zero]; exact le_max_right _ _
    have hge_ball : ∫ w in Metric.ball z (ρ / 2), G w * φ w ≤ ∫ w in Metric.ball z₀ r, G w * φ w := by
      refine setIntegral_mono_set hint_f ?_ (Eventually.of_forall fun w hw => hρ_sub (Metric.ball_subset_ball (by linarith) hw))
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w _
      by_cases hw : w ∈ Metric.ball z ρ
      · exact mul_nonneg (by linarith [hG_lo w hw]) (hφ_nn w)
      · have hnc : w ∉ tsupport φ := fun hm => hw (hζ_ts ((closure_minimal (fun u hu => by
          by_contra hc; apply hu; simp [φ, image_eq_zero_of_notMem_tsupport hc]) (isClosed_tsupport ζ)) hm))
        change 0 ≤ G w * φ w; rw [image_eq_zero_of_notMem_tsupport hnc, mul_zero]
    have hpos_small : 0 < ∫ w in Metric.ball z (ρ / 2), G w * φ w := by
      have h1 : (G z / 2) * volume.real (Metric.ball z (ρ / 2)) ≤ ∫ w in Metric.ball z (ρ / 2), G w * φ w := by
        have hcz : ∫ _ in Metric.ball z (ρ / 2), (G z / 2) = (G z / 2) * volume.real (Metric.ball z (ρ / 2)) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [← hcz]
        refine setIntegral_mono_on (integrableOn_const (hs := (measure_ball_lt_top (μ := volume) (x := z) (r := ρ / 2)).ne))
          (hint_f.mono_set ((Metric.ball_subset_ball (by linarith)).trans hρ_sub)) Metric.isOpen_ball.measurableSet
          fun w hw => ?_
        have hφ1 : φ w = 1 := by
          dsimp [φ]; rw [hζ_one w (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le)]; norm_num
        rw [hφ1, mul_one]; exact hG_lo w (Metric.ball_subset_ball (by linarith) hw)
      have hv_pos : 0 < volume.real (Metric.ball z (ρ / 2)) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume z (by linarith)).ne' measure_ball_lt_top.ne
      linarith [mul_pos (show 0 < G z / 2 by linarith) hv_pos]
    linarith [hG0 φ hφ_cd hφ_cs hφ_ts]
  intro z hz
  rcases lt_trichotomy (F z) 0 with hlt | heq | hgt
  · exact (hpos hF.neg (fun φ hcd hcs hts => by
      have := h0 φ hcd hcs hts
      change ∫ w in Metric.ball z₀ r, -F w * φ w = 0
      simpa [neg_mul, integral_neg] using congrArg Neg.neg this) z hz (by change 0 < -F z; linarith)).elim
  · exact heq
  · exact (hpos hF h0 z hz hgt).elim

/-- Convert `∀ m, LocalHs z₀ r₀ m u r_hi` into a genuine `C^∞` representative on `ball z₀ r_lo` (`r_lo < r_hi < r₀`)! -/
lemma smooth_rep_of_localHs {z₀ : ℂ} {r₀ r_lo r_hi : ℝ}
    (hr₀ : 0 < r₀) (hlo : 0 < r_lo) (hlh : r_lo < r_hi) (hhi : r_hi < r₀) {u : ℂ → ℂ}
    (hu : ∀ m : ℕ, LocalHs z₀ r₀ m u r_hi) :
    ∃ u_sm : ℂ → ℂ, ContDiff ℝ smTop u_sm ∧
      u_sm =ᵐ[volume.restrict (Metric.ball z₀ r_lo)] u := by
  obtain ⟨ζ, hζ_cd, _, hζ_one, hζ_out, hζ_ts⟩ := exists_radial_cutoff z₀ hlo hlh
  have hpc : ContDiff ℝ smTop (perWrap z₀ r₀ (fun z => (ζ z : ℂ))) :=
    contDiff_perWrap hr₀ (show 0 < r₀ - r_hi by linarith) (Complex.ofRealCLM.contDiff.comp hζ_cd)
      (fun z hz => by simp [hζ_out z (by linarith)])
  let v : ℝ × ℝ → ℂ := fun p => (ζ (toC_sq z₀ r₀ p) : ℂ) * u (toC_sq z₀ r₀ p)
  have hv_ae_m : ∀ m : ℕ, ∃ g : ℝ × ℝ → ℂ, MemLp g 2 μT2 ∧ InHs m (fcoeff2 g) ∧
      v =ᵐ[μT2] fun p => perWrap z₀ r₀ (fun z => (ζ z : ℂ)) p * g p := fun m => by
    obtain ⟨g, hglp, hgs, hgae⟩ := hu m
    refine ⟨g, hglp, hgs, ?_⟩
    filter_upwards [ae_mem_μT2, hgae] with p hp hgp
    rw [perWrap_eq_on_Icc z₀ r₀ (Set.Ioc_subset_Icc_self hp.1) (Set.Ioc_subset_Icc_self hp.2)
      (fun z hz => by simp [hζ_out z (by linarith)])]
    dsimp [v]
    by_cases hlt : ‖toC_sq z₀ r₀ p - z₀‖ < r_hi
    · rw [hgp hlt]
    · simp [hζ_out _ (not_lt.mp hlt)]
  have hv_lp : MemLp v 2 μT2 := by
    obtain ⟨g, hglp, _, hvae⟩ := hv_ae_m 0
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hpc.continuous.continuousOn
    exact (memLp_bdd_mul hglp hpc.continuous.aestronglyMeasurable
      (ae_mem_μT2.mono fun p hp => hM p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩)).ae_eq hvae.symm
  have hv_s : ∀ m : ℕ, InHs m (fcoeff2 v) := fun m => by
    obtain ⟨g, hglp, hgs, hvae⟩ := hv_ae_m m
    rw [fcoeff2_congr_ae hvae]
    exact inHs_smooth_mul hpc (perWrap_isPer2 z₀ r₀ _) (hglp.integrable one_le_two) hgs
  let w : ℝ × ℝ → ℂ := torusEval (fcoeff2 v)
  have hw_cd : ContDiff ℝ smTop w := contDiff_torusEval hv_s
  have hw_l1 : Summable (fun k => ‖fcoeff2 v k‖) := summable_norm_of_inHs le_rfl (hv_s 2)
  have hw_ae : w =ᵐ[μT2] v := by
    have h0 := fcoeff2_eq_zero_imp_integral_sq_zero ((memLp_μT2_of_cont hw_cd.continuous).sub hv_lp) fun k => by
      change fcoeff2 (fun p => w p - v p) k = 0
      rw [fcoeff2_sub (integrable_μT2_of_cont hw_cd.continuous) (hv_lp.integrable one_le_two) k,
        fcoeff2_torusEval hw_l1 k, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _)
      ((memLp_two_iff_integrable_sq ((memLp_μT2_of_cont hw_cd.continuous).sub hv_lp).aestronglyMeasurable.norm).mp
        ((memLp_μT2_of_cont hw_cd.continuous).sub hv_lp).norm)).mp h0
    filter_upwards [hae0] with p hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
  let u_sm : ℂ → ℂ := fun z => w (ofC_sq z₀ r₀ z)
  have hu_sm_cd : ContDiff ℝ smTop u_sm := hw_cd.comp (contDiff_ofC_sq z₀ r₀)
  refine ⟨u_sm, hu_sm_cd, ?_⟩
  have hsub_ae : ∀ᵐ p ∂μT2, ‖toC_sq z₀ r₀ p - z₀‖ < r_lo → w p = u (toC_sq z₀ r₀ p) :=
    hw_ae.mono fun p hp hlt => by rw [hp]; dsimp [v]; rw [hζ_one _ hlt.le]; simp
  exact ae_ofC_eq_of_ae_toC hr₀ (by linarith) hsub_ae

/-- Linear elliptic interior regularity on a ball `B(z₀, r₀)`:
    a weak `H¹` solution of `div(w ∇Y) = c Y + g` with smooth `w > 0, c, g` agrees a.e.
    on `B(z₀, r₀ / 2)` with a `C^∞` function `Y_sm` satisfying the classical PDE pointwise. -/
lemma linear_elliptic_smooth {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {w c g Y Yx Yy : ℂ → ℝ}
    (hw_cd : ContDiffOn ℝ smTop w (Metric.ball z₀ r₀))
    (hc_cd : ContDiffOn ℝ smTop c (Metric.ball z₀ r₀))
    (hg_cd : ContDiffOn ℝ smTop g (Metric.ball z₀ r₀))
    (hw_pos : ∀ z ∈ Metric.ball z₀ r₀, 0 < w z)
    (hY_l2 : MemLp Y 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hYx_l2 : MemLp Yx 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hYy_l2 : MemLp Yy 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hwg : HasWeakGrad (Metric.ball z₀ r₀) (fun z => (Y z : ℂ)) (fun z => (Yx z : ℂ)) (fun z => (Yy z : ℂ)))
    (hpde : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀, (w z * (Yx z * dx φ z + Yy z * dy φ z) + (c z * Y z + g z) * φ z) = 0) :
    ∃ Y_sm : ℂ → ℝ, ContDiff ℝ smTop Y_sm ∧
      Y_sm =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] Y ∧
      dx Y_sm =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] Yx ∧
      dy Y_sm =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] Yy ∧
      (∀ z ∈ Metric.ball z₀ (r₀ / 2),
        dx (fun u => w u * dx Y_sm u) z + dy (fun u => w u * dy Y_sm u) z = c z * Y_sm z + g z) := by
  let r₀' : ℝ := 7 * r₀ / 8
  have hr₀' : 0 < r₀' := by dsimp [r₀']; positivity
  have hr₀'_lt : r₀' < r₀ := by dsimp [r₀']; linarith
  have hsub_r' : Metric.ball z₀ r₀' ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball hr₀'_lt.le
  have hcl_sub : Metric.closedBall z₀ r₀' ⊆ Metric.ball z₀ r₀ := Metric.closedBall_subset_ball hr₀'_lt
  have hY_l2' : MemLp Y 2 (volume.restrict (Metric.ball z₀ r₀')) := hY_l2.mono_measure (Measure.restrict_mono hsub_r' le_rfl)
  have hYx_l2' : MemLp Yx 2 (volume.restrict (Metric.ball z₀ r₀')) := hYx_l2.mono_measure (Measure.restrict_mono hsub_r' le_rfl)
  have hYy_l2' : MemLp Yy 2 (volume.restrict (Metric.ball z₀ r₀')) := hYy_l2.mono_measure (Measure.restrict_mono hsub_r' le_rfl)
  have hwg_rest : ∀ {f : ℂ → ℂ} {φ : ℂ → ℝ}, tsupport φ ⊆ Metric.ball z₀ r₀' →
      ∫ z in Metric.ball z₀ r₀, f z * (φ z : ℂ) = ∫ z in Metric.ball z₀ r₀', f z * (φ z : ℂ) := fun {f} {φ} hts =>
    setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_r'
      (fun z _ hnot => by simp [image_eq_zero_of_notMem_tsupport fun hm => hnot (hts hm)])
  have hwg' : HasWeakGrad (Metric.ball z₀ r₀') (fun z => (Y z : ℂ)) (fun z => (Yx z : ℂ)) (fun z => (Yy z : ℂ)) :=
    ⟨fun φ hcd hcs hts => by
        have h1 := hwg.1 φ hcd hcs (hts.trans hsub_r')
        have hts_dx : tsupport (dx φ) ⊆ Metric.ball z₀ r₀' := (tsupport_dx_subset φ).trans hts
        rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_r'
              (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts_dx hm)]),
            setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_r'
              (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)])] at h1
        exact h1,
     fun φ hcd hcs hts => by
        have h1 := hwg.2 φ hcd hcs (hts.trans hsub_r')
        have hts_dy : tsupport (dy φ) ⊆ Metric.ball z₀ r₀' := (tsupport_dy_subset φ).trans hts
        rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_r'
              (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts_dy hm)]),
            setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_r'
              (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)])] at h1
        exact h1⟩
  have hmem_L0 : ∀ {f : ℂ → ℂ}, MemLp f 2 (volume.restrict (Metric.ball z₀ r₀')) →
      LocalHs z₀ r₀' 0 f (3 * r₀ / 4) := fun {f} hf => by
    let f_ext : ℂ → ℂ := (Metric.ball z₀ r₀').indicator f
    have hf_sq : MemLp f_ext 2 (volume.restrict (sqIoc z₀ r₀')) :=
      (memLp_indicator_of_restrict Metric.isOpen_ball.measurableSet hf).restrict (sqIoc z₀ r₀')
    have hgt := memLp_toC_sq hr₀' hf_sq
    refine ⟨fun p => f_ext (toC_sq z₀ r₀' p), hgt,
      (hasSum_sq_fcoeff2 hgt).summable.congr fun k => by simp, ?_⟩
    exact Filter.Eventually.of_forall fun p hlt =>
      Set.indicator_of_mem (Metric.mem_ball.mpr (by rw [dist_eq_norm]; dsimp [r₀']; linarith)) f
  have hdxw_cd : ContDiffOn ℝ smTop (dx w) (Metric.ball z₀ r₀) := by
    intro z hz
    have h1 := (hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := smTop)
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)
    have h2 : ContDiffAt ℝ smTop (fun u => fderiv ℝ w u 1) z := h1.clm_apply contDiffAt_const
    refine (h2.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu =>
      dx_eq_fderiv ((hw_cd.differentiableOn smTop_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hu)))).contDiffWithinAt
  have hdyw_cd : ContDiffOn ℝ smTop (dy w) (Metric.ball z₀ r₀) := by
    intro z hz
    have h1 := (hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := smTop)
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)
    have h2 : ContDiffAt ℝ smTop (fun u => fderiv ℝ w u Complex.I) z := h1.clm_apply contDiffAt_const
    refine (h2.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu =>
      dy_eq_fderiv ((hw_cd.differentiableOn smTop_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hu)))).contDiffWithinAt
  let α₁ : ℂ → ℂ := fun z => ((-dx w z / w z : ℝ) : ℂ)
  let α₂ : ℂ → ℂ := fun z => ((-dy w z / w z : ℝ) : ℂ)
  let β : ℂ → ℂ := fun z => ((c z / w z : ℝ) : ℂ)
  let γ : ℂ → ℂ := fun z => ((g z / w z : ℝ) : ℂ)
  have hα₁_cd : ContDiffOn ℝ smTop α₁ (Metric.ball z₀ r₀) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hdxw_cd.neg.div hw_cd fun z hz => (hw_pos z hz).ne')
  have hα₂_cd : ContDiffOn ℝ smTop α₂ (Metric.ball z₀ r₀) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hdyw_cd.neg.div hw_cd fun z hz => (hw_pos z hz).ne')
  have hβ_cd : ContDiffOn ℝ smTop β (Metric.ball z₀ r₀) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hc_cd.div hw_cd fun z hz => (hw_pos z hz).ne')
  have hγ_cd : ContDiffOn ℝ smTop γ (Metric.ball z₀ r₀) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hg_cd.div hw_cd fun z hz => (hw_pos z hz).ne')
  let F : ℂ → ℂ := fun z => α₁ z * (Yx z : ℂ) + α₂ z * (Yy z : ℂ) + β z * (Y z : ℂ) + γ z
  have hlap : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀' →
      ∫ z in Metric.ball z₀ r₀', ((Yx z : ℂ) * (dx φ z : ℂ) + (Yy z : ℂ) * (dy φ z : ℂ)) =
      -∫ z in Metric.ball z₀ r₀', F z * (φ z : ℂ) := by
    intro φ hφ_cd hφ_cs hφ_ts
    have hφ_ts0 : tsupport φ ⊆ Metric.ball z₀ r₀ := hφ_ts.trans hsub_r'
    let ψ : ℂ → ℝ := fun z => if z ∈ Metric.ball z₀ r₀ then φ z / w z else 0
    have hψ_cd : ContDiff ℝ smTop ψ := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : z ∈ Metric.ball z₀ r₀
      · refine (hφ_cd.contDiffAt.div (hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)) (hw_pos z hz).ne').congr_of_eventuallyEq ?_
        exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu => by
          change ψ u = φ u / w u; dsimp [ψ]; exact ite_eq_left hu
      · have hnc : z ∉ tsupport φ := fun hm => hz (hφ_ts0 hm)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnc) fun u hu => by
            change ψ u = 0; dsimp [ψ]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hu])
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun z hz => by
        by_contra hnc
        exact hz (by dsimp [ψ]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnc])
    have hψ_ts : tsupport ψ ⊆ Metric.ball z₀ r₀' :=
      (closure_minimal (fun z hz => by
        by_contra hnc; apply hz; dsimp [ψ]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hnc])
        (isClosed_tsupport φ)).trans hφ_ts
    have h0 := hpde ψ hψ_cd hψ_cs (hψ_ts.trans hsub_r')
    have hdx_ψ : ∀ z ∈ Metric.ball z₀ r₀, w z * dx ψ z = dx φ z - (dx w z / w z) * φ z := fun z hz => by
      have hw_d := (hw_cd.differentiableOn smTop_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      have hφ_d := hφ_cd.differentiable smTop_ne_zero z
      have hev : (fun t : ℝ => ψ (z + (t : ℂ))) =ᶠ[nhds 0] fun t : ℝ => φ (z + (t : ℂ)) / w (z + (t : ℂ)) := by
        have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
        have h0 : ∀ᶠ y : ℂ in nhds (z + (0 : ℝ)), ψ y = φ y / w y := by
          rw [Complex.ofReal_zero, add_zero]
          exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu => ite_eq_left hu
        exact hc.tendsto.eventually h0
      have hhd_φ : HasDerivAt (fun t : ℝ => φ (z + (t : ℂ))) (dx φ z) 0 :=
        (hasDerivAt_x_comp hφ_d).congr_deriv (dx_eq_fderiv hφ_d).symm
      have hhd_w : HasDerivAt (fun t : ℝ => w (z + (t : ℂ))) (dx w z) 0 :=
        (hasDerivAt_x_comp hw_d).congr_deriv (dx_eq_fderiv hw_d).symm
      have hdq := (hhd_φ.div hhd_w (by simpa using (hw_pos z hz).ne')).congr_of_eventuallyEq hev
      change w z * deriv (fun t : ℝ => ψ (z + (t : ℂ))) 0 = _
      rw [hdq.deriv]; simp only [Complex.ofReal_zero, add_zero]
      field_simp [(hw_pos z hz).ne']
    have hdy_ψ : ∀ z ∈ Metric.ball z₀ r₀, w z * dy ψ z = dy φ z - (dy w z / w z) * φ z := fun z hz => by
      have hw_d := (hw_cd.differentiableOn smTop_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      have hφ_d := hφ_cd.differentiable smTop_ne_zero z
      have hev : (fun t : ℝ => ψ (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0]
          fun t : ℝ => φ (z + Complex.I * (t : ℂ)) / w (z + Complex.I * (t : ℂ)) := by
        have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
        have h0 : ∀ᶠ y : ℂ in nhds (z + Complex.I * (0 : ℝ)), ψ y = φ y / w y := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]
          exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu => ite_eq_left hu
        exact hc.tendsto.eventually h0
      have hhd_φ : HasDerivAt (fun t : ℝ => φ (z + Complex.I * (t : ℂ))) (dy φ z) 0 :=
        (hasDerivAt_y_comp hφ_d).congr_deriv (dy_eq_fderiv hφ_d).symm
      have hhd_w : HasDerivAt (fun t : ℝ => w (z + Complex.I * (t : ℂ))) (dy w z) 0 :=
        (hasDerivAt_y_comp hw_d).congr_deriv (dy_eq_fderiv hw_d).symm
      have hdq := (hhd_φ.div hhd_w (by simpa using (hw_pos z hz).ne')).congr_of_eventuallyEq hev
      change w z * deriv (fun t : ℝ => ψ (z + Complex.I * (t : ℂ))) 0 = _
      rw [hdq.deriv]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
      field_simp [(hw_pos z hz).ne']
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r₀')) :=
      ⟨by simpa using measure_ball_lt_top (μ := volume) (x := z₀) (r := r₀')⟩
    have hrew : ∫ z in Metric.ball z₀ r₀, (w z * (Yx z * dx ψ z + Yy z * dy ψ z) + (c z * Y z + g z) * ψ z) =
        ∫ z in Metric.ball z₀ r₀', ((Yx z * dx φ z + Yy z * dy φ z) +
          ((-dx w z / w z) * Yx z + (-dy w z / w z) * Yy z + (c z / w z) * Y z + g z / w z) * φ z) := by
      have h1 : ∫ z in Metric.ball z₀ r₀, (w z * (Yx z * dx ψ z + Yy z * dy ψ z) + (c z * Y z + g z) * ψ z) =
          ∫ z in Metric.ball z₀ r₀', (w z * (Yx z * dx ψ z + Yy z * dy ψ z) + (c z * Y z + g z) * ψ z) :=
        setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_r' fun z _ hnot => by
          have hnc : z ∉ tsupport ψ := fun hm => hnot (hψ_ts hm)
          have hev : ψ =ᶠ[nhds z] 0 := Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnc)
            fun u hu => image_eq_zero_of_notMem_tsupport hu
          have hdx0 : dx ψ z = 0 := dx_zero_of_ev_zero hev
          have hdy0 : dy ψ z = 0 := dy_zero_of_ev_zero hev
          rw [image_eq_zero_of_notMem_tsupport hnc, hdx0, hdy0]; ring
      rw [h1]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => by
        have hx := hdx_ψ z (hsub_r' hz); have hy := hdy_ψ z (hsub_r' hz)
        have hψz : ψ z = φ z / w z := by dsimp [ψ]; exact ite_eq_left (hsub_r' hz)
        rw [hψz]; linear_combination Yx z * hx + Yy z * hy
    rw [hrew] at h0
    have hi_1 : IntegrableOn (fun z => Yx z * dx φ z + Yy z * dy φ z) (Metric.ball z₀ r₀') := by
      obtain ⟨M1, hM1⟩ := (isCompact_closedBall z₀ r₀').exists_bound_of_continuousOn (contDiff_dx hφ_cd).continuous.continuousOn
      obtain ⟨M2, hM2⟩ := (isCompact_closedBall z₀ r₀').exists_bound_of_continuousOn (contDiff_dy hφ_cd).continuous.continuousOn
      exact (((hYx_l2'.integrable one_le_two).bdd_mul (c := max M1 0) (contDiff_dx hφ_cd).continuous.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
            exact (hM1 z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))).add
        ((hYy_l2'.integrable one_le_two).bdd_mul (c := max M2 0) (contDiff_dy hφ_cd).continuous.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
            exact (hM2 z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)))).congr
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.div_apply]; ring)
    have hi_2 : IntegrableOn (fun z => ((-dx w z / w z) * Yx z + (-dy w z / w z) * Yy z + (c z / w z) * Y z + g z / w z) * φ z)
        (Metric.ball z₀ r₀') := by
      have hmk : ∀ {a : ℂ → ℝ} {v : ℂ → ℝ}, ContDiffOn ℝ smTop a (Metric.ball z₀ r₀) →
          MemLp v 2 (volume.restrict (Metric.ball z₀ r₀')) →
          IntegrableOn (fun z => a z * v z * φ z) (Metric.ball z₀ r₀') := fun {a} {v} ha hv => by
        obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₀').exists_bound_of_continuousOn
          ((ha.continuousOn.mul hφ_cd.continuous.continuousOn).mono hcl_sub)
        exact ((hv.integrable one_le_two).bdd_mul (c := max M 0)
          ((ha.continuousOn.mono hsub_r').aestronglyMeasurable Metric.isOpen_ball.measurableSet
            |>.mul hφ_cd.continuous.aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
              exact (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))).congr
          (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.mul_apply]; ring)
      have h4 : IntegrableOn (fun z => (g z / w z) * φ z) (Metric.ball z₀ r₀') :=
        ((((hg_cd.div hw_cd fun z hz => (hw_pos z hz).ne').continuousOn.mul hφ_cd.continuous.continuousOn).mono hcl_sub).integrableOn_compact
          (isCompact_closedBall z₀ r₀')).mono_set Metric.ball_subset_closedBall
      exact ((((hmk (hdxw_cd.neg.div hw_cd fun z hz => (hw_pos z hz).ne') hYx_l2').add
        (hmk (hdyw_cd.neg.div hw_cd fun z hz => (hw_pos z hz).ne') hYy_l2')).add
        (hmk (hc_cd.div hw_cd fun z hz => (hw_pos z hz).ne') hY_l2')).add h4).congr
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.div_apply]; ring)
    have hi_real : ∫ z in Metric.ball z₀ r₀', (Yx z * dx φ z + Yy z * dy φ z) =
        -∫ z in Metric.ball z₀ r₀', ((-dx w z / w z) * Yx z + (-dy w z / w z) * Yy z + (c z / w z) * Y z + g z / w z) * φ z := by
      rw [integral_add hi_1 hi_2] at h0; linarith
    have hc_cast := congrArg Complex.ofReal hi_real
    change Complex.ofRealCLM (∫ z in Metric.ball z₀ r₀', (Yx z * dx φ z + Yy z * dy φ z)) = -Complex.ofRealCLM (∫ z in Metric.ball z₀ r₀', ((-dx w z / w z) * Yx z + (-dy w z / w z) * Yy z + (c z / w z) * Y z + g z / w z) * φ z) at hc_cast
    rw [← Complex.ofRealCLM.integral_comp_comm hi_1, ← Complex.ofRealCLM.integral_comp_comm hi_2] at hc_cast
    have hc' : ∫ z in Metric.ball z₀ r₀', ((Yx z : ℂ) * (dx φ z : ℂ) + (Yy z : ℂ) * (dy φ z : ℂ)) =
        -∫ z in Metric.ball z₀ r₀', ((-dx w z / w z : ℝ) * Yx z + (-dy w z / w z : ℝ) * Yy z + (c z / w z : ℝ) * Y z + g z / w z : ℝ) * (φ z : ℂ) := by
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_add, Complex.ofReal_mul] using hc_cast
    refine hc'.trans (congrArg Neg.neg (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
      dsimp only [F, α₁, α₂, β, γ]; push_cast; ring))
  let r : ℕ → ℝ := fun m => r₀ * (5 / 8 + 1 / (2 : ℝ) ^ (m + 3))
  have hr_pos : ∀ m, 0 < r m := fun m => by dsimp [r]; positivity
  have hr_hi : ∀ m, 5 * r₀ / 8 < r m := fun m => by
    dsimp [r]
    have hpos : 0 < 1 / (2 : ℝ) ^ (m + 3) := by positivity
    nlinarith [hr₀]
  have hr_lt : ∀ m, r m < r₀' := fun m => by
    dsimp [r, r₀']
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m + 3) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 3 m)
    have : 1 / (2 : ℝ) ^ (m + 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hpow
    nlinarith
  have hr_step : ∀ m, r (m + 1) < r m := fun m => by
    dsimp [r]
    have : (2 : ℝ) ^ (m + 3) < (2 : ℝ) ^ (m + 1 + 3) := pow_lt_pow_right₀ (by norm_num) (by omega)
    nlinarith [one_div_lt_one_div_of_lt (by positivity : 0 < (2 : ℝ) ^ (m + 3)) this]
  have hYc_l2' : MemLp (fun z => (Y z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₀')) :=
    (hY_l2'.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hY_l2'.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real]))
  have hYxc_l2' : MemLp (fun z => (Yx z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₀')) :=
    (hYx_l2'.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hYx_l2'.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real]))
  have hYyc_l2' : MemLp (fun z => (Yy z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₀')) :=
    (hYy_l2'.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hYy_l2'.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real]))
  have hF_l2' : MemLp F 2 (volume.restrict (Metric.ball z₀ r₀')) := by
    have hmul : ∀ {a : ℂ → ℂ} {v : ℂ → ℂ}, ContDiffOn ℝ smTop a (Metric.ball z₀ r₀) →
        MemLp v 2 (volume.restrict (Metric.ball z₀ r₀')) →
        MemLp (fun z => a z * v z) 2 (volume.restrict (Metric.ball z₀ r₀')) := fun {a} {v} ha hv => by
      obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₀').exists_bound_of_continuousOn (ha.continuousOn.mono hcl_sub)
      exact memLp_bdd_mul (c := max M 0) hv ((ha.continuousOn.mono hsub_r').aestronglyMeasurable Metric.isOpen_ball.measurableSet)
        (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
            exact (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left M 0))
    have hγ_l2 : MemLp γ 2 (volume.restrict (Metric.ball z₀ r₀')) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₀').exists_bound_of_continuousOn (hγ_cd.continuousOn.mono hcl_sub)
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r₀')) := ⟨by simpa using measure_ball_lt_top (μ := volume) (x := z₀) (r := r₀')⟩
      exact MemLp.of_bound ((hγ_cd.continuousOn.mono hsub_r').aestronglyMeasurable Metric.isOpen_ball.measurableSet)
        (max M 0) (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
                      exact (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
    exact (((hmul hα₁_cd hYxc_l2').add (hmul hα₂_cd hYyc_l2')).add (hmul hβ_cd hYc_l2')).add hγ_l2
  have hind : ∀ m : ℕ,
      LocalHs z₀ r₀' m (fun z => (Y z : ℂ)) (r m) ∧
      LocalHs z₀ r₀' m (fun z => (Yx z : ℂ)) (r m) ∧
      LocalHs z₀ r₀' m (fun z => (Yy z : ℂ)) (r m) := fun m => by
    induction m with
    | zero =>
      have hr0 : r 0 = 3 * r₀ / 4 := by dsimp [r]; norm_num; ring
      rw [hr0]; exact ⟨hmem_L0 hYc_l2', hmem_L0 hYxc_l2', hmem_L0 hYyc_l2'⟩
    | succ m ih =>
      have hF_m : LocalHs z₀ r₀' m F (r m) :=
        localHs_add
          (localHs_add
            (localHs_add
              (localHs_mul_smooth hr₀' (hr_lt m) (hr_pos m) (hα₁_cd.mono hsub_r') ih.2.1)
              (localHs_mul_smooth hr₀' (hr_lt m) (hr_pos m) (hα₂_cd.mono hsub_r') ih.2.2))
            (localHs_mul_smooth hr₀' (hr_lt m) (hr_pos m) (hβ_cd.mono hsub_r') ih.1))
          (localHs_of_contDiff hr₀' (hr_lt m) (hr_pos m) m (hγ_cd.mono hsub_r'))
      have hg := localHs_lap_gain hr₀' (hr_pos (m + 1)) (hr_step m) (hr_lt m) hwg' hlap
        hYc_l2' hYxc_l2' hYyc_l2' hF_l2' ih.1 ih.2.1 ih.2.2 hF_m
      exact ⟨localHs_mono (Nat.le_succ _) le_rfl hg.1, hg.2.1, hg.2.2⟩
  obtain ⟨Y_smc, hYsm_cd, hYsm_ae⟩ := smooth_rep_of_localHs hr₀' (by positivity : 0 < r₀ / 2)
    (by linarith : r₀ / 2 < 5 * r₀ / 8) (by dsimp [r₀']; linarith : 5 * r₀ / 8 < r₀')
    (fun m => localHs_mono le_rfl (hr_hi m).le (hind m).1)
  let Y_sm : ℂ → ℝ := fun z => (Y_smc z).re
  have hYsm_r : ContDiff ℝ smTop Y_sm := Complex.reCLM.contDiff.comp hYsm_cd
  have hYsm_ae_r : Y_sm =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] Y :=
    hYsm_ae.mono fun z hz => by dsimp [Y_sm]; rw [hz]; rfl
  have hsub_half : Metric.ball z₀ (r₀ / 2) ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball (by linarith)
  have hdx_ae : dx Y_sm =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] Yx := by
    have h0 := ae_eq_zero_of_integral_mul_eq_zero (by positivity : 0 < r₀ / 2)
      (by
        have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ (r₀ / 2))) :=
          ⟨by simpa using measure_ball_lt_top (μ := volume) (x := z₀) (r := r₀ / 2)⟩
        obtain ⟨Md, hMd⟩ := (isCompact_closedBall z₀ (r₀ / 2)).exists_bound_of_continuousOn (contDiff_dx hYsm_r).continuous.continuousOn
        have h1 : MemLp (fun z => (dx Y_sm z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (r₀ / 2))) :=
          MemLp.of_bound (Complex.continuous_ofReal.comp (contDiff_dx hYsm_r).continuous).aestronglyMeasurable (max Md 0)
            (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
                rw [Complex.norm_real]; exact (hMd z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
        have h2r := hYx_l2.mono_measure (Measure.restrict_mono hsub_half le_rfl)
        have h2 : MemLp (fun z => (Yx z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (r₀ / 2))) :=
          h2r.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable h2r.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real])
        exact h1.sub h2)
      fun φ hφ_cd hφ_cs hφ_ts => by
        have hts0 : tsupport φ ⊆ Metric.ball z₀ r₀ := hφ_ts.trans hsub_half
        have hts_dx : tsupport (dx φ) ⊆ Metric.ball z₀ (r₀ / 2) := (tsupport_dx_subset φ).trans hφ_ts
        have hsm_ibp : ∫ z in Metric.ball z₀ (r₀ / 2), (dx Y_sm z : ℂ) * (φ z : ℂ) =
            -∫ z in Metric.ball z₀ (r₀ / 2), (Y_sm z : ℂ) * (dx φ z : ℂ) := by
          have hr := integral_mul_dx_ball (by positivity : 0 < r₀ / 2) hYsm_r hφ_cd hφ_cs hφ_ts
          have hc := congrArg Complex.ofReal (show ∫ z in Metric.ball z₀ (r₀ / 2), dx Y_sm z * φ z =
              -∫ z in Metric.ball z₀ (r₀ / 2), Y_sm z * dx φ z by linarith)
          change Complex.ofRealCLM (∫ z in Metric.ball z₀ (r₀ / 2), dx Y_sm z * φ z) =
              -Complex.ofRealCLM (∫ z in Metric.ball z₀ (r₀ / 2), Y_sm z * dx φ z) at hc
          have h_i1 : IntegrableOn (fun z => dx Y_sm z * φ z) (Metric.ball z₀ (r₀ / 2)) :=
            (((contDiff_dx hYsm_r).continuous.mul hφ_cd.continuous).continuousOn.integrableOn_compact
              (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
          have h_i2 : IntegrableOn (fun z => Y_sm z * dx φ z) (Metric.ball z₀ (r₀ / 2)) :=
            ((hYsm_r.continuous.mul (contDiff_dx hφ_cd).continuous).continuousOn.integrableOn_compact
              (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
          rw [← Complex.ofRealCLM.integral_comp_comm h_i1, ← Complex.ofRealCLM.integral_comp_comm h_i2] at hc
          simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul] using hc
        have hwg_half : ∫ z in Metric.ball z₀ (r₀ / 2), (Y z : ℂ) * (dx φ z : ℂ) =
            -∫ z in Metric.ball z₀ (r₀ / 2), (Yx z : ℂ) * (φ z : ℂ) := by
          have h1 := hwg.1 φ hφ_cd hφ_cs hts0
          rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_half
                (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts_dx hm)]),
              setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_half
                (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hφ_ts hm)])] at h1
          exact h1
        have hcongr : ∫ z in Metric.ball z₀ (r₀ / 2), (Y_sm z : ℂ) * (dx φ z : ℂ) =
            ∫ z in Metric.ball z₀ (r₀ / 2), (Y z : ℂ) * (dx φ z : ℂ) :=
          integral_congr_ae (hYsm_ae_r.mono fun z hz => by dsimp only; rw [hz])
        have hi1 : IntegrableOn (fun z => (dx Y_sm z : ℂ) * (φ z : ℂ)) (Metric.ball z₀ (r₀ / 2)) :=
          (((Complex.continuous_ofReal.comp (contDiff_dx hYsm_r).continuous).mul (Complex.continuous_ofReal.comp hφ_cd.continuous)).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
        have hi2 : IntegrableOn (fun z => (Yx z : ℂ) * (φ z : ℂ)) (Metric.ball z₀ (r₀ / 2)) := by
          have hvr := hYx_l2.mono_measure (Measure.restrict_mono hsub_half le_rfl)
          have hvc : MemLp (fun z => (Yx z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (r₀ / 2))) :=
            hvr.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hvr.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real])
          exact integrableOn_mul_ofReal_cont hvc hφ_cd.continuous
        change ∫ z in Metric.ball z₀ (r₀ / 2), ((dx Y_sm z : ℂ) - (Yx z : ℂ)) * (φ z : ℂ) = 0
        simp_rw [sub_mul]; rw [integral_sub hi1 hi2, hsm_ibp, hcongr, hwg_half]; ring
    exact h0.mono fun z hz => by
      have := sub_eq_zero.mp hz
      simpa using congrArg Complex.re this
  have hdy_ae : dy Y_sm =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] Yy := by
    have h0 := ae_eq_zero_of_integral_mul_eq_zero (by positivity : 0 < r₀ / 2)
      (by
        have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ (r₀ / 2))) :=
          ⟨by simpa using measure_ball_lt_top (μ := volume) (x := z₀) (r := r₀ / 2)⟩
        obtain ⟨Md, hMd⟩ := (isCompact_closedBall z₀ (r₀ / 2)).exists_bound_of_continuousOn (contDiff_dy hYsm_r).continuous.continuousOn
        have h1 : MemLp (fun z => (dy Y_sm z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (r₀ / 2))) :=
          MemLp.of_bound (Complex.continuous_ofReal.comp (contDiff_dy hYsm_r).continuous).aestronglyMeasurable (max Md 0)
            (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
                rw [Complex.norm_real]; exact (hMd z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
        have h2r := hYy_l2.mono_measure (Measure.restrict_mono hsub_half le_rfl)
        have h2 : MemLp (fun z => (Yy z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (r₀ / 2))) :=
          h2r.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable h2r.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real])
        exact h1.sub h2)
      fun φ hφ_cd hφ_cs hφ_ts => by
        have hts0 : tsupport φ ⊆ Metric.ball z₀ r₀ := hφ_ts.trans hsub_half
        have hts_dy : tsupport (dy φ) ⊆ Metric.ball z₀ (r₀ / 2) := (tsupport_dy_subset φ).trans hφ_ts
        have hsm_ibp : ∫ z in Metric.ball z₀ (r₀ / 2), (dy Y_sm z : ℂ) * (φ z : ℂ) =
            -∫ z in Metric.ball z₀ (r₀ / 2), (Y_sm z : ℂ) * (dy φ z : ℂ) := by
          have hr := integral_mul_dy_ball (by positivity : 0 < r₀ / 2) hYsm_r hφ_cd hφ_cs hφ_ts
          have hc := congrArg Complex.ofReal (show ∫ z in Metric.ball z₀ (r₀ / 2), dy Y_sm z * φ z =
              -∫ z in Metric.ball z₀ (r₀ / 2), Y_sm z * dy φ z by linarith)
          change Complex.ofRealCLM (∫ z in Metric.ball z₀ (r₀ / 2), dy Y_sm z * φ z) =
              -Complex.ofRealCLM (∫ z in Metric.ball z₀ (r₀ / 2), Y_sm z * dy φ z) at hc
          have h_i1 : IntegrableOn (fun z => dy Y_sm z * φ z) (Metric.ball z₀ (r₀ / 2)) :=
            (((contDiff_dy hYsm_r).continuous.mul hφ_cd.continuous).continuousOn.integrableOn_compact
              (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
          have h_i2 : IntegrableOn (fun z => Y_sm z * dy φ z) (Metric.ball z₀ (r₀ / 2)) :=
            ((hYsm_r.continuous.mul (contDiff_dy hφ_cd).continuous).continuousOn.integrableOn_compact
              (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
          rw [← Complex.ofRealCLM.integral_comp_comm h_i1, ← Complex.ofRealCLM.integral_comp_comm h_i2] at hc
          simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul] using hc
        have hwg_half : ∫ z in Metric.ball z₀ (r₀ / 2), (Y z : ℂ) * (dy φ z : ℂ) =
            -∫ z in Metric.ball z₀ (r₀ / 2), (Yy z : ℂ) * (φ z : ℂ) := by
          have h1 := hwg.2 φ hφ_cd hφ_cs hts0
          rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_half
                (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts_dy hm)]),
              setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_half
                (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hφ_ts hm)])] at h1
          exact h1
        have hcongr : ∫ z in Metric.ball z₀ (r₀ / 2), (Y_sm z : ℂ) * (dy φ z : ℂ) =
            ∫ z in Metric.ball z₀ (r₀ / 2), (Y z : ℂ) * (dy φ z : ℂ) :=
          integral_congr_ae (hYsm_ae_r.mono fun z hz => by dsimp only; rw [hz])
        have hi1 : IntegrableOn (fun z => (dy Y_sm z : ℂ) * (φ z : ℂ)) (Metric.ball z₀ (r₀ / 2)) :=
          (((Complex.continuous_ofReal.comp (contDiff_dy hYsm_r).continuous).mul (Complex.continuous_ofReal.comp hφ_cd.continuous)).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
        have hi2 : IntegrableOn (fun z => (Yy z : ℂ) * (φ z : ℂ)) (Metric.ball z₀ (r₀ / 2)) := by
          have hvr := hYy_l2.mono_measure (Measure.restrict_mono hsub_half le_rfl)
          have hvc : MemLp (fun z => (Yy z : ℂ)) 2 (volume.restrict (Metric.ball z₀ (r₀ / 2))) :=
            hvr.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hvr.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real])
          exact integrableOn_mul_ofReal_cont hvc hφ_cd.continuous
        change ∫ z in Metric.ball z₀ (r₀ / 2), ((dy Y_sm z : ℂ) - (Yy z : ℂ)) * (φ z : ℂ) = 0
        simp_rw [sub_mul]; rw [integral_sub hi1 hi2, hsm_ibp, hcongr, hwg_half]; ring
    exact h0.mono fun z hz => by
      have := sub_eq_zero.mp hz
      simpa using congrArg Complex.re this
  -- Pointwise classical PDE on `ball z₀ (r₀ / 2)`!
  have hpt : ∀ z ∈ Metric.ball z₀ (r₀ / 2),
      dx (fun u => w u * dx Y_sm u) z + dy (fun u => w u * dy Y_sm u) z = c z * Y_sm z + g z := by
    let Fpt : ℂ → ℝ := fun z => dx (fun u => w u * dx Y_sm u) z + dy (fun u => w u * dy Y_sm u) z - (c z * Y_sm z + g z)
    have hFpt_cont : ContinuousOn Fpt (Metric.ball z₀ (r₀ / 2)) := by
      have hcd1 : ContDiffOn ℝ smTop (fun u => w u * dx Y_sm u) (Metric.ball z₀ r₀) :=
        hw_cd.mul (contDiff_dx hYsm_r).contDiffOn
      have hcd2 : ContDiffOn ℝ smTop (fun u => w u * dy Y_sm u) (Metric.ball z₀ r₀) :=
        hw_cd.mul (contDiff_dy hYsm_r).contDiffOn
      have hdx1 : ContinuousOn (dx (fun u => w u * dx Y_sm u)) (Metric.ball z₀ r₀) := fun z hz =>
        (((hcd1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := smTop) (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).clm_apply contDiffAt_const
          |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu =>
            dx_eq_fderiv ((hcd1.differentiableOn smTop_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hu))))
          |>.continuousAt.continuousWithinAt
      have hdy2 : ContinuousOn (dy (fun u => w u * dy Y_sm u)) (Metric.ball z₀ r₀) := fun z hz =>
        (((hcd2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := smTop) (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).clm_apply contDiffAt_const
          |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu =>
            dy_eq_fderiv ((hcd2.differentiableOn smTop_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hu))))
          |>.continuousAt.continuousWithinAt
      exact ((hdx1.add hdy2).sub ((hc_cd.continuousOn.mul hYsm_r.continuous.continuousOn).add hg_cd.continuousOn)).mono hsub_half
    have hFpt_0 : ∀ z ∈ Metric.ball z₀ (r₀ / 2), Fpt z = 0 :=
      eq_zero_on_ball_of_integral_mul_eq_zero hFpt_cont fun φ hφ_cd hφ_cs hφ_ts => by
        obtain ⟨ζ, hζ_cd, _, hζ_one, hζ_out, _⟩ :=
          exists_radial_cutoff z₀ (show 0 < r₀ / 2 by positivity) (show r₀ / 2 < 3 * r₀ / 4 by linarith)
        let wx : ℂ → ℝ := fun u => ζ u * (w u * dx Y_sm u)
        let wy : ℂ → ℝ := fun u => ζ u * (w u * dy Y_sm u)
        have hwx_cd : ContDiff ℝ smTop wx := by
          rw [contDiff_iff_contDiffAt]; intro u
          by_cases hu : u ∈ Metric.ball z₀ r₀
          · exact (hζ_cd.contDiffAt.mul ((hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).mul (contDiff_dx hYsm_r).contDiffAt))
          · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
              (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm |>.mem_nhds
                (show 3 * r₀ / 4 < ‖u - z₀‖ by
                  have := not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hu); linarith))
              fun v hv => by dsimp [wx]; rw [hζ_out v hv.le]; simp)
        have hwy_cd : ContDiff ℝ smTop wy := by
          rw [contDiff_iff_contDiffAt]; intro u
          by_cases hu : u ∈ Metric.ball z₀ r₀
          · exact (hζ_cd.contDiffAt.mul ((hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).mul (contDiff_dy hYsm_r).contDiffAt))
          · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
              (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm |>.mem_nhds
                (show 3 * r₀ / 4 < ‖u - z₀‖ by
                  have := not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hu); linarith))
              fun v hv => by dsimp [wy]; rw [hζ_out v hv.le]; simp)
        have hibp1 := integral_mul_dx_ball (by positivity : 0 < r₀ / 2) hwx_cd hφ_cd hφ_cs hφ_ts
        have hibp2 := integral_mul_dy_ball (by positivity : 0 < r₀ / 2) hwy_cd hφ_cd hφ_cs hφ_ts
        have hwx_eq : ∀ u ∈ Metric.ball z₀ (r₀ / 2), wx u = w u * dx Y_sm u := fun u hu => by
          dsimp [wx]; rw [hζ_one u (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hu).le), one_mul]
        have hwy_eq : ∀ u ∈ Metric.ball z₀ (r₀ / 2), wy u = w u * dy Y_sm u := fun u hu => by
          dsimp [wy]; rw [hζ_one u (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hu).le), one_mul]
        have hdx_wx : ∀ u ∈ Metric.ball z₀ (r₀ / 2), dx wx u = dx (fun v => w v * dx Y_sm v) u := fun u hu => by
          have hev : wx =ᶠ[nhds u] fun v => w v * dx Y_sm v :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) hwx_eq
          change deriv (fun t : ℝ => wx (u + (t : ℂ))) 0 = deriv (fun t : ℝ => w (u + (t : ℂ)) * dx Y_sm (u + (t : ℂ))) 0
          have hc : ContinuousAt (fun t : ℝ => u + (t : ℂ)) 0 := by fun_prop
          have h0 : ∀ᶠ v : ℂ in nhds (u + (0 : ℝ)), wx v = w v * dx Y_sm v := by rw [Complex.ofReal_zero, add_zero]; exact hev
          exact Filter.EventuallyEq.deriv_eq (hc.tendsto.eventually h0)
        have hdy_wy : ∀ u ∈ Metric.ball z₀ (r₀ / 2), dy wy u = dy (fun v => w v * dy Y_sm v) u := fun u hu => by
          have hev : wy =ᶠ[nhds u] fun v => w v * dy Y_sm v :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) hwy_eq
          change deriv (fun t : ℝ => wy (u + Complex.I * (t : ℂ))) 0 = deriv (fun t : ℝ => w (u + Complex.I * (t : ℂ)) * dy Y_sm (u + Complex.I * (t : ℂ))) 0
          have hc : ContinuousAt (fun t : ℝ => u + Complex.I * (t : ℂ)) 0 := by fun_prop
          have h0 : ∀ᶠ v : ℂ in nhds (u + Complex.I * (0 : ℝ)), wy v = w v * dy Y_sm v := by rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hev
          exact Filter.EventuallyEq.deriv_eq (hc.tendsto.eventually h0)
        have hp := hpde φ hφ_cd hφ_cs (hφ_ts.trans hsub_half)
        have hts_dx : tsupport (dx φ) ⊆ Metric.ball z₀ (r₀ / 2) :=
          (closure_minimal (fun u hu => by
            by_contra hnc; apply hu
            exact dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnc) fun v hv => image_eq_zero_of_notMem_tsupport hv))
            (isClosed_tsupport φ)).trans hφ_ts
        have hts_dy : tsupport (dy φ) ⊆ Metric.ball z₀ (r₀ / 2) :=
          (closure_minimal (fun u hu => by
            by_contra hnc; apply hu
            exact dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnc) fun v hv => image_eq_zero_of_notMem_tsupport hv))
            (isClosed_tsupport φ)).trans hφ_ts
        rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_half
              (fun u _ hn => by
                rw [image_eq_zero_of_notMem_tsupport fun hm => hn (hφ_ts hm),
                    image_eq_zero_of_notMem_tsupport fun hm => hn (hts_dx hm),
                    image_eq_zero_of_notMem_tsupport fun hm => hn (hts_dy hm)]; ring)] at hp
        have hp_sm : ∫ u in Metric.ball z₀ (r₀ / 2), (w u * (dx Y_sm u * dx φ u + dy Y_sm u * dy φ u) + (c u * Y_sm u + g u) * φ u) = 0 := by
          rw [← hp]; refine integral_congr_ae ?_
          filter_upwards [hYsm_ae_r, hdx_ae, hdy_ae] with u hu hx hy
          rw [hu, hx, hy]
        have hi_wx : IntegrableOn (fun u => dx wx u * φ u) (Metric.ball z₀ (r₀ / 2)) :=
          (((contDiff_dx hwx_cd).continuous.mul hφ_cd.continuous).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
        have hi_wy : IntegrableOn (fun u => dy wy u * φ u) (Metric.ball z₀ (r₀ / 2)) :=
          (((contDiff_dy hwy_cd).continuous.mul hφ_cd.continuous).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
        have hi_c : IntegrableOn (fun u => (c u * Y_sm u + g u) * φ u) (Metric.ball z₀ (r₀ / 2)) :=
          ((((hc_cd.continuousOn.mul hYsm_r.continuous.continuousOn).add hg_cd.continuousOn).mul hφ_cd.continuous.continuousOn).mono
            (Metric.closedBall_subset_ball (by linarith))).integrableOn_compact (isCompact_closedBall z₀ (r₀ / 2))
            |>.mono_set Metric.ball_subset_closedBall
        have hi_gx : IntegrableOn (fun u => wx u * dx φ u) (Metric.ball z₀ (r₀ / 2)) :=
          ((hwx_cd.continuous.mul (contDiff_dx hφ_cd).continuous).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
        have hi_gy : IntegrableOn (fun u => wy u * dy φ u) (Metric.ball z₀ (r₀ / 2)) :=
          ((hwy_cd.continuous.mul (contDiff_dy hφ_cd).continuous).continuousOn.integrableOn_compact
            (isCompact_closedBall z₀ (r₀ / 2))).mono_set Metric.ball_subset_closedBall
        have hrew_F : ∫ u in Metric.ball z₀ (r₀ / 2), Fpt u * φ u =
            ((∫ u in Metric.ball z₀ (r₀ / 2), dx wx u * φ u) + (∫ u in Metric.ball z₀ (r₀ / 2), dy wy u * φ u)) -
            ∫ u in Metric.ball z₀ (r₀ / 2), (c u * Y_sm u + g u) * φ u := by
          have hi_wxy : IntegrableOn (fun u => dx wx u * φ u + dy wy u * φ u) (Metric.ball z₀ (r₀ / 2)) := hi_wx.add hi_wy
          calc ∫ u in Metric.ball z₀ (r₀ / 2), Fpt u * φ u
              = ∫ u in Metric.ball z₀ (r₀ / 2), ((dx wx u * φ u + dy wy u * φ u) - (c u * Y_sm u + g u) * φ u) :=
                setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => by
                  dsimp [Fpt]; rw [hdx_wx u hu, hdy_wy u hu]; ring
            _ = (∫ u in Metric.ball z₀ (r₀ / 2), (dx wx u * φ u + dy wy u * φ u)) -
                ∫ u in Metric.ball z₀ (r₀ / 2), (c u * Y_sm u + g u) * φ u := integral_sub hi_wxy hi_c
            _ = ((∫ u in Metric.ball z₀ (r₀ / 2), dx wx u * φ u) + (∫ u in Metric.ball z₀ (r₀ / 2), dy wy u * φ u)) -
                ∫ u in Metric.ball z₀ (r₀ / 2), (c u * Y_sm u + g u) * φ u := by rw [integral_add hi_wx hi_wy]
        have hrew_p : ∫ u in Metric.ball z₀ (r₀ / 2), (w u * (dx Y_sm u * dx φ u + dy Y_sm u * dy φ u) + (c u * Y_sm u + g u) * φ u) =
            ((∫ u in Metric.ball z₀ (r₀ / 2), wx u * dx φ u) + (∫ u in Metric.ball z₀ (r₀ / 2), wy u * dy φ u)) +
            ∫ u in Metric.ball z₀ (r₀ / 2), (c u * Y_sm u + g u) * φ u := by
          have hi_gxy : IntegrableOn (fun u => wx u * dx φ u + wy u * dy φ u) (Metric.ball z₀ (r₀ / 2)) := hi_gx.add hi_gy
          calc ∫ u in Metric.ball z₀ (r₀ / 2), (w u * (dx Y_sm u * dx φ u + dy Y_sm u * dy φ u) + (c u * Y_sm u + g u) * φ u)
              = ∫ u in Metric.ball z₀ (r₀ / 2), ((wx u * dx φ u + wy u * dy φ u) + (c u * Y_sm u + g u) * φ u) :=
                setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => by
                  rw [hwx_eq u hu, hwy_eq u hu]; ring
            _ = (∫ u in Metric.ball z₀ (r₀ / 2), (wx u * dx φ u + wy u * dy φ u)) +
                ∫ u in Metric.ball z₀ (r₀ / 2), (c u * Y_sm u + g u) * φ u := integral_add hi_gxy hi_c
            _ = ((∫ u in Metric.ball z₀ (r₀ / 2), wx u * dx φ u) + (∫ u in Metric.ball z₀ (r₀ / 2), wy u * dy φ u)) +
                ∫ u in Metric.ball z₀ (r₀ / 2), (c u * Y_sm u + g u) * φ u := by rw [integral_add hi_gx hi_gy]
        rw [hrew_F]; rw [hrew_p] at hp_sm; rw [hibp1, hibp2] at hp_sm; linarith
    intro z hz; exact sub_eq_zero.mp (hFpt_0 z hz)
  exact ⟨Y_sm, hYsm_r, hYsm_ae_r, hdx_ae, hdy_ae, hpt⟩

end IntReg
end GeoFreeBdy
