import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenPolar

noncomputable section
namespace GSQ.Green
open MeasureTheory Set Real Filter Topology

lemma outside_ball {h : ℂ → ℝ} (hc : HasCompactSupport h) (c : ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z, A ≤ dist z c → h z = 0 := by
  obtain ⟨A,hA⟩ := hc.isCompact.isBounded.subset_closedBall c
  refine ⟨max 1 (A+1), by positivity, ?_⟩
  intro z hz
  by_contra hn
  have h1 := Metric.mem_closedBall.mp (hA (subset_tsupport h (show z ∈ Function.support h from hn)))
  linarith [le_max_right (1:ℝ) (A+1)]

lemma avg_decay {h : ℂ → ℝ} (hz : Tendsto h (cocompact ℂ) (𝓝 0)) (c : ℂ) :
    Tendsto (avg h c) atTop (𝓝 0) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [sub_zero]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hp := Real.pi_pos
  let δ := ε / (4 * Real.pi)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset c).mp
    (Metric.tendsto_nhds.mp hz δ hd)
  filter_upwards [eventually_gt_atTop A, eventually_gt_atTop (0 : ℝ)] with r hr hr0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => h (pt c r θ)) (C := δ) ?_) ?_
  · intro θ _
    have ht : pt c r θ ∈ (Metric.closedBall c A)ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, pt_dist c hr0.le]
      exact not_le.mpr hr
    have hb : dist (h (pt c r θ)) 0 < δ := hA ht
    simpa only [dist_zero_right] using hb.le
  · rw [abs_of_pos (by linarith : 0 < Real.pi - -Real.pi)]
    unfold δ
    field_simp
    linarith

lemma avg_zero (h : ℂ → ℝ) (c : ℂ) : avg h c 0 = 2 * Real.pi * h c := by
  simp only [avg, pt, zero_smul, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma flux_zero (h : ℂ → ℝ) (c : ℂ) : flux h c 0 = 0 := by simp [flux]

lemma flux_tail {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (hl : HasCompactSupport (lap h))
    (hz : Tendsto h (cocompact ℂ) (𝓝 0)) (c : ℂ) :
    ∀ᶠ r : ℝ in atTop, flux h c r = 0 ∧ avg h c r = 0 := by
  obtain ⟨A,hA,hzero⟩ := outside_ball hl c
  have zero_on {r t : ℝ} (hr : A ≤ r) (z : ℂ) (hmem : z ∈ annulus c r t) :
      lap h z = 0 := by
    exact hzero z (dist_eq_norm z c ▸ hr.trans hmem.1.le)
  have flux_const {t : ℝ} (ht : A ≤ t) : flux h c t = flux h c A := by
    have h1 := annulus_plain hh c hA ht
    have h2 : (∫ z in annulus c A t, lap h z) = 0 := by
      exact setIntegral_eq_zero_of_forall_eq_zero (fun z hmem => zero_on le_rfl z hmem)
    exact sub_eq_zero.mp (h1.symm.trans h2)
  have log_rel {r t : ℝ} (hr : A ≤ r) (ht : r ≤ t) :
      avg h c t - avg h c r = (Real.log t - Real.log r) * flux h c A := by
    have h1 := annulus_log hh c (hA.trans_le hr) ht
    have h2 : (∫ z in annulus c r t, Real.log ‖z-c‖ * lap h z) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun z hmem => by rw [zero_on hr z hmem, mul_zero])
    rw [h2, flux_const hr, flux_const (hr.trans ht)] at h1
    linear_combination h1
  have hlim := avg_decay hz c
  have hflux : flux h c A = 0 := by
    have heq : (fun r : ℝ => avg h c (2*r) - avg h c r) =ᶠ[atTop]
        (fun _ => Real.log 2 * flux h c A) := by
      filter_upwards [eventually_ge_atTop A] with r hr
      have hr0 := hA.trans_le hr
      rw [log_rel hr (by linarith : r ≤ 2*r), Real.log_mul (by norm_num) hr0.ne', add_sub_cancel_right]
    have h2 : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)
    have h3 : Tendsto (fun r : ℝ => avg h c (2*r) - avg h c r) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_zero] using (hlim.comp h2).sub hlim
    have h4 : Real.log 2 * flux h c A = 0 :=
      tendsto_nhds_unique tendsto_const_nhds (h3.congr' heq)
    exact (mul_eq_zero.mp h4).resolve_left (Real.log_pos (by norm_num)).ne'
  have hav : avg h c =ᶠ[atTop] fun _ => avg h c A := by
    filter_upwards [eventually_ge_atTop A] with t ht
    exact sub_eq_zero.mp (by rw [log_rel le_rfl ht, hflux, mul_zero])
  have ha0 : avg h c A = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hav)
  filter_upwards [eventually_ge_atTop A,hav] with r hr hr'
  exact ⟨(flux_const hr).trans hflux,hr'.trans ha0⟩

end GSQ.Green
