import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleBase

noncomputable section
namespace GSQ.EllScale
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff

lemma harmonic_lap {F : ℂ → ℝ} {x : ℂ} (hh : HarmonicAt F x) : lap F x = 0 := by
  have ht := hh.2.eq_of_nhds
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hh.1.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableAt (by norm_num)
  have he (u : ℂ) : fderiv ℝ (fun w => fderiv ℝ F w u) x u =
      fderiv ℝ (fderiv ℝ F) x u u := by
    simp [fderiv_clm_apply hd (differentiableAt_const u)]
  rw [lap, he, he]
  simpa [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply] using ht

private def side (F : ℂ → ℂ → ℝ) (d x v : ℂ) : ℝ :=
  fderiv ℝ (fun z => F z v) x d

private lemma side_smooth {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (U ×ˢ ellBall)) (d : ℂ) :
    ContDiffOn ℝ ∞ (side F d).uncurry (U ×ˢ ellBall) := by
  have hd := hF.fderiv_left hU (n := ∞)
  exact hd.clm_apply contDiffOn_const

private lemma side_int {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (U ×ˢ ellBall)) {x : ℂ} (hx : x ∈ U) (d : ℂ) :
    IntegrableOn (side F d x) ellBall :=
  ((side_smooth hU hF d).continuousOn.uncurry_left x hx).integrableOn_compact ellBall_compact

private lemma first_avg {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (U ×ˢ ellBall)) {x : ℂ} (hx : x ∈ U) (d : ℂ) :
    fderiv ℝ (fun z => ∫ v in ellBall, F z v) x d = ∫ v in ellBall, side F d x v := by
  have hd := hF.fderiv_left hU (n := ∞)
  have hdc : ContinuousOn (Function.uncurry (fun z v => fderiv ℝ (fun y => F y v) z)) (U ×ˢ ellBall) := hd.continuousOn
  have hi : IntegrableOn (fun v => fderiv ℝ (fun z => F z v) x) ellBall :=
    (hdc.uncurry_left x hx).integrableOn_compact ellBall_compact
  have ht := hasFDerivAt_integral_of_contDiffOn (μ := volume) (hU.mem_nhds hx)
    ellBall_compact ellBall_compact.measure_ne_top (Subset.refl _)
    (hF.of_le (by simp))
  rw [ht.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

private lemma second_avg {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (U ×ˢ ellBall)) {x : ℂ} (hx : x ∈ U) (d : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ (fun z => ∫ v in ellBall, F z v) w d) x d =
      ∫ v in ellBall, side (side F d) d x v := by
  have he : (fun w => fderiv ℝ (fun z => ∫ v in ellBall, F z v) w d) =ᶠ[𝓝 x]
      (fun w => ∫ v in ellBall, side F d w v) := by
    filter_upwards [hU.mem_nhds hx] with w hw
    exact first_avg hU hF hw d
  rw [he.fderiv_eq]
  exact first_avg hU (side_smooth hU hF d) hx d

lemma harmonic_avg {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F.uncurry (U ×ˢ ellBall)) {x : ℂ} (hx : x ∈ U)
    (hh : ∀ v ∈ ellBall, HarmonicAt (fun z => F z v) x) :
    lap (fun z => ∫ v in ellBall, F z v) x = 0 := by
  have hi (d : ℂ) := side_int hU (side_smooth hU hF d) hx d
  rw [lap, second_avg hU hF hx, second_avg hU hF hx, ← integral_add (hi _) (hi _)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro v hv
  exact harmonic_lap (hh v hv)


variable {W : ℝ} {η p q : ℂ} {f : ℂ → ℝ}

private lemma kick_smooth (η : ℂ) : ContDiff ℝ ∞ (ellKick η) :=
  (ellA η).toContinuousLinearMap.contDiff.comp (contDiff_const.mul contDiff_id)

private lemma eval_smooth (η u : ℂ) (w : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ellEval η u w f) :=
  hf.comp (contDiff_const.add (contDiff_const.mul (ellA η).toContinuousLinearMap.contDiff))

private lemma tail_harmonic (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hq : 5*W < ‖q-p‖)
    (v : ℂ) (hv : v ∈ ellBall) :
    HarmonicAt (fun z => ellTail η W (z-p) v) q := by
  have h1 : AnalyticAt ℂ (fun z => z-p) q := by fun_prop
  have h2 : AnalyticAt ℂ (fun z => z-p-W*ellKick η v) q := by fun_prop
  have h3 : q-p ≠ 0 := norm_pos_iff.mp (by linarith)
  exact (h1.harmonicAt_log_norm h3).sub (h2.harmonicAt_log_norm (ellTail_ne he hW hq.le hv))

lemma far_lap (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hq : 5*W < ‖q-p‖) (T : ℝ)
    (hf : ContDiff ℝ ∞ f) :
    lap (fun z => ellFar η W T f p z id) q = 0 := by
  let U := {z : ℂ | 5*W < ‖z-p‖}
  let F := fun z v : ℂ =>
    ellEval η (p/T) (W/T) f v * (ellG v * ellTail η W (z-p) v)
  have hU : IsOpen U := isOpen_lt continuous_const ((continuous_id'.sub continuous_const).norm)
  have hF : ContDiffOn ℝ ∞ F.uncurry (U ×ˢ ellBall) := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    have hx : 5*W < ‖z-p‖ := hz
    have h0 : z-p ≠ 0 := norm_pos_iff.mp (by linarith)
    have h1 := ellTail_ne he hW hx.le hv
    have h2 : ContDiff ℝ ∞ (fun t : ℂ × ℂ => t.1-p) :=
      contDiff_fst.sub contDiff_const
    have h3 : ContDiff ℝ ∞ (fun t : ℂ × ℂ => t.1-p-W*ellKick η t.2) :=
      h2.sub (contDiff_const.mul ((kick_smooth η).comp contDiff_snd))
    have htail : ContDiffAt ℝ ∞ (fun t : ℂ × ℂ => ellTail η W (t.1-p) t.2) (z,v) :=
      ((h2.contDiffAt.norm ℝ h0).log (norm_ne_zero_iff.mpr h0)).sub
        ((h3.contDiffAt.norm ℝ h1).log (norm_ne_zero_iff.mpr h1))
    have hm : ContDiff ℝ ∞ (fun t : ℂ × ℂ => ellEval η (p/T) (W/T) f t.2) :=
      (eval_smooth η _ _ hf).comp contDiff_snd
    have hg : ContDiff ℝ ∞ (fun t : ℂ × ℂ => ellG t.2) := ellG_smooth.comp contDiff_snd
    exact (hm.contDiffAt.mul (hg.contDiffAt.mul htail)).contDiffWithinAt
  apply harmonic_avg hU hF (show q ∈ U from hq)
  intro v hv
  exact ((tail_harmonic he hW hq v hv).const_smul (c := ellG v)).const_smul
    (c := ellEval η (p/T) (W/T) f v)

lemma sub_escape (p : ℂ) : Tendsto (fun z : ℂ => ‖z-p‖) (cocompact ℂ) atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually
    (eventually_ge_atTop (b+‖p‖))] with z hz
  linarith [norm_sub_norm_le z p]

lemma sub_inv_zero (p : ℂ) : Tendsto (fun z : ℂ => (z-p)⁻¹) (cocompact ℂ) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => z-p) (cocompact ℂ) (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (sub_escape p)
  exact tendsto_inv₀_cobounded.comp h

private def tailAt (η : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p z v : ℂ) : ℝ :=
  ellEval η (p/T) (W/T) f v * (ellG v * (-Real.log ‖1 - W * ellKick η v * z‖))

private lemma tailAt_eq (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hq : 5*W < ‖q-p‖)
    (v : ℂ) (hv : v ∈ ellBall) :
    ellTail η W (q-p) v = -Real.log ‖1 - W * ellKick η v * (q-p)⁻¹‖ := by
  have h0 : q-p ≠ 0 := norm_pos_iff.mp (by linarith)
  have h1 := ellTail_ne he hW hq.le hv
  rw [ellTail, ← div_eq_mul_inv, ← div_self h0, ← sub_div, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h0)]
  ring


private lemma tailAt_zero (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (T : ℝ) (p : ℂ)
    (hf : ContDiff ℝ ∞ f) :
    Tendsto (fun z : ℂ => ∫ v in ellBall, tailAt η W T f p z v) (𝓝 0) (𝓝 0) := by
  let U := {z : ℂ | 4*W*‖z‖ < 1}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have h0 : (0 : ℂ) ∈ U := by simp [U]
  have hF : ContDiffOn ℝ ∞ (tailAt η W T f p).uncurry (U ×ˢ ellBall) := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    have hne : 1 - W*ellKick η v*z ≠ 0 := by
      intro hx
      have h1 := congrArg norm (sub_eq_zero.mp hx)
      rw [norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hW] at h1
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ellKick_le he hv) hW.le) (norm_nonneg z)
      change 4*W*‖z‖ < 1 at hz
      linarith
    have hq : ContDiff ℝ ∞ (fun t : ℂ × ℂ => 1 - W*ellKick η t.2*t.1) :=
      contDiff_const.sub ((contDiff_const.mul ((kick_smooth η).comp contDiff_snd)).mul
        contDiff_fst)
    have hm : ContDiff ℝ ∞ (fun t : ℂ × ℂ => ellEval η (p/T) (W/T) f t.2) :=
      (eval_smooth η _ _ hf).comp contDiff_snd
    have hg : ContDiff ℝ ∞ (fun t : ℂ × ℂ => ellG t.2) := ellG_smooth.comp contDiff_snd
    have hl := ((hq.contDiffAt (x := (z,v))).norm ℝ hne).log (norm_ne_zero_iff.mpr hne)
    exact (hm.contDiffAt.mul (hg.contDiffAt.mul hl.neg)).contDiffWithinAt
  have h1 := hF.parametric_integral hU ellBall_compact (Subset.refl _)
    (μ := volume) ellBall_compact.measure_ne_top
  have h2 := (h1.contDiffAt (hU.mem_nhds h0)).continuousAt.tendsto
  have h3 : (∫ v in ellBall, tailAt η W T f p 0 v) = 0 := by
    simp [tailAt]
  simpa only [h3] using h2

lemma far_zero (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (T : ℝ) (p : ℂ)
    (hf : ContDiff ℝ ∞ f) :
    Tendsto (fun q => ellFar η W T f p q id) (cocompact ℂ) (𝓝 0) := by
  apply ((tailAt_zero he hW T p hf).comp (sub_inv_zero p)).congr'
  filter_upwards [(sub_escape p).eventually (eventually_gt_atTop (5*W))] with q hq
  change (∫ v in ellBall, tailAt η W T f p (q-p)⁻¹ v) = _
  unfold ellFar
  apply setIntegral_congr_fun ellBall_compact.measurableSet
  intro v hv
  simp only [tailAt, id_eq, tailAt_eq he hW hq v hv]

end GSQ.EllScale
