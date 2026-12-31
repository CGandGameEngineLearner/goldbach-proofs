import Mathlib

namespace GeoMagRef

open Complex MeasureTheory Filter Topology Set Metric

private lemma eq_of_contDiff_top_eq_outside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    {R : ℝ} (h : ∀ z : ℂ, R ≤ ‖z‖ → f z = g z) : f = g := by
  have hfa : AnalyticOnNhd ℝ f Set.univ := contDiff_omega_iff_analyticOnNhd.1 (by simpa using hf)
  have hga : AnalyticOnNhd ℝ g Set.univ := contDiff_omega_iff_analyticOnNhd.1 (by simpa using hg)
  let z₀ : ℂ := ((max R 0 + 2 : ℝ) : ℂ)
  have hev : f =ᶠ[𝓝 z₀] g := by
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) ?_
    intro z hz
    apply h
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz₀ : ‖z₀‖ = max R 0 + 2 := by
      dsimp [z₀]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 0])]
    have htri : ‖z₀‖ ≤ ‖z‖ + ‖z₀ - z‖ := by
      calc ‖z₀‖ = ‖z + (z₀ - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖z₀ - z‖ := norm_add_le _ _
    have hd : ‖z₀ - z‖ < 1 := by rwa [norm_sub_rev]
    linarith [le_max_left R 0]
  funext z
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga isPreconnected_univ (Set.mem_univ z₀) hev (Set.mem_univ z)

private noncomputable def qf (z : ℂ) : ℝ := 1 + z.re ^ 2 + z.im ^ 2

private lemma qf_ge_one (z : ℂ) : 1 ≤ qf z := by
  dsimp [qf]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma qf_pos (z : ℂ) : 0 < qf z := lt_of_lt_of_le one_pos (qf_ge_one z)

private lemma qf_eq_norm (z : ℂ) : qf z = 1 + ‖z‖ ^ 2 := by
  dsimp [qf]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma qf_contDiff : ContDiff ℝ ⊤ qf := by
  have hre : ContDiff ℝ ⊤ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ⊤ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact ((contDiff_const (c := (1 : ℝ))).add (hre.pow 2)).add (him.pow 2)

private lemma hasDerivAt_qf_re (z : ℂ) :
    HasDerivAt (fun t : ℝ => qf (z + (t : ℂ))) (2 * z.re) 0 := by
  have heq : (fun t : ℝ => qf (z + (t : ℂ))) = fun t => 1 + (z.re + t) ^ 2 + z.im ^ 2 := by
    ext t; dsimp [qf]; simp
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2) (2 * (z.re + 0) ^ 1 * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add z.re).pow 2
  exact ((h1.const_add 1).add_const (z.im ^ 2)).congr_deriv (by ring)

private lemma hasDerivAt_qf_im (z : ℂ) :
    HasDerivAt (fun t : ℝ => qf (z + Complex.I * (t : ℂ))) (2 * z.im) 0 := by
  have heq : (fun t : ℝ => qf (z + Complex.I * (t : ℂ))) = fun t => 1 + z.re ^ 2 + (z.im + t) ^ 2 := by
    ext t; dsimp [qf]; simp
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => (z.im + t) ^ 2) (2 * (z.im + 0) ^ 1 * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add z.im).pow 2
  exact (h1.const_add (1 + z.re ^ 2)).congr_deriv (by ring)

private lemma integral_radial_inv_sq_cube :
    ∫ z : ℂ, (2 : ℝ) / (Real.pi * (1 + ‖z‖ ^ 2) ^ 3) = 1 ∧
    Integrable (fun z : ℂ => (1 : ℝ) / (1 + ‖z‖ ^ 2) ^ 2) volume := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm (volume.prod volume) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hpol : ∀ f : ℝ → ℝ, (∀ r : ℝ, 0 ≤ r → 0 ≤ f r) → Continuous f →
      (∫⁻ z : ℂ, ENNReal.ofReal (f ‖z‖)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * f r) := by
    intro f hnn hf
    have h1 := lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ => ENNReal.ofReal (f ‖Complex.equivRealProdCLM.symm p‖))
    have hmp2 : (∫⁻ z : ℂ, ENNReal.ofReal (f ‖z‖)) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f ‖Complex.equivRealProdCLM.symm p‖) := by
      rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
      rfl
    rw [hmp2, ← h1]
    simp_rw [smul_eq_mul]
    have hrew : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 * ENNReal.ofReal (f ‖Complex.equivRealProdCLM.symm (polarCoord.symm p)‖) =
        ENNReal.ofReal (p.1 * f p.1) * (1 : ENNReal) := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hnorm : ‖Complex.equivRealProdCLM.symm (polarCoord.symm p)‖ = p.1 := by
        have : ‖Complex.equivRealProdCLM.symm (polarCoord.symm p)‖ ^ 2 = p.1 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [polarCoord_symm_apply]
          calc (p.1 * Real.cos p.2) * (p.1 * Real.cos p.2) + (p.1 * Real.sin p.2) * (p.1 * Real.sin p.2)
              = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
            _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        nlinarith [norm_nonneg (Complex.equivRealProdCLM.symm (polarCoord.symm p))]
      rw [hnorm, mul_one, ← ENNReal.ofReal_mul hp1.le]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hrew]
    simp_rw [mul_one]
    rw [polarCoord_target, Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod]
    · simp_rw [setLIntegral_const, Real.volume_Ioo]
      rw [lintegral_mul_const]
      · rw [mul_comm, show Real.pi - -Real.pi = 2 * Real.pi by ring]
      · exact ENNReal.measurable_ofReal.comp (measurable_id.mul hf.measurable)
    · exact (ENNReal.measurable_ofReal.comp (measurable_fst.mul (hf.measurable.comp measurable_fst))).aemeasurable
  have hint_r2 : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / (1 + r ^ 2) ^ 2) = ENNReal.ofReal (1 / 2) := by
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / (2 * (1 + x ^ 2)))) (r / (1 + r ^ 2) ^ 2) r := by
      intro r _
      have hpos : 0 < 1 + r ^ 2 := by positivity
      have hd1 : HasDerivAt (fun x : ℝ => 2 * (1 + x ^ 2)) (2 * (2 * r ^ 1)) r :=
        ((hasDerivAt_pow 2 r).const_add 1).const_mul 2
      have hd2 := ((hasDerivAt_const r (1 : ℝ)).div hd1 (by positivity)).neg
      exact hd2.congr_deriv (by field_simp; ring)
    have hlim : Tendsto (fun x : ℝ => -(1 / (2 * (1 + x ^ 2)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 2 * (1 + x ^ 2)) atTop atTop :=
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul_atTop (by norm_num)
      have h2 := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop h1
      simpa using h2.neg
    have hI : IntegrableOn (fun r : ℝ => r / (1 + r ^ 2) ^ 2) (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv (fun r hr => div_nonneg hr.le (by positivity)) hlim
    have hval : ∫ r in Set.Ioi (0 : ℝ), r / (1 + r ^ 2) ^ 2 = 1 / 2 := by
      have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hI hlim
      simpa using this
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      div_nonneg hr.le (by positivity)), hval]
  have hint_r3 : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / (1 + r ^ 2) ^ 3) = ENNReal.ofReal (1 / 4) := by
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / (4 * (1 + x ^ 2) ^ 2))) (r / (1 + r ^ 2) ^ 3) r := by
      intro r _
      have hpos : 0 < 1 + r ^ 2 := by positivity
      have hd1 : HasDerivAt (fun x : ℝ => 4 * (1 + x ^ 2) ^ 2) (4 * (2 * (1 + r ^ 2) ^ 1 * (2 * r ^ 1))) r :=
        (((hasDerivAt_pow 2 r).const_add 1).pow 2).const_mul 4
      have hd2 := ((hasDerivAt_const r (1 : ℝ)).div hd1 (by positivity)).neg
      exact hd2.congr_deriv (by field_simp; ring)
    have hlim : Tendsto (fun x : ℝ => -(1 / (4 * (1 + x ^ 2) ^ 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 4 * (1 + x ^ 2) ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul_atTop (by norm_num)
      have h2 := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop h1
      simpa using h2.neg
    have hI : IntegrableOn (fun r : ℝ => r / (1 + r ^ 2) ^ 3) (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv (fun r hr => div_nonneg hr.le (by positivity)) hlim
    have hval : ∫ r in Set.Ioi (0 : ℝ), r / (1 + r ^ 2) ^ 3 = 1 / 4 := by
      have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hI hlim
      simpa using this
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      div_nonneg hr.le (by positivity)), hval]
  have hcont2 : Continuous (fun r : ℝ => (1 : ℝ) / (1 + r ^ 2) ^ 2) :=
    continuous_const.div ((continuous_const.add (continuous_pow 2)).pow 2) fun r =>
      pow_ne_zero 2 (by nlinarith [sq_nonneg r] : (0 : ℝ) < 1 + r ^ 2).ne'
  have hcont3 : Continuous (fun r : ℝ => (2 : ℝ) / (Real.pi * (1 + r ^ 2) ^ 3)) :=
    continuous_const.div (continuous_const.mul ((continuous_const.add (continuous_pow 2)).pow 3)) fun r =>
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero 3 (by nlinarith [sq_nonneg r] : (0 : ℝ) < 1 + r ^ 2).ne')
  have hInt2 : Integrable (fun z : ℂ => (1 : ℝ) / (1 + ‖z‖ ^ 2) ^ 2) volume := by
    refine ⟨(hcont2.comp continuous_norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by positivity)]
    have hp := hpol (fun r => 1 / (1 + r ^ 2) ^ 2) (fun r _ => by positivity) hcont2
    simp_rw [mul_one_div] at hp
    rw [hp, hint_r2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hInt3 : Integrable (fun z : ℂ => (2 : ℝ) / (Real.pi * (1 + ‖z‖ ^ 2) ^ 3)) volume := by
    refine hInt2.mono' ((hcont3.comp continuous_norm).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : 1 ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    have h2 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ 3 := by nlinarith [sq_nonneg (1 + ‖z‖ ^ 2)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  refine ⟨?_, hInt2⟩
  have hl := hpol (fun r => 2 / (Real.pi * (1 + r ^ 2) ^ 3)) (fun r _ => by positivity) hcont3
  have hrew : ∀ r : ℝ, r * (2 / (Real.pi * (1 + r ^ 2) ^ 3)) = (2 / Real.pi) * (r / (1 + r ^ 2) ^ 3) := fun r => by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq : 1 + r ^ 2 ≠ 0 := by positivity
    field_simp
  simp_rw [hrew, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)] at hl
  have hmeas : Measurable (fun r : ℝ => ENNReal.ofReal (r / (1 + r ^ 2) ^ 3)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.div ((measurable_const.add (measurable_id.pow_const 2)).pow_const 3))
  rw [lintegral_const_mul (ENNReal.ofReal (2 / Real.pi)) hmeas,
    hint_r3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hl
  have hval : 2 * Real.pi * (2 / Real.pi) * (1 / 4) = 1 := by field_simp; ring
  rw [hval, ENNReal.ofReal_one] at hl
  have hconv := ofReal_integral_eq_lintegral_ofReal hInt3 (Eventually.of_forall fun z => by positivity)
  rw [hl] at hconv
  have hnn : 0 ≤ ∫ z : ℂ, (2 : ℝ) / (Real.pi * (1 + ‖z‖ ^ 2) ^ 3) :=
    integral_nonneg fun z => by positivity
  have := congr_arg ENNReal.toReal hconv
  simpa [ENNReal.toReal_ofReal hnn] using this

private noncomputable def u1 (z : ℂ) : ℂ := ((Real.sqrt (qf z))⁻¹ : ℝ) • z
private noncomputable def u2 (z : ℂ) : ℝ := -z.im / qf z
private noncomputable def u3 (z : ℂ) : ℝ := z.re / qf z

private lemma u_contDiff : ContDiff ℝ ⊤ u1 ∧ ContDiff ℝ ⊤ u2 ∧ ContDiff ℝ ⊤ u3 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsqrt : ContDiff ℝ ⊤ (fun z : ℂ => Real.sqrt (qf z)) :=
      contDiff_iff_contDiffAt.2 fun z =>
        (Real.contDiffAt_sqrt (qf_pos z).ne').comp z qf_contDiff.contDiffAt
    have hinv : ContDiff ℝ ⊤ (fun z : ℂ => (Real.sqrt (qf z))⁻¹) :=
      hsqrt.inv fun z => (Real.sqrt_pos.2 (qf_pos z)).ne'
    exact hinv.smul contDiff_id
  · exact Complex.imCLM.contDiff.neg.div qf_contDiff fun z => (qf_pos z).ne'
  · exact Complex.reCLM.contDiff.div qf_contDiff fun z => (qf_pos z).ne'

private lemma u1_norm_sq (z : ℂ) : ‖u1 z‖ ^ 2 = ‖z‖ ^ 2 / qf z := by
  dsimp [u1]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (qf_pos z))),
    mul_pow, inv_pow, Real.sq_sqrt (qf_pos z).le, inv_mul_eq_div]

private lemma u1_norm_lt1 (z : ℂ) : ‖u1 z‖ < 1 := by
  have hq := qf_eq_norm z
  have hp := qf_pos z
  have : ‖u1 z‖ ^ 2 < 1 := by rw [u1_norm_sq z, div_lt_one hp, hq]; linarith
  nlinarith [norm_nonneg (u1 z)]

private lemma one_sub_u1_sq (z : ℂ) : 1 - ‖u1 z‖ ^ 2 = 1 / qf z := by
  rw [u1_norm_sq z, qf_eq_norm z]; field_simp; ring

private lemma u_B_eq (z : ℂ) :
    deriv (fun t : ℝ => u3 (z + (t : ℂ))) 0 - deriv (fun t : ℝ => u2 (z + Complex.I * (t : ℂ))) 0 =
    2 / qf z ^ 2 := by
  have hq0 := (qf_pos z).ne'
  have h1 : HasDerivAt (fun t : ℝ => u3 (z + (t : ℂ)))
      ((1 * qf z - z.re * (2 * z.re)) / qf z ^ 2) 0 := by
    have heq : (fun t : ℝ => u3 (z + (t : ℂ))) = fun t : ℝ => (z.re + t) / qf (z + (t : ℂ)) := by
      ext t; dsimp [u3]
    rw [heq]
    have hn : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.re
    exact (hn.div (hasDerivAt_qf_re z) (by simpa using hq0)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ => u2 (z + Complex.I * (t : ℂ)))
      ((-1 * qf z - (-z.im) * (2 * z.im)) / qf z ^ 2) 0 := by
    have heq : (fun t : ℝ => u2 (z + Complex.I * (t : ℂ))) = fun t : ℝ => -(z.im + t) / qf (z + Complex.I * (t : ℂ)) := by
      ext t; dsimp [u2]; simp
    rw [heq]
    have hn : HasDerivAt (fun t : ℝ => -(z.im + t)) (-1) 0 := ((hasDerivAt_id (0 : ℝ)).const_add z.im).neg
    exact (hn.div (hasDerivAt_qf_im z) (by simpa using hq0)).congr_deriv (by simp)
  rw [h1.deriv, h2.deriv]
  dsimp [qf]; field_simp; ring

private lemma u_X_eq (z : ℂ) :
    deriv (fun t : ℝ => u1 (z + (t : ℂ))) 0 - Complex.I * (u2 z : ℂ) * u1 z =
    ((1 / (Real.sqrt (qf z) * qf z) : ℝ) : ℂ) := by
  have hq0 := qf_pos z
  have hq_z0 : qf (z + ((0 : ℝ) : ℂ)) = qf z := by simp
  have hsq : HasDerivAt (fun t : ℝ => (Real.sqrt (qf (z + (t : ℂ))))⁻¹)
      (-(2 * z.re / (2 * Real.sqrt (qf z)) / qf z)) 0 := by
    have hsr0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (qf (z + ((0 : ℝ) : ℂ))))) (qf (z + ((0 : ℝ) : ℂ))) :=
      Real.hasDerivAt_sqrt (by rw [hq_z0]; exact hq0.ne')
    have hsr : HasDerivAt (fun t : ℝ => Real.sqrt (qf (z + (t : ℂ)))) (2 * z.re / (2 * Real.sqrt (qf z))) 0 := by
      have hc := hsr0.comp (0 : ℝ) (hasDerivAt_qf_re z)
      rw [hq_z0] at hc
      exact hc.congr_deriv (by ring)
    have hrt0 : Real.sqrt (qf (z + ((0 : ℝ) : ℂ))) ≠ 0 := by
      rw [hq_z0]; exact (Real.sqrt_pos.2 hq0).ne'
    have hi := hsr.inv hrt0
    rw [hq_z0] at hi
    exact hi.congr_deriv (by rw [Real.sq_sqrt hq0.le]; ring)
  have hz_d : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
    have := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    exact this.congr_deriv (by simp)
  have hd : HasDerivAt (fun t : ℝ => u1 (z + (t : ℂ)))
      ((-(2 * z.re / (2 * Real.sqrt (qf z)) / qf z)) • z + ((Real.sqrt (qf z))⁻¹ : ℝ) • (1 : ℂ)) 0 := by
    have hsm := hsq.smul hz_d
    change HasDerivAt (fun t : ℝ => (Real.sqrt (qf (z + (t : ℂ))))⁻¹ • (z + (t : ℂ)))
      ((Real.sqrt (qf (z + ((0 : ℝ) : ℂ))))⁻¹ • (1 : ℂ) +
       (-(2 * z.re / (2 * Real.sqrt (qf z)) / qf z)) • (z + ((0 : ℝ) : ℂ))) 0 at hsm
    rw [hq_z0, Complex.ofReal_zero, add_zero, add_comm] at hsm
    exact hsm
  rw [hd.deriv]
  have hrt : Real.sqrt (qf z) ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
  dsimp [u1, u2]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    have hq_sq : Real.sqrt (qf z) * Real.sqrt (qf z) = qf z := Real.mul_self_sqrt hq0.le
    dsimp [qf] at hq_sq ⊢
    field_simp; nlinarith [hq_sq]
  · simp only [Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    field_simp; ring

private lemma u_Y_eq (z : ℂ) :
    deriv (fun t : ℝ => u1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * (u3 z : ℂ) * u1 z =
    Complex.I * ((1 / (Real.sqrt (qf z) * qf z) : ℝ) : ℂ) := by
  have hq0 := qf_pos z
  have hq_z0 : qf (z + Complex.I * ((0 : ℝ) : ℂ)) = qf z := by simp
  have hsq : HasDerivAt (fun t : ℝ => (Real.sqrt (qf (z + Complex.I * (t : ℂ))))⁻¹)
      (-(2 * z.im / (2 * Real.sqrt (qf z)) / qf z)) 0 := by
    have hsr0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (qf (z + Complex.I * ((0 : ℝ) : ℂ)))))
        (qf (z + Complex.I * ((0 : ℝ) : ℂ))) :=
      Real.hasDerivAt_sqrt (by rw [hq_z0]; exact hq0.ne')
    have hsr : HasDerivAt (fun t : ℝ => Real.sqrt (qf (z + Complex.I * (t : ℂ))))
        (2 * z.im / (2 * Real.sqrt (qf z))) 0 := by
      have hc := hsr0.comp (0 : ℝ) (hasDerivAt_qf_im z)
      rw [hq_z0] at hc
      exact hc.congr_deriv (by ring)
    have hrt0 : Real.sqrt (qf (z + Complex.I * ((0 : ℝ) : ℂ))) ≠ 0 := by
      rw [hq_z0]; exact (Real.sqrt_pos.2 hq0).ne'
    have hi := hsr.inv hrt0
    rw [hq_z0] at hi
    exact hi.congr_deriv (by rw [Real.sq_sqrt hq0.le]; ring)
  have hz_d : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
    exact this.congr_deriv (by simp)
  have hd : HasDerivAt (fun t : ℝ => u1 (z + Complex.I * (t : ℂ)))
      ((-(2 * z.im / (2 * Real.sqrt (qf z)) / qf z)) • z + ((Real.sqrt (qf z))⁻¹ : ℝ) • Complex.I) 0 := by
    have hsm := hsq.smul hz_d
    change HasDerivAt (fun t : ℝ => (Real.sqrt (qf (z + Complex.I * (t : ℂ))))⁻¹ • (z + Complex.I * (t : ℂ)))
      ((Real.sqrt (qf (z + Complex.I * ((0 : ℝ) : ℂ))))⁻¹ • Complex.I +
       (-(2 * z.im / (2 * Real.sqrt (qf z)) / qf z)) • (z + Complex.I * ((0 : ℝ) : ℂ))) 0 at hsm
    rw [hq_z0, Complex.ofReal_zero, mul_zero, add_zero, add_comm] at hsm
    exact hsm
  rw [hd.deriv]
  have hrt : Real.sqrt (qf z) ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
  dsimp [u1, u3]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp; ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hq_sq : Real.sqrt (qf z) * Real.sqrt (qf z) = qf z := Real.mul_self_sqrt hq0.le
    dsimp [qf] at hq_sq ⊢
    field_simp; nlinarith [hq_sq]

private lemma u_dens_int :
    Integrable (fun z : ℂ =>
      (‖deriv (fun t : ℝ => u1 (z + (t : ℂ))) 0 - Complex.I * (u2 z : ℂ) * u1 z‖ ^ 2 +
       ‖deriv (fun t : ℝ => u1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * (u3 z : ℂ) * u1 z‖ ^ 2 +
       (deriv (fun t : ℝ => u3 (z + (t : ℂ))) 0 - deriv (fun t : ℝ => u2 (z + Complex.I * (t : ℂ))) 0) ^ 2 +
       2 * (1 - ‖u1 z‖ ^ 2) ^ 2 / 4) / 2) volume := by
  have hInt2 := integral_radial_inv_sq_cube.2
  have hrew : ∀ z : ℂ,
      (‖deriv (fun t : ℝ => u1 (z + (t : ℂ))) 0 - Complex.I * (u2 z : ℂ) * u1 z‖ ^ 2 +
       ‖deriv (fun t : ℝ => u1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * (u3 z : ℂ) * u1 z‖ ^ 2 +
       (deriv (fun t : ℝ => u3 (z + (t : ℂ))) 0 - deriv (fun t : ℝ => u2 (z + Complex.I * (t : ℂ))) 0) ^ 2 +
       2 * (1 - ‖u1 z‖ ^ 2) ^ 2 / 4) / 2 =
      1 / qf z ^ 3 + 2 / qf z ^ 4 + 1 / (4 * qf z ^ 2) := fun z => by
    have hpos : 0 < 1 / (Real.sqrt (qf z) * qf z) :=
      div_pos one_pos (mul_pos (Real.sqrt_pos.2 (qf_pos z)) (qf_pos z))
    rw [u_X_eq z, u_Y_eq z, u_B_eq z, one_sub_u1_sq z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos, one_div, inv_pow, mul_pow, Real.sq_sqrt (qf_pos z).le]
    field_simp; ring
  simp_rw [hrew]
  refine (hInt2.const_mul 4).mono' ?_ (Eventually.of_forall fun z => ?_)
  · have hcq : Continuous qf := qf_contDiff.continuous
    exact (((continuous_const.div (hcq.pow 3) fun z => (pow_pos (qf_pos z) 3).ne').add
      (continuous_const.div (hcq.pow 4) fun z => (pow_pos (qf_pos z) 4).ne')).add
      (continuous_const.div (continuous_const.mul (hcq.pow 2)) fun z =>
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (qf_pos z).ne'))).aestronglyMeasurable
  · have hnn : 0 ≤ 1 / qf z ^ 3 + 2 / qf z ^ 4 + 1 / (4 * qf z ^ 2) := by
      have ha : 0 ≤ 1 / qf z ^ 3 := div_nonneg zero_le_one (pow_nonneg (qf_pos z).le 3)
      have hb : 0 ≤ 2 / qf z ^ 4 := div_nonneg (by norm_num) (pow_nonneg (qf_pos z).le 4)
      have hc : 0 ≤ 1 / (4 * qf z ^ 2) := div_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg (qf_pos z).le 2))
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, qf_eq_norm z]
    have h1 : 1 ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    have h2 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ 3 := by nlinarith [sq_nonneg (1 + ‖z‖ ^ 2)]
    have h3 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ 4 := by nlinarith [sq_nonneg ((1 + ‖z‖ ^ 2) ^ 2)]
    have hinv1 : 1 / (1 + ‖z‖ ^ 2) ^ 3 ≤ 1 / (1 + ‖z‖ ^ 2) ^ 2 := one_div_le_one_div_of_le (by positivity) h2
    have hinv2 : 2 / (1 + ‖z‖ ^ 2) ^ 4 ≤ 2 * (1 / (1 + ‖z‖ ^ 2) ^ 2) := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 < (1 + ‖z‖ ^ 2) ^ 2) h3
      rwa [show 2 / (1 + ‖z‖ ^ 2) ^ 2 = 2 * (1 / (1 + ‖z‖ ^ 2) ^ 2) by ring] at this
    have hinv3 : 1 / (4 * (1 + ‖z‖ ^ 2) ^ 2) ≤ 1 / (1 + ‖z‖ ^ 2) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (1 + ‖z‖ ^ 2)])
    linarith

private lemma u_dd_eq (z : ℂ) :
    ((deriv (fun t : ℝ => u3 (z + (t : ℂ))) 0 - deriv (fun t : ℝ => u2 (z + Complex.I * (t : ℂ))) 0) *
      (1 - ‖if ‖u1 z‖ ≤ 1 then u1 z else u1 z / (‖u1 z‖ : ℂ)‖ ^ 2) +
     2 * Complex.im (starRingEnd ℂ
       (deriv (fun t : ℝ => if ‖u1 (z + (t : ℂ))‖ ≤ 1 then u1 (z + (t : ℂ)) else u1 (z + (t : ℂ)) / (‖u1 (z + (t : ℂ))‖ : ℂ)) 0 -
        Complex.I * (u2 z : ℂ) * (if ‖u1 z‖ ≤ 1 then u1 z else u1 z / (‖u1 z‖ : ℂ))) *
       (deriv (fun t : ℝ => if ‖u1 (z + Complex.I * (t : ℂ))‖ ≤ 1 then u1 (z + Complex.I * (t : ℂ)) else u1 (z + Complex.I * (t : ℂ)) / (‖u1 (z + Complex.I * (t : ℂ))‖ : ℂ)) 0 -
        Complex.I * (u3 z : ℂ) * (if ‖u1 z‖ ≤ 1 then u1 z else u1 z / (‖u1 z‖ : ℂ))))) / (2 * Real.pi) =
    2 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 3) := by
  have htr : ∀ w : ℂ, (if ‖u1 w‖ ≤ 1 then u1 w else u1 w / (‖u1 w‖ : ℂ)) = u1 w :=
    fun w => ite_eq_left (u1_norm_lt1 w).le
  simp_rw [htr]
  rw [u_B_eq z, one_sub_u1_sq z, u_X_eq z, u_Y_eq z]
  have hrt : (1 / (Real.sqrt (qf z) * qf z)) ^ 2 = 1 / qf z ^ 3 := by
    rw [one_div, inv_pow, mul_pow, Real.sq_sqrt (qf_pos z).le]; ring
  simp only [Complex.conj_ofReal, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_add, mul_zero, add_zero, zero_mul]
  rw [← sq (1 / (Real.sqrt (qf z) * qf z)), hrt, qf_eq_norm z]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hq : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma u_deg_int : Integrable (fun z : ℂ => (2 : ℝ) / (Real.pi * (1 + ‖z‖ ^ 2) ^ 3)) volume := by
  have hInt2 := integral_radial_inv_sq_cube.2
  have hcont3 : Continuous (fun r : ℝ => (2 : ℝ) / (Real.pi * (1 + r ^ 2) ^ 3)) :=
    continuous_const.div (continuous_const.mul ((continuous_const.add (continuous_pow 2)).pow 3)) fun r =>
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero 3 (by nlinarith [sq_nonneg r] : (0 : ℝ) < 1 + r ^ 2).ne')
  refine hInt2.mono' ((hcont3.comp continuous_norm).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le (pow_nonneg (by positivity) 3)))]
  have h1 : 1 ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  have h2 : (1 + ‖z‖ ^ 2) ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ 3 := by nlinarith [sq_nonneg (1 + ‖z‖ ^ 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  nlinarith

private lemma u_tail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
    |‖u1 z‖ - 1| < ε ∧
    |deriv (fun t : ℝ => u3 (z + (t : ℂ))) 0 - deriv (fun t : ℝ => u2 (z + Complex.I * (t : ℂ))) 0| < ε := by
  intro ε hε
  set R : ℝ := max 1 (Real.sqrt (2 / ε))
  refine ⟨R, lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz => ?_⟩
  have hR2 : 2 / ε ≤ R ^ 2 := by
    have : Real.sqrt (2 / ε) ≤ R := le_max_right _ _
    calc 2 / ε = Real.sqrt (2 / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ R ^ 2 := by nlinarith [Real.sqrt_nonneg (2 / ε)]
  have hq_gt : 2 / ε < qf z := by
    rw [qf_eq_norm z]
    have : R ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [le_max_left 1 (Real.sqrt (2 / ε))]
    linarith
  have hinv_lt : 1 / qf z < ε / 2 := by
    rw [div_lt_div_iff₀ (qf_pos z) (by norm_num)]
    have := (div_lt_iff₀ hε).1 hq_gt
    linarith
  constructor
  · rw [abs_lt]
    have h1 : 1 - ‖u1 z‖ < ε := by
      have hsq : 1 - ‖u1 z‖ ^ 2 = 1 / qf z := one_sub_u1_sq z
      have hfac : 1 - ‖u1 z‖ ≤ 1 - ‖u1 z‖ ^ 2 := by
        nlinarith [norm_nonneg (u1 z), (u1_norm_lt1 z).le]
      linarith
    exact ⟨by linarith, by linarith [u1_norm_lt1 z]⟩
  · rw [u_B_eq z, abs_of_pos (div_pos (by norm_num) (pow_pos (qf_pos z) 2))]
    have hle : 2 / qf z ^ 2 ≤ 2 * (1 / qf z) := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (qf_pos z) (show qf z ≤ qf z ^ 2 by nlinarith [qf_ge_one z])
      rwa [show 2 / qf z = 2 * (1 / qf z) by ring] at this
    linarith

private lemma u_eq_of_sameTail (V : (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ))
    (hV : ContDiff ℝ ⊤ V.1 ∧ ContDiff ℝ ⊤ V.2.1 ∧ ContDiff ℝ ⊤ V.2.2)
    (hST : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → u1 z = V.1 z ∧ u2 z = V.2.1 z ∧ u3 z = V.2.2 z) :
    (u1, u2, u3) = V := by
  obtain ⟨R, _, hEq⟩ := hST
  have hok := u_contDiff
  have e1 : u1 = V.1 := eq_of_contDiff_top_eq_outside hok.1 hV.1 (fun z hz => (hEq z hz).1)
  have e2 : u2 = V.2.1 := eq_of_contDiff_top_eq_outside hok.2.1 hV.2.1 (fun z hz => (hEq z hz).2.1)
  have e3 : u3 = V.2.2 := eq_of_contDiff_top_eq_outside hok.2.2 hV.2.2 (fun z hz => (hEq z hz).2.2)
  exact Prod.ext e1 (Prod.ext e2 e3)

end GeoMagRef

theorem Conjectures.Cuts.Refutee06044a29d95c2dd341b2df6 : ¬ (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2
let trunc := fun (U : Field) (z : ℂ) => if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖:ℂ)
let dxT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*trunc U z
let dyT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*trunc U z
let dens := fun (ell : ℝ) (U : Field) (z : ℂ) => (‖X U z‖^2+‖Y U z‖^2+B U z^2+ell*(1-‖U.1 z‖^2)^2/4)/2
let en := fun ell U => ∫ z : ℂ, dens ell U z
let degreeDensity := fun (U : Field) (z : ℂ) => (B U z*(1-‖trunc U z‖^2)+2*Complex.im (starRingEnd ℂ (dxT U z)*dyT U z))/(2*Real.pi)
let deg := fun U => ∫ z : ℂ, degreeDensity U z

let tail := fun (U : Field) => ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → |‖U.1 z‖-1| < ε ∧ |B U z| < ε
let sameTail := fun (U V : Field) => ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → U.1 z = V.1 z ∧ U.2.1 z = V.2.1 z ∧ U.2.2 z = V.2.2 z
let localMin := fun (s : ℝ) (U : Field) => ∀ V : Field, ok V → MeasureTheory.Integrable (dens s V) → sameTail U V → en s U ≤ en s V
∀ (s : ℝ) (U : Field), 1 < s → ok U → MeasureTheory.Integrable (dens s U) → MeasureTheory.Integrable (degreeDensity U) → (∃ n : ℤ, n ≠ 0 ∧ deg U = (n:ℝ)) → (∀ z, ‖U.1 z‖ ≤ 1) → tail U → localMin s U → ∀ z : ℂ, |B U z| < s/2*Real.rpow (1-‖U.1 z‖^2) (1/s))) := by
  classical
  intro h
  have hbad := h 2 (GeoMagRef.u1, GeoMagRef.u2, GeoMagRef.u3) (by norm_num)
    GeoMagRef.u_contDiff
    GeoMagRef.u_dens_int
    (by simpa only [GeoMagRef.u_dd_eq] using GeoMagRef.u_deg_int)
    ⟨1, by norm_num, by simpa only [GeoMagRef.u_dd_eq, Int.cast_one] using GeoMagRef.integral_radial_inv_sq_cube.1⟩
    (fun z => (GeoMagRef.u1_norm_lt1 z).le)
    GeoMagRef.u_tail
    (fun V hV _ hST => by
      have hUV := GeoMagRef.u_eq_of_sameTail V hV hST
      rw [hUV])
    0
  dsimp only at hbad
  rw [GeoMagRef.u_B_eq 0, show GeoMagRef.u1 0 = 0 by simp [GeoMagRef.u1]] at hbad
  norm_num [GeoMagRef.qf] at hbad
