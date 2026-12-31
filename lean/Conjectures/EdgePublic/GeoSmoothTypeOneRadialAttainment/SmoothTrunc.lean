import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.GreenDisc

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-! ### Smooth truncation Green identity and degree on a circle -/

lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Differentiable ℝ f) (w d : ℂ) :
    HasDerivAt (fun t : ℝ => f (w + d * (t : ℂ))) (fderiv ℝ f w d) 0 := by
  have hl : HasDerivAt (fun t : ℝ => w + d * (t : ℂ)) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul d).const_add w
  have hfa : HasFDerivAt f (fderiv ℝ f w) (w + d * ((0 : ℝ) : ℂ)) := by simpa using (hf w).hasFDerivAt
  exact hfa.comp_hasDerivAt (0 : ℝ) hl

lemma deriv_line_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Differentiable ℝ f) (w d : ℂ) :
    deriv (fun t : ℝ => f (w + d * (t : ℂ))) 0 = fderiv ℝ f w d :=
  (hasDerivAt_line hf w d).deriv

lemma deriv_x_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Differentiable ℝ f) (w : ℂ) :
    deriv (fun t : ℝ => f (w + (t : ℂ))) 0 = fderiv ℝ f w 1 := by
  simpa using deriv_line_eq_fderiv hf w 1

private lemma smTop_ne_zero : (WithTop.some (⊤ : WithTop ℕ) : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.mpr ENat.top_ne_zero

private lemma smTop_add_one_le :
    (WithTop.some (⊤ : WithTop ℕ) : WithTop ℕ∞) + 1 ≤ WithTop.some (⊤ : WithTop ℕ) := by
  change ((⊤ : ℕ∞) + (1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)
  simp

private lemma one_le_smTop : (1 : WithTop ℕ∞) ≤ WithTop.some (⊤ : WithTop ℕ) :=
  WithTop.coe_le_coe.mpr le_top

private lemma two_le_smTop : (2 : WithTop ℕ∞) ≤ WithTop.some (⊤ : WithTop ℕ) :=
  WithTop.coe_le_coe.mpr le_top

private lemma three_le_smTop : (2 : WithTop ℕ∞) + 1 ≤ WithTop.some (⊤ : WithTop ℕ) :=
  WithTop.coe_le_coe.mpr le_top

lemma magB_continuous {U : Field} (hok : okS U) : Continuous (magB U) := by
  have hx : dx U.2.2 = fun w => fderiv ℝ U.2.2 w 1 :=
    funext fun w => deriv_x_eq_fderiv (hok.2.2.differentiable smTop_ne_zero) w
  have hy : dy U.2.1 = fun w => fderiv ℝ U.2.1 w Complex.I :=
    funext fun w => deriv_line_eq_fderiv (hok.2.1.differentiable smTop_ne_zero) w Complex.I
  unfold magB; rw [hx, hy]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hok.2.2.continuous_fderiv smTop_ne_zero)).sub
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hok.2.1.continuous_fderiv smTop_ne_zero))

private lemma truncS_deriv_eq {U : Field} (hok : okS U) (δ : ℝ) (hδ : 0 < δ) (w d : ℂ) :
    let u := ‖U.1 w‖ ^ 2
    let s := smoothMax1 δ u
    let dφ := fderiv ℝ U.1 w d
    let du := 2 * (starRingEnd ℂ (U.1 w) * dφ).re
    HasDerivAt (fun t : ℝ => truncS δ U (w + d * (t : ℂ)))
      (dφ / (Real.sqrt s : ℂ) - U.1 w * ((deriv (smoothMax1 δ) u * du / (2 * s * Real.sqrt s) : ℝ) : ℂ)) 0 := by
  intro u s dφ du
  have hφt : HasDerivAt (fun t : ℝ => U.1 (w + d * (t : ℂ))) dφ 0 :=
    hasDerivAt_line (hok.1.differentiable smTop_ne_zero) w d
  have hu_t : HasDerivAt (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖ ^ 2) du 0 := by
    have heq : (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖ ^ 2) =
        fun t : ℝ => (U.1 (w + d * (t : ℂ))).re ^ 2 + (U.1 (w + d * (t : ℂ))).im ^ 2 :=
      funext fun t => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφt
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφt
    have h1 := (hasDerivAt_pow 2 (U.1 (w + d * ((0 : ℝ) : ℂ))).re).comp (0 : ℝ) hre
    have h2 := (hasDerivAt_pow 2 (U.1 (w + d * ((0 : ℝ) : ℂ))).im).comp (0 : ℝ) him
    exact (h1.add h2).congr_deriv (by
      dsimp only [du]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring)
  have hs_t : HasDerivAt (fun t : ℝ => smoothMax1 δ (‖U.1 (w + d * (t : ℂ))‖ ^ 2))
      (deriv (smoothMax1 δ) u * du) 0 := by
    have hsd : HasDerivAt (smoothMax1 δ) (deriv (smoothMax1 δ) u) (‖U.1 (w + d * ((0 : ℝ) : ℂ))‖ ^ 2) := by
      simpa [u] using ((smoothMax1_contDiff δ hδ).differentiable (by simp) u).hasDerivAt
    exact HasDerivAt.comp (h₂ := smoothMax1 δ) (0 : ℝ) hsd hu_t
  have hrt_t : HasDerivAt (fun t : ℝ => (Real.sqrt (smoothMax1 δ (‖U.1 (w + d * (t : ℂ))‖ ^ 2)) : ℂ))
      ((deriv (smoothMax1 δ) u * du / (2 * Real.sqrt s) : ℝ) : ℂ) 0 := by
    have hpos : smoothMax1 δ (‖U.1 (w + d * ((0 : ℝ) : ℂ))‖ ^ 2) ≠ 0 := by
      simpa [u] using (smoothMax1_pos δ u).ne'
    have hsr := hs_t.sqrt hpos
    exact (hsr.congr_deriv (by simp [u, s])).ofReal_comp
  have hdiv := hφt.div hrt_t (by simpa [u, s] using Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (smoothMax1_pos δ u)).ne')
  refine hdiv.congr_deriv ?_
  have hsne : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (smoothMax1_pos δ u)).ne'
  have hsq_s : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
    exact_mod_cast Real.sq_sqrt (smoothMax1_pos δ u).le
  have hs_ne_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (smoothMax1_pos δ u).ne'
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  change (dφ * (Real.sqrt s : ℂ) - U.1 w * ((deriv (smoothMax1 δ) u * du / (2 * Real.sqrt s) : ℝ) : ℂ)) / (Real.sqrt s : ℂ) ^ 2 = _
  push_cast; field_simp [hsne, hs_ne_c]; rw [← hsq_s]; ring

private lemma circle_phase_deriv_continuous {U : Field} (hok : okS U) {R t₀ : ℝ} (ht₀ : 0 < t₀)
    (hcirc : ∀ θ : ℝ, t₀ < ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :
    Continuous (fun θ : ℝ =>
      let z := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let ψ := U.1 z / (‖U.1 z‖ : ℂ)
      let dψ := deriv (fun t : ℝ => U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
        (‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ
      (starRingEnd ℂ ψ * dψ).im) := by
  let ptR : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hpr : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) ptR :=
    (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))).of_le le_top
  have hU_pr : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => U.1 (ptR t)) := hok.1.comp hpr
  have hre_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => (U.1 (ptR t)).re) :=
    (Complex.reCLM.contDiff.of_le le_top).comp hU_pr
  have him_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => (U.1 (ptR t)).im) :=
    (Complex.imCLM.contDiff.of_le le_top).comp hU_pr
  have hns_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => (U.1 (ptR t)).re ^ 2 + (U.1 (ptR t)).im ^ 2) :=
    (hre_cd.pow 2).add (him_cd.pow 2)
  have hnm_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => ‖U.1 (ptR t)‖) := by
    have heq : (fun s : ℝ => ‖U.1 (ptR s)‖) = fun s => Real.sqrt ((U.1 (ptR s)).re ^ 2 + (U.1 (ptR s)).im ^ 2) :=
      funext fun s => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq, contDiff_iff_contDiffAt]; intro t
    have hne : (U.1 (ptR t)).re ^ 2 + (U.1 (ptR t)).im ^ 2 ≠ 0 := by
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity [lt_trans ht₀ (hcirc t)]
    exact ((Real.contDiffAt_sqrt hne).of_le le_top).comp t hns_cd.contDiffAt
  have hinv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => (‖U.1 (ptR t)‖)⁻¹) :=
    hnm_cd.inv fun t => (lt_trans ht₀ (hcirc t)).ne'
  have hq_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => U.1 (ptR t) / (‖U.1 (ptR t)‖ : ℂ)) := by
    have heq : (fun t : ℝ => U.1 (ptR t) / (‖U.1 (ptR t)‖ : ℂ)) =
        fun t => (‖U.1 (ptR t)‖)⁻¹ • U.1 (ptR t) := by
      funext t; rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    rw [heq]; exact hinv_cd.smul hU_pr
  exact Complex.continuous_im.comp ((Complex.continuous_conj.comp hq_cd.continuous).mul (hq_cd.continuous_deriv one_le_smTop))

private lemma smooth_phase_im_scale {U : Field} (hok : okS U) {R θ : ℝ}
    {g : ℝ → ℝ} {dg : ℝ} (hg : HasDerivAt g dg θ) (hgn : g θ ≠ 0) :
    let ptR : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    let z := ptR θ
    let d_vec : ℂ := (R : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))
    (starRingEnd ℂ (U.1 z / (g θ : ℂ)) * deriv (fun t : ℝ => U.1 (ptR t) / (g t : ℂ)) θ).im =
      (starRingEnd ℂ (U.1 z) * fderiv ℝ U.1 z d_vec).im / (g θ) ^ 2 := by
  intro ptR z d_vec
  have hd_ang : HasDerivAt ptR d_vec θ := by
    simpa [ptR, d_vec, mul_assoc, mul_left_comm, mul_comm] using
      (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp.const_mul (R : ℂ))
  have hψ_dθ : HasDerivAt (fun t : ℝ => U.1 (ptR t)) (fderiv ℝ U.1 z d_vec) θ :=
    ((hok.1.differentiable smTop_ne_zero) z).hasFDerivAt.comp_hasDerivAt θ hd_ang
  have hdiv : deriv (fun t : ℝ => U.1 (ptR t) / (g t : ℂ)) θ =
      (fderiv ℝ U.1 z d_vec * (g θ : ℂ) - U.1 z * (dg : ℂ)) / (g θ : ℂ) ^ 2 :=
    (hψ_dθ.div hg.ofReal_comp (Complex.ofReal_ne_zero.mpr hgn)).deriv
  rw [hdiv]
  have hsq_u : (starRingEnd ℂ (U.1 z) * U.1 z).im = 0 := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
  have hmul_im_r : ∀ (w : ℂ) (r : ℝ), (w * (r : ℂ)).im = w.im * r := fun w r => by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← pow_succ',
    show (g θ : ℂ) ^ 3 = ((g θ ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im,
    mul_sub, Complex.sub_im, show starRingEnd ℂ (U.1 z) * (fderiv ℝ U.1 z d_vec * (g θ : ℂ)) =
      (starRingEnd ℂ (U.1 z) * fderiv ℝ U.1 z d_vec) * (g θ : ℂ) by ring,
    show starRingEnd ℂ (U.1 z) * (U.1 z * (dg : ℂ)) = (starRingEnd ℂ (U.1 z) * U.1 z) * (dg : ℂ) by ring,
    hmul_im_r, hmul_im_r, hsq_u, zero_mul, sub_zero]
  field_simp [hgn]

private lemma curl_smooth_identity {U : Field} (hok : okS U) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    let Uδ : Field := (truncS δ U, U.2.1, U.2.2)
    let jx : ℂ → ℝ := fun w => (starRingEnd ℂ (Uδ.1 w) * covX Uδ w).im
    let jy : ℂ → ℝ := fun w => (starRingEnd ℂ (Uδ.1 w) * covY Uδ w).im
    dx (fun w => U.2.2 w + jy w) z - dy (fun w => U.2.1 w + jx w) z =
      magB U z * (1 - ‖Uδ.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX Uδ z) * covY Uδ z).im := by
  intro Uδ jx jy
  have hψ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) Uδ.1 := truncS_contDiffS hδ hok.1
  have hψ_d : Differentiable ℝ Uδ.1 := hψ_cd.differentiable smTop_ne_zero
  have hAx_d : Differentiable ℝ U.2.1 := hok.2.1.differentiable smTop_ne_zero
  have hAy_d : Differentiable ℝ U.2.2 := hok.2.2.differentiable smTop_ne_zero
  have hψx_eq : ∀ w, deriv (fun t : ℝ => Uδ.1 (w + (t : ℂ))) 0 = fderiv ℝ Uδ.1 w 1 :=
    fun w => deriv_x_eq_fderiv hψ_d w
  have hψy_eq : ∀ w, deriv (fun t : ℝ => Uδ.1 (w + Complex.I * (t : ℂ))) 0 = fderiv ℝ Uδ.1 w Complex.I :=
    fun w => deriv_line_eq_fderiv hψ_d w Complex.I
  have hdx_ψx : HasDerivAt (fun t : ℝ => fderiv ℝ Uδ.1 (z + (t : ℂ)) Complex.I)
      (fderiv ℝ (fun w => fderiv ℝ Uδ.1 w Complex.I) z 1) 0 := by
    have hdf := ((hψ_cd.fderiv_right (m := 2) three_le_smTop).differentiable (by simp))
    have hL : Differentiable ℝ (fun w => fderiv ℝ Uδ.1 w Complex.I) :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiable.comp hdf
    simpa using hasDerivAt_line hL z 1
  have hdy_ψx : HasDerivAt (fun t : ℝ => fderiv ℝ Uδ.1 (z + Complex.I * (t : ℂ)) 1)
      (fderiv ℝ (fun w => fderiv ℝ Uδ.1 w 1) z Complex.I) 0 := by
    have hdf := ((hψ_cd.fderiv_right (m := 2) three_le_smTop).differentiable (by simp))
    have hL : Differentiable ℝ (fun w => fderiv ℝ Uδ.1 w 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).differentiable.comp hdf
    exact hasDerivAt_line hL z Complex.I
  have hsymm : fderiv ℝ (fun w => fderiv ℝ Uδ.1 w Complex.I) z 1 =
      fderiv ℝ (fun w => fderiv ℝ Uδ.1 w 1) z Complex.I := by
    have h2 := ((hψ_cd.of_le two_le_smTop).contDiffAt (x := z)).isSymmSndFDerivAt (n := 2) (by simp)
    have ha : fderiv ℝ (fun w => fderiv ℝ Uδ.1 w Complex.I) z 1 = fderiv ℝ (fderiv ℝ Uδ.1) z 1 Complex.I := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℂ Complex.I).hasFDerivAt.comp z
        (((hψ_cd.fderiv_right (m := 2) three_le_smTop).differentiable (by simp) z).hasFDerivAt)).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ Complex.I) ∘ (fderiv ℝ Uδ.1)) z 1 = _
      rw [h1]; rfl
    have hb : fderiv ℝ (fun w => fderiv ℝ Uδ.1 w 1) z Complex.I = fderiv ℝ (fderiv ℝ Uδ.1) z Complex.I 1 := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp z
        (((hψ_cd.fderiv_right (m := 2) three_le_smTop).differentiable (by simp) z).hasFDerivAt)).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)) ∘ (fderiv ℝ Uδ.1)) z Complex.I = _
      rw [h1]; rfl
    rw [ha, hb]; exact h2.eq 1 Complex.I
  have hdjy : dx jy z = (starRingEnd ℂ (fderiv ℝ Uδ.1 z 1) * covY Uδ z +
      starRingEnd ℂ (Uδ.1 z) * (fderiv ℝ (fun w => fderiv ℝ Uδ.1 w Complex.I) z 1 -
        Complex.I * (dx U.2.2 z : ℂ) * Uδ.1 z -
        Complex.I * (U.2.2 z : ℂ) * fderiv ℝ Uδ.1 z 1)).im := by
    have hψ_x : HasDerivAt (fun t : ℝ => Uδ.1 (z + (t : ℂ))) (fderiv ℝ Uδ.1 z 1) 0 := by
      simpa using hasDerivAt_line hψ_d z 1
    have hc_x : HasDerivAt (fun t : ℝ => starRingEnd ℂ (Uδ.1 (z + (t : ℂ))))
        (starRingEnd ℂ (fderiv ℝ Uδ.1 z 1)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_x
    have hAy_x : HasDerivAt (fun t : ℝ => (U.2.2 (z + (t : ℂ)) : ℂ)) (dx U.2.2 z : ℂ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => U.2.2 (z + (t : ℂ))) (fderiv ℝ U.2.2 z 1) 0 := by
        simpa using hasDerivAt_line hAy_d z 1
      rw [show dx U.2.2 z = fderiv ℝ U.2.2 z 1 from deriv_x_eq_fderiv hAy_d z]
      exact h1.ofReal_comp
    have hcovY_x : HasDerivAt (fun t : ℝ => covY Uδ (z + (t : ℂ)))
        (fderiv ℝ (fun w => fderiv ℝ Uδ.1 w Complex.I) z 1 -
          Complex.I * (dx U.2.2 z : ℂ) * Uδ.1 z -
          Complex.I * (U.2.2 z : ℂ) * fderiv ℝ Uδ.1 z 1) 0 := by
      have heq : (fun t : ℝ => covY Uδ (z + (t : ℂ))) =
          fun t : ℝ => fderiv ℝ Uδ.1 (z + (t : ℂ)) Complex.I -
            Complex.I * (U.2.2 (z + (t : ℂ)) : ℂ) * Uδ.1 (z + (t : ℂ)) :=
        funext fun t => by unfold covY; rw [hψy_eq]
      rw [heq]
      have hm := (hAy_x.const_mul Complex.I).mul hψ_x
      exact (hdx_ψx.sub hm).congr_deriv (by simp; ring)
    have htot := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc_x.mul hcovY_x)
    exact (htot.congr_deriv (by simp)).deriv
  have hdjx : dy jx z = (starRingEnd ℂ (fderiv ℝ Uδ.1 z Complex.I) * covX Uδ z +
      starRingEnd ℂ (Uδ.1 z) * (fderiv ℝ (fun w => fderiv ℝ Uδ.1 w 1) z Complex.I -
        Complex.I * (dy U.2.1 z : ℂ) * Uδ.1 z -
        Complex.I * (U.2.1 z : ℂ) * fderiv ℝ Uδ.1 z Complex.I)).im := by
    have hψ_y : HasDerivAt (fun t : ℝ => Uδ.1 (z + Complex.I * (t : ℂ))) (fderiv ℝ Uδ.1 z Complex.I) 0 :=
      hasDerivAt_line hψ_d z Complex.I
    have hc_y : HasDerivAt (fun t : ℝ => starRingEnd ℂ (Uδ.1 (z + Complex.I * (t : ℂ))))
        (starRingEnd ℂ (fderiv ℝ Uδ.1 z Complex.I)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_y
    have hAx_y : HasDerivAt (fun t : ℝ => (U.2.1 (z + Complex.I * (t : ℂ)) : ℂ)) (dy U.2.1 z : ℂ) 0 := by
      rw [show dy U.2.1 z = fderiv ℝ U.2.1 z Complex.I from deriv_line_eq_fderiv hAx_d z Complex.I]
      exact (hasDerivAt_line hAx_d z Complex.I).ofReal_comp
    have hcovX_y : HasDerivAt (fun t : ℝ => covX Uδ (z + Complex.I * (t : ℂ)))
        (fderiv ℝ (fun w => fderiv ℝ Uδ.1 w 1) z Complex.I -
          Complex.I * (dy U.2.1 z : ℂ) * Uδ.1 z -
          Complex.I * (U.2.1 z : ℂ) * fderiv ℝ Uδ.1 z Complex.I) 0 := by
      have heq : (fun t : ℝ => covX Uδ (z + Complex.I * (t : ℂ))) =
          fun t : ℝ => fderiv ℝ Uδ.1 (z + Complex.I * (t : ℂ)) 1 -
            Complex.I * (U.2.1 (z + Complex.I * (t : ℂ)) : ℂ) * Uδ.1 (z + Complex.I * (t : ℂ)) :=
        funext fun t => by unfold covX; rw [hψx_eq]
      rw [heq]
      have hm := (hAx_y.const_mul Complex.I).mul hψ_y
      exact (hdy_ψx.sub hm).congr_deriv (by simp; ring)
    have htot := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc_y.mul hcovX_y)
    exact (htot.congr_deriv (by simp)).deriv
  have hadd_dx : dx (fun w => U.2.2 w + jy w) z = dx U.2.2 z + dx jy z := by
    have hjy_d : Differentiable ℝ jy := by
      have hψx_d : Differentiable ℝ (fun w => covY Uδ w) := by
        have heq : (fun w => covY Uδ w) = fun w => fderiv ℝ Uδ.1 w Complex.I -
            Complex.I * (U.2.2 w : ℂ) * Uδ.1 w := funext fun w => by unfold covY; rw [hψy_eq]
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiable.comp
          ((hψ_cd.fderiv_right (m := 2) three_le_smTop).differentiable (by simp))).sub
          ((Complex.ofRealCLM.differentiable.comp hAy_d |>.const_mul Complex.I).mul hψ_d)
      exact Complex.imCLM.differentiable.comp
        ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp hψ_d).mul hψx_d)
    unfold dx
    have h1 : HasDerivAt (fun t : ℝ => U.2.2 (z + (t : ℂ))) (fderiv ℝ U.2.2 z 1) 0 := by
      simpa using hasDerivAt_line hAy_d z 1
    have h2 : HasDerivAt (fun t : ℝ => jy (z + (t : ℂ))) (fderiv ℝ jy z 1) 0 := by
      simpa using hasDerivAt_line hjy_d z 1
    exact (h1.add h2).deriv.trans
      (by rw [deriv_x_eq_fderiv hAy_d z, deriv_x_eq_fderiv hjy_d z])
  have hadd_dy : dy (fun w => U.2.1 w + jx w) z = dy U.2.1 z + dy jx z := by
    have hjx_d : Differentiable ℝ jx := by
      have hψx_d : Differentiable ℝ (fun w => covX Uδ w) := by
        have heq : (fun w => covX Uδ w) = fun w => fderiv ℝ Uδ.1 w 1 -
            Complex.I * (U.2.1 w : ℂ) * Uδ.1 w := funext fun w => by unfold covX; rw [hψx_eq]
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).differentiable.comp
          ((hψ_cd.fderiv_right (m := 2) three_le_smTop).differentiable (by simp))).sub
          ((Complex.ofRealCLM.differentiable.comp hAx_d |>.const_mul Complex.I).mul hψ_d)
      exact Complex.imCLM.differentiable.comp
        ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp hψ_d).mul hψx_d)
    unfold dy
    exact ((hasDerivAt_line hAx_d z Complex.I).add (hasDerivAt_line hjx_d z Complex.I)).deriv.trans
      (by rw [deriv_line_eq_fderiv hAx_d z Complex.I, deriv_line_eq_fderiv hjx_d z Complex.I])
  rw [hadd_dx, hadd_dy, hdjy, hdjx, hsymm]
  have hcx_val : covX Uδ z = fderiv ℝ Uδ.1 z 1 - Complex.I * (U.2.1 z : ℂ) * Uδ.1 z := by
    unfold covX; rw [hψx_eq]
  have hcy_val : covY Uδ z = fderiv ℝ Uδ.1 z Complex.I - Complex.I * (U.2.2 z : ℂ) * Uδ.1 z := by
    unfold covY; rw [hψy_eq]
  rw [hcx_val, hcy_val]; unfold magB
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma hasDerivAt_norm_of_pos {f : ℝ → ℂ} {f' : ℂ} {θ : ℝ}
    (hf : HasDerivAt f f' θ) (hpos : 0 < ‖f θ‖) :
    HasDerivAt (fun t : ℝ => ‖f t‖) ((starRingEnd ℂ (f θ) * f').re / ‖f θ‖) θ := by
  have hre : HasDerivAt (fun t : ℝ => (f t).re) f'.re θ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hf
  have him : HasDerivAt (fun t : ℝ => (f t).im) f'.im θ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hf
  have hns : HasDerivAt (fun t : ℝ => (f t).re ^ 2 + (f t).im ^ 2)
      (2 * (starRingEnd ℂ (f θ) * f').re) θ := by
    have h1 := (hasDerivAt_pow 2 (f θ).re).comp θ hre
    have h2 := (hasDerivAt_pow 2 (f θ).im).comp θ him
    exact (h1.add h2).congr_deriv (by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Nat.cast_ofNat]; ring)
  have hne : (f θ).re ^ 2 + (f θ).im ^ 2 ≠ 0 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; positivity
  have hsr := hns.sqrt hne
  have heq : (fun t : ℝ => Real.sqrt ((f t).re ^ 2 + (f t).im ^ 2)) = fun t : ℝ => ‖f t‖ :=
    funext fun t => by rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [heq] at hsr
  refine hsr.congr_deriv ?_
  have hrt : Real.sqrt ((f θ).re ^ 2 + (f θ).im ^ 2) = ‖f θ‖ := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [hrt]; field_simp [hpos.ne']

private lemma smooth_rhs_pt_eq {U : Field} (hok : okS U) {δ R θ : ℝ} (hδ : 0 < δ)
    (hψ_pos : 0 < ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :
    let ptR : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    let z := ptR θ
    let Uδ : Field := (truncS δ U, U.2.1, U.2.2)
    let jx := (starRingEnd ℂ (Uδ.1 z) * covX Uδ z).im
    let jy := (starRingEnd ℂ (Uδ.1 z) * covY Uδ z).im
    let ψ := U.1 z / (‖U.1 z‖ : ℂ)
    let dψ := deriv (fun t : ℝ => U.1 (ptR t) / (‖U.1 (ptR t)‖ : ℂ)) θ
    let Aτ := -U.2.1 z * Real.sin θ + U.2.2 z * Real.cos θ
    R * (-(U.2.1 z + jx) * Real.sin θ + (U.2.2 z + jy) * Real.cos θ) =
      (1 - ‖truncS δ U z‖ ^ 2) * (R * Aτ) + ‖truncS δ U z‖ ^ 2 * (starRingEnd ℂ ψ * dψ).im := by
  intro ptR z Uδ jx jy ψ dψ Aτ
  set s := smoothMax1 δ (‖U.1 z‖ ^ 2)
  have hU_d := (hok.1.differentiable smTop_ne_zero) z
  have hd_ang : HasDerivAt ptR ((R : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
    simpa [ptR, mul_assoc, mul_left_comm, mul_comm] using
      (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp.const_mul (R : ℂ))
  set d_vec : ℂ := (R : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))
  have hψ_dθ := hU_d.hasFDerivAt.comp_hasDerivAt θ hd_ang
  have hdx_ψ : deriv (fun t : ℝ => truncS δ U (z + (t : ℂ))) 0 = fderiv ℝ (truncS δ U) z 1 :=
    deriv_x_eq_fderiv ((truncS_contDiffS hδ hok.1).differentiable smTop_ne_zero) z
  have hdy_ψ : deriv (fun t : ℝ => truncS δ U (z + Complex.I * (t : ℂ))) 0 = fderiv ℝ (truncS δ U) z Complex.I :=
    deriv_line_eq_fderiv ((truncS_contDiffS hδ hok.1).differentiable smTop_ne_zero) z Complex.I
  have hd_vec_eq : d_vec = ((-R * Real.sin θ : ℝ) : ℂ) + ((R * Real.cos θ : ℝ) : ℂ) * Complex.I := by
    dsimp only [d_vec]; rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    apply Complex.ext <;> simp
  have hj_tang : R * (-jx * Real.sin θ + jy * Real.cos θ) =
      (starRingEnd ℂ (truncS δ U z) * fderiv ℝ (truncS δ U) z d_vec).im -
      ‖truncS δ U z‖ ^ 2 * (R * Aτ) := by
    have hlin : fderiv ℝ (truncS δ U) z d_vec =
        (-R * Real.sin θ) • fderiv ℝ (truncS δ U) z 1 + (R * Real.cos θ) • fderiv ℝ (truncS δ U) z Complex.I := by
      conv_lhs => rw [hd_vec_eq]
      rw [map_add, show ((-R * Real.sin θ : ℝ) : ℂ) = (-R * Real.sin θ) • (1 : ℂ) by simp,
        show ((R * Real.cos θ : ℝ) : ℂ) * Complex.I = (R * Real.cos θ) • Complex.I by simp,
        map_smul, map_smul]
    dsimp only [jx, jy, Uδ, Aτ]; unfold covX covY; rw [hdx_ψ, hdy_ψ, hlin]
    have hns : starRingEnd ℂ (truncS δ U z) * truncS δ U z = ((‖truncS δ U z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hiA1 : (starRingEnd ℂ (truncS δ U z) * (Complex.I * ((U.2.1 z : ℝ) : ℂ) * truncS δ U z)).im =
        U.2.1 z * ‖truncS δ U z‖ ^ 2 := by
      rw [show starRingEnd ℂ (truncS δ U z) * (Complex.I * ((U.2.1 z : ℝ) : ℂ) * truncS δ U z) =
        Complex.I * ((U.2.1 z : ℝ) : ℂ) * (starRingEnd ℂ (truncS δ U z) * truncS δ U z) by ring, hns]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hiA2 : (starRingEnd ℂ (truncS δ U z) * (Complex.I * ((U.2.2 z : ℝ) : ℂ) * truncS δ U z)).im =
        U.2.2 z * ‖truncS δ U z‖ ^ 2 := by
      rw [show starRingEnd ℂ (truncS δ U z) * (Complex.I * ((U.2.2 z : ℝ) : ℂ) * truncS δ U z) =
        Complex.I * ((U.2.2 z : ℝ) : ℂ) * (starRingEnd ℂ (truncS δ U z) * truncS δ U z) by ring, hns]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hLHS_im : ∀ (w₁ w₂ : ℂ) (a b : ℝ),
        (starRingEnd ℂ (truncS δ U z) * ((a : ℝ) • w₁ + (b : ℝ) • w₂)).im =
        a * (starRingEnd ℂ (truncS δ U z) * w₁).im + b * (starRingEnd ℂ (truncS δ U z) * w₂).im := fun w₁ w₂ a b => by
      rw [mul_add, Complex.add_im]
      simp only [Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hLHS_im, mul_sub, Complex.sub_im, hiA1, mul_sub, Complex.sub_im, hiA2]
    ring
  have hphase_eq : (starRingEnd ℂ (truncS δ U z) * fderiv ℝ (truncS δ U) z d_vec).im =
      ‖truncS δ U z‖ ^ 2 * (starRingEnd ℂ ψ * dψ).im := by
    have hts_d : HasDerivAt (fun t : ℝ => truncS δ U (ptR t)) (fderiv ℝ (truncS δ U) z d_vec) θ := by
      have hf : HasFDerivAt (truncS δ U) (fderiv ℝ (truncS δ U) z) z :=
        ((truncS_contDiffS hδ hok.1).differentiable smTop_ne_zero z).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt θ hf hd_ang
    have h1 : (starRingEnd ℂ (truncS δ U z) * fderiv ℝ (truncS δ U) z d_vec).im =
        (starRingEnd ℂ (U.1 z) * fderiv ℝ U.1 z d_vec).im / s := by
      rw [← hts_d.deriv]
      have hsm_d : DifferentiableAt ℝ (fun t : ℝ => smoothMax1 δ (‖U.1 (ptR t)‖ ^ 2)) θ := by
        have hns_d : DifferentiableAt ℝ (fun t : ℝ => ‖U.1 (ptR t)‖ ^ 2) θ := by
          have heq : (fun t : ℝ => ‖U.1 (ptR t)‖ ^ 2) = fun t => (U.1 (ptR t)).re ^ 2 + (U.1 (ptR t)).im ^ 2 :=
            funext fun t => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [heq]
          exact ((Complex.reCLM.differentiableAt.comp θ hψ_dθ.differentiableAt).pow 2).add
            ((Complex.imCLM.differentiableAt.comp θ hψ_dθ.differentiableAt).pow 2)
        exact ((smoothMax1_contDiff δ hδ).differentiable (by simp) _).comp θ hns_d
      have hg : HasDerivAt (fun t : ℝ => Real.sqrt (smoothMax1 δ (‖U.1 (ptR t)‖ ^ 2)))
          (deriv (fun t : ℝ => Real.sqrt (smoothMax1 δ (‖U.1 (ptR t)‖ ^ 2))) θ) θ :=
        (hsm_d.sqrt (smoothMax1_pos δ _).ne').hasDerivAt
      have h := smooth_phase_im_scale (R := R) hok hg (Real.sqrt_pos.mpr (smoothMax1_pos δ _)).ne'
      rwa [Real.sq_sqrt (smoothMax1_pos δ _).le] at h
    have h2 : (starRingEnd ℂ ψ * dψ).im =
        (starRingEnd ℂ (U.1 z) * fderiv ℝ U.1 z d_vec).im / ‖U.1 z‖ ^ 2 := by
      have hg : HasDerivAt (fun t : ℝ => ‖U.1 (ptR t)‖) ((starRingEnd ℂ (U.1 z) * fderiv ℝ U.1 z d_vec).re / ‖U.1 z‖) θ :=
        hasDerivAt_norm_of_pos hψ_dθ hψ_pos
      have h := smooth_phase_im_scale (R := R) (θ := θ) (g := fun t => ‖U.1 (ptR t)‖) hok hg hψ_pos.ne'
      exact h
    have htn : ‖truncS δ U z‖ ^ 2 = ‖U.1 z‖ ^ 2 / s := by
      unfold truncS; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (smoothMax1_pos δ _).le]
    have hzn : ‖U.1 z‖ ≠ 0 := hψ_pos.ne'
    have hsn : s ≠ 0 := (smoothMax1_pos δ _).ne'
    rw [h1, h2, htn]; field_simp [hzn, hsn]
  dsimp only [Aτ] at hj_tang ⊢
  linarith [hj_tang, hphase_eq]

private lemma volume_zero_and_deriv_ne_zero_real {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    volume {x : ℝ | g x = 0 ∧ deriv g x ≠ 0} = 0 := by
  let S : Set ℝ := {x : ℝ | g x = 0 ∧ deriv g x ≠ 0}
  have hcount : S.Countable := by
    have hiso : ∀ x ∈ S, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ∩ S = {x} := fun x ⟨hx0, hxd⟩ => by
      have ht := (hg x).hasDerivAt.tendsto_slope_zero
      have hne : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, (t⁻¹ • (g (x + t) - g x)) ≠ 0 :=
        ht.eventually_ne hxd
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨ε, hε, hball⟩ := hne
      refine ⟨ε, hε, Set.Subset.antisymm ?_ (fun y hy => by
        rw [Set.mem_singleton_iff.mp hy]; exact ⟨Metric.mem_ball_self hε, hx0, hxd⟩)⟩
      intro y ⟨hyb, hy0, _⟩
      by_contra hne_xy
      have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hne_xy
      have hdist : dist (y - x) 0 < ε := by
        simpa [Real.dist_eq] using (by simpa [Real.dist_eq] using hyb : |y - x| < ε)
      have h := hball hdist (by simpa using hsub_ne)
      rw [add_sub_cancel, hy0, hx0, sub_zero, smul_zero] at h
      exact h rfl
    choose ε hε huniq using fun x : S => hiso x.1 x.2
    have hdisj : Pairwise fun x y : S => Disjoint (Metric.ball x.1 (ε x / 2)) (Metric.ball y.1 (ε y / 2)) := by
      intro x y hxy
      rw [Set.disjoint_left]
      intro z hzx hzy
      have hdx : dist z x.1 < ε x / 2 := hzx
      have hdy : dist z y.1 < ε y / 2 := hzy
      have hdist : dist x.1 y.1 < ε x / 2 + ε y / 2 :=
        (dist_triangle_left x.1 y.1 z).trans_lt (by linarith)
      by_cases hle : ε y ≤ ε x
      · have hyin : y.1 ∈ Metric.ball x.1 (ε x) ∩ S := ⟨by rw [Metric.mem_ball, dist_comm]; linarith, y.2⟩
        rw [huniq x, Set.mem_singleton_iff] at hyin; exact hxy (Subtype.ext hyin.symm)
      · have hxin : x.1 ∈ Metric.ball y.1 (ε y) ∩ S := ⟨by rw [Metric.mem_ball]; linarith, x.2⟩
        rw [huniq y, Set.mem_singleton_iff] at hxin; exact hxy (Subtype.ext hxin)
    have hq : ∀ x : S, ∃ q : ℚ, (q : ℝ) ∈ Metric.ball x.1 (ε x / 2) := fun x => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x.1 - ε x / 2 < x.1 + ε x / 2 by linarith [hε x])
      refine ⟨q, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    choose q hqin using hq
    have hinj : Function.Injective q := fun x y hxy => by
      by_contra hne
      have h := Set.disjoint_left.mp (hdisj hne) (hqin x)
      rw [hxy] at h; exact h (hqin y)
    have : Countable S := Function.Injective.countable hinj
    exact Set.to_countable S
  exact hcount.measure_zero volume

private lemma volume_unit_level_bad_dir {U1 : ℂ → ℂ}
    (hU1 : ContDiff ℝ 1 U1) :
    volume {w : ℂ | ‖U1 w‖ ^ 2 = 1 ∧
      ((starRingEnd ℂ (U1 w) * fderiv ℝ U1 w 1).re ≠ 0 ∨
       (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w Complex.I).re ≠ 0)} = 0 := by
  let Sx : Set ℂ := {w : ℂ | ‖U1 w‖ ^ 2 = 1 ∧ (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w 1).re ≠ 0}
  let Sy : Set ℂ := {w : ℂ | ‖U1 w‖ ^ 2 = 1 ∧ (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w Complex.I).re ≠ 0}
  have hsub : {w : ℂ | ‖U1 w‖ ^ 2 = 1 ∧
      ((starRingEnd ℂ (U1 w) * fderiv ℝ U1 w 1).re ≠ 0 ∨
       (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w Complex.I).re ≠ 0)} ⊆ Sx ∪ Sy := fun w ⟨h1, h2⟩ =>
    h2.elim (fun hx => Or.inl ⟨h1, hx⟩) (fun hy => Or.inr ⟨h1, hy⟩)
  have hcd_re : Continuous (fun w : ℂ => (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w 1).re) :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp hU1.continuous).mul
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hU1.continuous_fderiv one_ne_zero)))
  have hcd_im : Continuous (fun w : ℂ => (starRingEnd ℂ (U1 w) * fderiv ℝ U1 w Complex.I).re) :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp hU1.continuous).mul
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hU1.continuous_fderiv one_ne_zero)))
  have hSx_meas : MeasurableSet Sx :=
    (isClosed_eq (hU1.continuous.norm.pow 2) continuous_const).measurableSet.inter
      (isOpen_ne_fun hcd_re continuous_const).measurableSet
  have hSy_meas : MeasurableSet Sy :=
    (isClosed_eq (hU1.continuous.norm.pow 2) continuous_const).measurableSet.inter
      (isOpen_ne_fun hcd_im continuous_const).measurableSet
  have hU_d : Differentiable ℝ U1 := hU1.differentiable one_ne_zero
  have hSy0 : volume Sy = 0 := by
    let SyP : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' Sy
    have hSyP_meas : MeasurableSet SyP := Complex.measurableEquivRealProd.symm.measurable hSy_meas
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hpre : Complex.measurableEquivRealProd ⁻¹' SyP = Sy := by
      ext w; simp [SyP]
    rw [← hpre, hmp.measure_preimage hSyP_meas.nullMeasurableSet,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply hSyP_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hSyP_meas)).mpr (Eventually.of_forall fun x => ?_)
    let g : ℝ → ℝ := fun y => ‖U1 ⟨x, y⟩‖ ^ 2 - 1
    have hgd : ∀ y : ℝ, HasDerivAt g (2 * (starRingEnd ℂ (U1 ⟨x, y⟩) * fderiv ℝ U1 ⟨x, y⟩ Complex.I).re) y := fun y => by
      have hl : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) Complex.I y := by
        have he : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I :=
          funext fun t => Complex.ext (by simp) (by simp)
        rw [he]; simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      have hU_y : HasDerivAt (fun t : ℝ => U1 ⟨x, t⟩) (fderiv ℝ U1 ⟨x, y⟩ Complex.I) y :=
        (hU_d ⟨x, y⟩).hasFDerivAt.comp_hasDerivAt y hl
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hU_y
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hU_y
      have heq : g = fun t => (U1 ⟨x, t⟩).re ^ 2 + (U1 ⟨x, t⟩).im ^ 2 - 1 :=
        funext fun t => by dsimp [g]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact (((hre.pow 2).add (him.pow 2)).sub_const 1).congr_deriv (by
        simp [Complex.mul_re]; ring)
    exact measure_mono_null (fun y hy => by
      obtain ⟨hw1, hw2⟩ := hy
      exact ⟨sub_eq_zero.mpr hw1, by rw [(hgd y).deriv]; exact mul_ne_zero two_ne_zero hw2⟩)
      (volume_zero_and_deriv_ne_zero_real (fun y => (hgd y).differentiableAt))
  have hSx0 : volume Sx = 0 := by
    let SxP : Set (ℝ × ℝ) := Complex.measurableEquivRealProd.symm ⁻¹' Sx
    have hSxP_meas : MeasurableSet SxP := Complex.measurableEquivRealProd.symm.measurable hSx_meas
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hpre : Complex.measurableEquivRealProd ⁻¹' SxP = Sx := by
      ext w; simp [SxP]
    rw [← hpre, hmp.measure_preimage hSxP_meas.nullMeasurableSet,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply_symm hSxP_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hSxP_meas)).mpr (Eventually.of_forall fun y => ?_)
    let g : ℝ → ℝ := fun x => ‖U1 ⟨x, y⟩‖ ^ 2 - 1
    have hgd : ∀ x : ℝ, HasDerivAt g (2 * (starRingEnd ℂ (U1 ⟨x, y⟩) * fderiv ℝ U1 ⟨x, y⟩ 1).re) x := fun x => by
      have hl : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) (1 : ℂ) x := by
        have he : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I :=
          funext fun t => Complex.ext (by simp) (by simp)
        rw [he]; exact (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
      have hU_x : HasDerivAt (fun t : ℝ => U1 ⟨t, y⟩) (fderiv ℝ U1 ⟨x, y⟩ 1) x :=
        (hU_d ⟨x, y⟩).hasFDerivAt.comp_hasDerivAt x hl
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hU_x
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hU_x
      have heq : g = fun t => (U1 ⟨t, y⟩).re ^ 2 + (U1 ⟨t, y⟩).im ^ 2 - 1 :=
        funext fun t => by dsimp [g]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact (((hre.pow 2).add (him.pow 2)).sub_const 1).congr_deriv (by
        simp [Complex.mul_re]; ring)
    exact measure_mono_null (fun x hx => by
      obtain ⟨hw1, hw2⟩ := hx
      exact ⟨sub_eq_zero.mpr hw1, by rw [(hgd x).deriv]; exact mul_ne_zero two_ne_zero hw2⟩)
      (volume_zero_and_deriv_ne_zero_real (fun x => (hgd x).differentiableAt))
  exact measure_mono_null hsub (measure_union_null hSx0 hSy0)

/-- On any circle `C_R` where `0 < t₀ < ‖U.1 z‖`,
    let `ψ(θ) = U.1(R e^{iθ}) / ‖U.1(R e^{iθ})‖`. Then:
    `∫_{B_R} degreeDensity U = (1 / 2π) * ∫_0^{2π} ((1 - ‖trunc U‖^2) * R * A_τ + ‖trunc U‖^2 * Im(conj ψ * ∂_θ ψ)) dθ`. -/
lemma smooth_trunc_green_disc {U : Field} (hok : okS U)
    (_hne1 : ∃ z : ℂ, ‖U.1 z‖ ^ 2 ≠ 1) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hcirc : ∀ θ : ℝ, t₀ < ‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :
    (∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      degreeDensity U ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      let z := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let ψ := U.1 z / (‖U.1 z‖ : ℂ)
      let dψ := deriv (fun t : ℝ => U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
        (‖U.1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ
      let Aτ := -U.2.1 z * Real.sin θ + U.2.2 z * Real.cos θ
      (1 - ‖trunc U z‖ ^ 2) * (R * Aτ) + ‖trunc U z‖ ^ 2 * (starRingEnd ℂ ψ * dψ).im := by
  let pt : ℝ → ℝ → ℂ := fun r θ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  -- Helper: smooth field `U_δ = (truncS δ U, U.2.1, U.2.2)` satisfies the exact curl identity pointwise!
  have hcurl_smooth : ∀ (δ : ℝ) (hδ : 0 < δ) (z : ℂ),
      let Uδ : Field := (truncS δ U, U.2.1, U.2.2)
      let jx : ℂ → ℝ := fun w => (starRingEnd ℂ (Uδ.1 w) * covX Uδ w).im
      let jy : ℂ → ℝ := fun w => (starRingEnd ℂ (Uδ.1 w) * covY Uδ w).im
      dx (fun w => U.2.2 w + jy w) z - dy (fun w => U.2.1 w + jx w) z =
        magB U z * (1 - ‖Uδ.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX Uδ z) * covY Uδ z).im :=
    fun _ hδ z => curl_smooth_identity hok hδ z
  -- Smooth `δ` family converges by Dominated Convergence on both `B_R` and `C_R`!
  let jδ : ℝ → ℂ → ℝ × ℝ := fun δ w =>
    let Uδ : Field := (truncS δ U, U.2.1, U.2.2)
    ((starRingEnd ℂ (Uδ.1 w) * covX Uδ w).im, (starRingEnd ℂ (Uδ.1 w) * covY Uδ w).im)
  let seq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hseq_pos : ∀ m, 0 < seq m := fun m => by dsimp [seq]; positivity
  have hseq_tend : Tendsto seq atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- Exact Green identity for each `δ = seq m`
  have hgreen_m : ∀ m : ℕ,
      (∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (magB U (pt r θ) * (1 - ‖truncS (seq m) U (pt r θ)‖ ^ 2) +
          2 * (starRingEnd ℂ (covX (truncS (seq m) U, U.2.1, U.2.2) (pt r θ)) *
            covY (truncS (seq m) U, U.2.1, U.2.2) (pt r θ)).im)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        R * (-(U.2.1 (pt R θ) + (jδ (seq m) (pt R θ)).1) * Real.sin θ +
             (U.2.2 (pt R θ) + (jδ (seq m) (pt R θ)).2) * Real.cos θ) := by
    intro m
    let δ := seq m; have hδ := hseq_pos m
    let Uδ : Field := (truncS δ U, U.2.1, U.2.2)
    have hψ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) Uδ.1 := truncS_contDiffS hδ hok.1
    have hcx_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (covX Uδ) := by
      have heq : covX Uδ = fun w => fderiv ℝ Uδ.1 w 1 - Complex.I * (U.2.1 w : ℂ) * Uδ.1 w :=
        funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hψ_cd.differentiable smTop_ne_zero) w]
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hψ_cd.fderiv_right (m := WithTop.some (⊤ : WithTop ℕ)) smTop_add_one_le)).sub
        ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp hok.2.1)).mul hψ_cd)
    have hcy_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (covY Uδ) := by
      have heq : covY Uδ = fun w => fderiv ℝ Uδ.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * Uδ.1 w :=
        funext fun w => by unfold covY; rw [deriv_line_eq_fderiv (hψ_cd.differentiable smTop_ne_zero) w Complex.I]
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp (hψ_cd.fderiv_right (m := WithTop.some (⊤ : WithTop ℕ)) smTop_add_one_le)).sub
        ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp hok.2.2)).mul hψ_cd)
    have hP_cd : ContDiff ℝ 2 (fun w => U.2.1 w + (jδ δ w).1) :=
      (hok.2.1.add ((Complex.imCLM.contDiff.of_le le_top).comp (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hψ_cd).mul hcx_cd))).of_le two_le_smTop
    have hQ_cd : ContDiff ℝ 2 (fun w => U.2.2 w + (jδ δ w).2) :=
      (hok.2.2.add ((Complex.imCLM.contDiff.of_le le_top).comp (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hψ_cd).mul hcy_cd))).of_le two_le_smTop
    have hg := green_disc_polar hP_cd hQ_cd hR.le
    convert hg using 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    exact (hcurl_smooth δ hδ (pt r θ)).symm
  -- Uniform bound on `‖∂_d (truncS δ U) w‖ ≤ 2 * ‖∂_d U.1 w‖` for ALL `δ > 0, w ∈ ℂ`!
  have htruncS_deriv_eq : ∀ (δ : ℝ) (hδ : 0 < δ) (w d : ℂ),
      let u := ‖U.1 w‖ ^ 2
      let s := smoothMax1 δ u
      let dφ := fderiv ℝ U.1 w d
      let du := 2 * (starRingEnd ℂ (U.1 w) * dφ).re
      HasDerivAt (fun t : ℝ => truncS δ U (w + d * (t : ℂ)))
        (dφ / (Real.sqrt s : ℂ) - U.1 w * ((deriv (smoothMax1 δ) u * du / (2 * s * Real.sqrt s) : ℝ) : ℂ)) 0 :=
    fun δ hδ w d => truncS_deriv_eq hok δ hδ w d
  have htruncS_bd : ∀ (δ : ℝ) (hδ : 0 < δ) (w d : ℂ),
      ‖deriv (fun t : ℝ => truncS δ U (w + d * (t : ℂ))) 0‖ ≤ 2 * ‖fderiv ℝ U.1 w d‖ := by
    intro δ hδ w d
    rw [(htruncS_deriv_eq δ hδ w d).deriv]
    set u := ‖U.1 w‖ ^ 2
    set s := smoothMax1 δ u
    set dφ := fderiv ℝ U.1 w d
    set du := 2 * (starRingEnd ℂ (U.1 w) * dφ).re
    have hs1 : 1 ≤ s := smoothMax1_ge_one δ u
    have hsu : u ≤ s := smoothMax1_ge_u δ u
    have hsrt1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs1
    have hsd := smoothMax1_deriv_bounds hδ u
    have h1 : ‖dφ / (Real.sqrt s : ℂ)‖ ≤ ‖dφ‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_self (norm_nonneg _) hsrt1
    have hdu : |du| ≤ 2 * ‖U.1 w‖ * ‖dφ‖ := by
      dsimp only [du]; rw [abs_mul, abs_of_pos two_pos, mul_assoc]
      gcongr
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
    have h2 : ‖U.1 w * ((deriv (smoothMax1 δ) u * du / (2 * s * Real.sqrt s) : ℝ) : ℂ)‖ ≤ ‖dφ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg hsd.1, abs_of_pos (by positivity : 0 < 2 * s * Real.sqrt s)]
      calc ‖U.1 w‖ * (deriv (smoothMax1 δ) u * |du| / (2 * s * Real.sqrt s))
          ≤ ‖U.1 w‖ * (1 * (2 * ‖U.1 w‖ * ‖dφ‖) / (2 * s * Real.sqrt s)) := by gcongr; exact hsd.2
        _ = (u / s) * (‖dφ‖ / Real.sqrt s) := by dsimp [u]; field_simp [show s ≠ 0 by positivity, show Real.sqrt s ≠ 0 by positivity]
        _ ≤ 1 * ‖dφ‖ := by
            exact mul_le_mul (div_le_one_of_le₀ hsu (by linarith)) (div_le_self (norm_nonneg _) hsrt1)
              (by positivity) zero_le_one
        _ = ‖dφ‖ := one_mul _
    exact (norm_sub_le _ _).trans (by linarith)
  -- Pointwise convergence of `truncS (seq m) U w` and its derivatives for `‖U.1 w‖ ≠ 1`!
  have htruncS_tend : ∀ w : ℂ, Tendsto (fun m => truncS (seq m) U w) atTop (nhds (trunc U w)) := by
    intro w
    have hs_tend : Tendsto (fun m => smoothMax1 (seq m) (‖U.1 w‖ ^ 2)) atTop (nhds (max 1 (‖U.1 w‖ ^ 2))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hseq_tend.div_const 2))
      intro m
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (max_le (smoothMax1_ge_one _ _) (smoothMax1_ge_u _ _)))]
      exact smoothMax1_sub_max_le (hseq_pos m) _
    have hrt := (Real.continuous_sqrt.tendsto _).comp hs_tend
    have hpos_m : Real.sqrt (max 1 (‖U.1 w‖ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))).ne'
    have hlim := (tendsto_const_nhds (x := U.1 w)).div (Complex.continuous_ofReal.tendsto _ |>.comp hrt)
      (Complex.ofReal_ne_zero.mpr hpos_m)
    refine hlim.congr' (Eventually.of_forall fun _ => rfl) |>.trans_eq ?_
    unfold trunc; split_ifs with h
    · rw [max_eq_left (by nlinarith [norm_nonneg (U.1 w)]), Real.sqrt_one, Complex.ofReal_one, div_one]
    · rw [max_eq_right (by nlinarith [norm_nonneg (U.1 w)]), Real.sqrt_sq (norm_nonneg _)]
  have htruncS_d_tend : ∀ w d : ℂ, ‖U.1 w‖ ^ 2 ≠ 1 →
      Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + d * (t : ℂ))) 0) atTop
        (nhds (deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0)) := by
    intro w d hne
    set u := ‖U.1 w‖ ^ 2
    set dφ := fderiv ℝ U.1 w d
    set du := 2 * (starRingEnd ℂ (U.1 w) * dφ).re
    have hφt : HasDerivAt (fun t : ℝ => U.1 (w + d * (t : ℂ))) dφ 0 :=
      hasDerivAt_line (hok.1.differentiable smTop_ne_zero) w d
    have hsd_tend : Tendsto (fun m => deriv (smoothMax1 (seq m)) u) atTop (nhds (if u < 1 then (0 : ℝ) else 1)) := by
      have hd_eq : ∀ m, deriv (smoothMax1 (seq m)) u =
          (1 + (u - 1) / Real.sqrt ((u - 1) ^ 2 + (seq m) ^ 2)) / 2 := fun m => by
        unfold smoothMax1
        have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 u := (hasDerivAt_id u).sub_const 1
        have h2 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 + (seq m) ^ 2) (2 * (u - 1)) u := by
          simpa [pow_one] using (h1.pow 2).add_const ((seq m) ^ 2)
        have h3 := h2.sqrt (by positivity [hseq_pos m])
        exact (((h1.add h3).div_const 2).const_add 1).congr_deriv (by
          field_simp [show Real.sqrt ((u - 1) ^ 2 + (seq m) ^ 2) ≠ 0 by positivity [hseq_pos m]]) |>.deriv
      simp_rw [hd_eq]
      have hsq_t : Tendsto (fun m => Real.sqrt ((u - 1) ^ 2 + (seq m) ^ 2)) atTop (nhds |u - 1|) := by
        rw [← Real.sqrt_sq_eq_abs]
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp
          ((tendsto_const_nhds (x := (u - 1) ^ 2)).add (hseq_tend.pow 2))
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := u - 1)).div hsq_t (abs_ne_zero.mpr (sub_ne_zero.mpr hne)))).div_const 2
      split_ifs with hlt
      · rw [abs_of_neg (by linarith)] at hlim
        convert hlim using 1; field_simp [show u - 1 ≠ 0 by linarith]; ring
      · have hgt : 1 < u := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        rw [abs_of_pos (by linarith)] at hlim
        convert hlim using 1; field_simp [show u - 1 ≠ 0 by linarith]; ring
    have hs_tend : Tendsto (fun m => smoothMax1 (seq m) u) atTop (nhds (max 1 u)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hseq_tend.div_const 2))
      intro m
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (max_le (smoothMax1_ge_one _ _) (smoothMax1_ge_u _ _)))]
      exact smoothMax1_sub_max_le (hseq_pos m) _
    have hrt_t := (Real.continuous_sqrt.tendsto _).comp hs_tend
    have hlim_d := ((tendsto_const_nhds (x := dφ)).div (Complex.continuous_ofReal.tendsto _ |>.comp hrt_t)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))).ne')).sub
      ((tendsto_const_nhds (x := U.1 w)).mul (Complex.continuous_ofReal.tendsto _ |>.comp
        ((hsd_tend.mul_const du).div (((tendsto_const_nhds (x := (2 : ℝ))).mul hs_tend).mul hrt_t)
          (by positivity [Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left 1 u))]))))
    have hlim_eq : Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + d * (t : ℂ))) 0) atTop _ :=
      hlim_d.congr fun m => ((htruncS_deriv_eq (seq m) (hseq_pos m) w d).deriv).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖U.1 w‖ < 1 := by nlinarith [norm_nonneg (U.1 w)]
      have hev : ∀ᶠ t : ℝ in nhds 0, trunc U (w + d * (t : ℂ)) = U.1 (w + d * (t : ℂ)) := by
        have hct : Continuous (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖) :=
          continuous_norm.comp (hok.1.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        filter_upwards [(isOpen_lt hct continuous_const).mem_nhds (by simpa using hlt1)] with t ht
        unfold trunc; exact ite_eq_left ht.le
      have hderiv_tr : deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0 = dφ :=
        (hφt.congr_of_eventuallyEq hev).deriv
      rw [hderiv_tr]
      have htarget : dφ / (Real.sqrt (max 1 u) : ℂ) -
          U.1 w * (((if u < 1 then (0 : ℝ) else 1) * du / (2 * max 1 u * Real.sqrt (max 1 u)) : ℝ) : ℂ) = dφ := by
        rw [ite_eq_left hlt, max_eq_left hlt.le, Real.sqrt_one]; simp
      exact htarget ▸ hlim_eq
    · have hgt1 : 1 < ‖U.1 w‖ := by nlinarith [norm_nonneg (U.1 w)]
      have hev : ∀ᶠ t : ℝ in nhds 0, trunc U (w + d * (t : ℂ)) = U.1 (w + d * (t : ℂ)) / (‖U.1 (w + d * (t : ℂ))‖ : ℂ) := by
        have hct : Continuous (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖) :=
          continuous_norm.comp (hok.1.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        filter_upwards [(isOpen_lt continuous_const hct).mem_nhds (by simpa using hgt1)] with t ht
        unfold trunc; exact ite_eq_right (not_le_of_gt ht)
      have hnorm_t : HasDerivAt (fun t : ℝ => (‖U.1 (w + d * (t : ℂ))‖ : ℂ))
          ((du / (2 * Real.sqrt u) : ℝ) : ℂ) 0 := by
        have hp : 0 < ‖U.1 (w + d * ((0 : ℝ) : ℂ))‖ := by simpa using (show 0 < ‖U.1 w‖ by linarith)
        have hsr := hasDerivAt_norm_of_pos hφt hp
        refine (hsr.congr_deriv ?_).ofReal_comp
        simp only [Complex.ofReal_zero, mul_zero, add_zero, u, du, Real.sqrt_sq (norm_nonneg _)]; ring
      have hderiv_tr : deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0 =
          dφ / (‖U.1 w‖ : ℂ) - U.1 w * ((du / (2 * u * ‖U.1 w‖) : ℝ) : ℂ) := by
        have hd := (hφt.div hnorm_t (by simpa using Complex.ofReal_ne_zero.mpr (by linarith : ‖U.1 w‖ ≠ 0))).congr_of_eventuallyEq hev
        refine hd.deriv.trans ?_
        have hrtu : Real.sqrt u = ‖U.1 w‖ := Real.sqrt_sq (norm_nonneg _)
        have hne0 : (‖U.1 w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        simp only [Complex.ofReal_zero, mul_zero, add_zero]
        change (dφ * (‖U.1 w‖ : ℂ) - U.1 w * ((du / (2 * Real.sqrt u) : ℝ) : ℂ)) / (‖U.1 w‖ : ℂ) ^ 2 = _
        rw [hrtu]; dsimp only [u]; push_cast; field_simp [hne0]
      rw [hderiv_tr]
      have htarget : dφ / (Real.sqrt (max 1 u) : ℂ) -
          U.1 w * (((if u < 1 then (0 : ℝ) else 1) * du / (2 * max 1 u * Real.sqrt (max 1 u)) : ℝ) : ℂ) =
          dφ / (‖U.1 w‖ : ℂ) - U.1 w * ((du / (2 * u * ‖U.1 w‖) : ℝ) : ℂ) := by
        rw [ite_eq_right (not_lt_of_gt hgt), max_eq_right hgt.le, Real.sqrt_sq (norm_nonneg _), one_mul]
      exact htarget ▸ hlim_eq
  have htruncS_d_tend_flat : ∀ w d : ℂ, ‖U.1 w‖ ^ 2 = 1 →
      (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w d).re = 0 →
      Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + d * (t : ℂ))) 0) atTop
        (nhds (deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0)) := by
    intro w d hsq hre0
    set dφ := fderiv ℝ U.1 w d
    have hnorm1 : ‖U.1 w‖ = 1 := by nlinarith [norm_nonneg (U.1 w)]
    have hφt : HasDerivAt (fun t : ℝ => U.1 (w + d * (t : ℂ))) dφ 0 :=
      hasDerivAt_line (hok.1.differentiable smTop_ne_zero) w d
    have hnorm_t : HasDerivAt (fun t : ℝ => ‖U.1 (w + d * (t : ℂ))‖) 0 0 := by
      have hp : 0 < ‖U.1 (w + d * ((0 : ℝ) : ℂ))‖ := by simp [hnorm1]
      have hsr := hasDerivAt_norm_of_pos hφt hp
      exact hsr.congr_deriv (by simp [hre0])
    have hdiff_d : HasDerivAt (fun t : ℝ => trunc U (w + d * (t : ℂ)) - U.1 (w + d * (t : ℂ))) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hnorm_t).abs
      rw [abs_zero] at hsl
      refine squeeze_zero_norm ?_ hsl
      intro t
      simp only [zero_add, Complex.ofReal_zero, mul_zero, add_zero, smul_eq_mul]
      have htr0 : trunc U w = U.1 w := by unfold trunc; exact ite_eq_left hnorm1.le
      rw [htr0, sub_self, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_mul, abs_inv, hnorm1]
      gcongr
      unfold trunc
      split_ifs with h
      · rw [sub_self, norm_zero]; exact abs_nonneg _
      · have hgt : 1 < ‖U.1 (w + d * (t : ℂ))‖ := lt_of_not_ge h
        have hpos : 0 < ‖U.1 (w + d * (t : ℂ))‖ := lt_trans one_pos hgt
        have heq : U.1 (w + d * (t : ℂ)) / (‖U.1 (w + d * (t : ℂ))‖ : ℂ) - U.1 (w + d * (t : ℂ)) =
            ((‖U.1 (w + d * (t : ℂ))‖⁻¹ - 1 : ℝ) : ℂ) * U.1 (w + d * (t : ℂ)) := by
          push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by have := inv_lt_one_of_one_lt₀ hgt; linarith),
          abs_of_pos (by linarith)]
        field_simp [hpos.ne']; linarith
    have hderiv_tr : deriv (fun t : ℝ => trunc U (w + d * (t : ℂ))) 0 = dφ := by
      have hsum : HasDerivAt (fun t : ℝ => (trunc U (w + d * (t : ℂ)) - U.1 (w + d * (t : ℂ))) + U.1 (w + d * (t : ℂ))) (0 + dφ) 0 :=
        hdiff_d.add hφt
      simpa only [sub_add_cancel, zero_add] using hsum.deriv
    rw [hderiv_tr]
    have hs_tend : Tendsto (fun m => smoothMax1 (seq m) (1 : ℝ)) atTop (nhds 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hseq_tend.div_const 2))
      intro m
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (smoothMax1_ge_one _ _))]
      simpa using smoothMax1_sub_max_le (hseq_pos m) 1
    have hrt_t := (Real.continuous_sqrt.tendsto _).comp hs_tend
    rw [Real.sqrt_one] at hrt_t
    have hlim_d : Tendsto (fun m => dφ / (Real.sqrt (smoothMax1 (seq m) 1) : ℂ)) atTop (nhds dφ) := by
      have h1 := (tendsto_const_nhds (x := dφ)).div
        ((Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hrt_t)
        (Complex.ofReal_ne_zero.mpr one_ne_zero)
      rw [Complex.ofReal_one, div_one] at h1
      exact h1
    exact hlim_d.congr fun m => by
      have hd := (htruncS_deriv_eq (seq m) (hseq_pos m) w d).deriv.symm
      rw [hsq, hre0] at hd
      simpa only [mul_zero, zero_div, Complex.ofReal_zero, sub_zero] using hd
  -- Take limit `m → ∞` on LHS (2D DCT using `volume_unit_level_bad_dir`!) and RHS (1D DCT everywhere!)
  have hZ0 : volume {w : ℂ | ‖U.1 w‖ ^ 2 = 1 ∧
      ((starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w 1).re ≠ 0 ∨
       (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w Complex.I).re ≠ 0)} = 0 :=
    volume_unit_level_bad_dir (hok.1.of_le one_le_smTop)
  -- Rewrite both LHS integrals on `Metric.closedBall 0 R` via `polar_integral_eq` and run DCT!
  have hball_bd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      ‖U.1 w‖ ≤ M0 ∧ ‖fderiv ℝ U.1 w 1‖ ≤ M0 ∧ ‖fderiv ℝ U.1 w Complex.I‖ ≤ M0 ∧
      |U.2.1 w| ≤ M0 ∧ |U.2.2 w| ≤ M0 ∧ |magB U w| ≤ M0 := by
    have hc_B : Continuous (magB U) := magB_continuous hok
    have hK := isCompact_closedBall (0 : ℂ) R
    obtain ⟨b1, hb1⟩ := hK.exists_bound_of_continuousOn hok.1.continuous.continuousOn
    obtain ⟨b2, hb2⟩ := hK.exists_bound_of_continuousOn
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).continuousOn
    obtain ⟨b3, hb3⟩ := hK.exists_bound_of_continuousOn
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).continuousOn
    obtain ⟨b4, hb4⟩ := hK.exists_bound_of_continuousOn hok.2.1.continuous.continuousOn
    obtain ⟨b5, hb5⟩ := hK.exists_bound_of_continuousOn hok.2.2.continuous.continuousOn
    obtain ⟨b6, hb6⟩ := hK.exists_bound_of_continuousOn hc_B.continuousOn
    let M0 : ℝ := max (max (max b1 b2) (max b3 b4)) (max (max b5 b6) 0)
    refine ⟨M0, le_trans (le_max_right _ _) (le_max_right _ _), fun w hw => ?_⟩
    have h1 := hb1 w hw; have h2 := hb2 w hw; have h3 := hb3 w hw
    have h4 := hb4 w hw; have h5 := hb5 w hw; have h6 := hb6 w hw
    rw [Real.norm_eq_abs] at h4 h5 h6
    refine ⟨h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
            h2.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
            h3.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))),
            h4.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))),
            h5.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))),
            h6.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))⟩
  obtain ⟨M0, hM0, hbd⟩ := hball_bd
  have hLHS_tend : Tendsto (fun m => ∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (magB U (pt r θ) * (1 - ‖truncS (seq m) U (pt r θ)‖ ^ 2) +
          2 * (starRingEnd ℂ (covX (truncS (seq m) U, U.2.1, U.2.2) (pt r θ)) *
            covY (truncS (seq m) U, U.2.1, U.2.2) (pt r θ)).im)) atTop
      (nhds (∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi) * degreeDensity U (pt r θ))) := by
    let F_m : ℕ → ℂ → ℝ := fun m w =>
      (Metric.ball (0 : ℂ) R).indicator (fun w =>
        magB U w * (1 - ‖truncS (seq m) U w‖ ^ 2) +
          2 * (starRingEnd ℂ (covX (truncS (seq m) U, U.2.1, U.2.2) w) *
            covY (truncS (seq m) U, U.2.1, U.2.2) w).im) w
    let F_lim : ℂ → ℝ := (Metric.ball (0 : ℂ) R).indicator (fun w => (2 * Real.pi) * degreeDensity U w)
    have hcov_bd : ∀ m w, w ∈ Metric.closedBall (0 : ℂ) R →
        ‖covX (truncS (seq m) U, U.2.1, U.2.2) w‖ ≤ 3 * M0 ∧
        ‖covY (truncS (seq m) U, U.2.1, U.2.2) w‖ ≤ 3 * M0 := by
      intro m w hw
      obtain ⟨_, h2, h3, h4, h5, _⟩ := hbd w hw
      have ht1 : ‖truncS (seq m) U w‖ ≤ 1 := truncS_norm_le_one _ _ _
      constructor
      · unfold covX
        have hd1 := htruncS_bd (seq m) (hseq_pos m) w 1
        simp only [one_mul] at hd1
        have hsub := norm_sub_le (deriv (fun t : ℝ => truncS (seq m) U (w + (t : ℂ))) 0)
          (Complex.I * (U.2.1 w : ℂ) * truncS (seq m) U w)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hsub
        have hm1 : |U.2.1 w| * ‖truncS (seq m) U w‖ ≤ M0 * 1 :=
          mul_le_mul h4 ht1 (norm_nonneg _) hM0
        linarith
      · unfold covY
        have hd2 := htruncS_bd (seq m) (hseq_pos m) w Complex.I
        have hsub := norm_sub_le (deriv (fun t : ℝ => truncS (seq m) U (w + Complex.I * (t : ℂ))) 0)
          (Complex.I * (U.2.2 w : ℂ) * truncS (seq m) U w)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hsub
        have hm2 : |U.2.2 w| * ‖truncS (seq m) U w‖ ≤ M0 * 1 :=
          mul_le_mul h5 ht1 (norm_nonneg _) hM0
        linarith
    let Cbd : ℝ := M0 + 18 * M0 ^ 2
    have hFm_bd : ∀ m w, ‖F_m m w‖ ≤ (Metric.ball (0 : ℂ) R).indicator (fun _ => Cbd) w := by
      intro m w
      by_cases hw : w ∈ Metric.ball (0 : ℂ) R
      · simp only [F_m, Set.indicator_of_mem hw]
        have hwc := Metric.ball_subset_closedBall hw
        obtain ⟨_, _, _, _, _, h6⟩ := hbd w hwc
        obtain ⟨hcx, hcy⟩ := hcov_bd m w hwc
        have ht1 : 0 ≤ 1 - ‖truncS (seq m) U w‖ ^ 2 ∧ 1 - ‖truncS (seq m) U w‖ ^ 2 ≤ 1 := by
          have := truncS_norm_le_one (seq m) U w; exact ⟨by nlinarith [norm_nonneg (truncS (seq m) U w)], by nlinarith [norm_nonneg (truncS (seq m) U w)]⟩
        have ht_a : |magB U w * (1 - ‖truncS (seq m) U w‖ ^ 2)| ≤ M0 := by
          rw [abs_mul, abs_of_nonneg ht1.1]; nlinarith
        have ht_b : |2 * (starRingEnd ℂ (covX (truncS (seq m) U, U.2.1, U.2.2) w) *
            covY (truncS (seq m) U, U.2.1, U.2.2) w).im| ≤ 18 * M0 ^ 2 := by
          rw [abs_mul, abs_of_pos two_pos]
          have h1 : |(starRingEnd ℂ (covX (truncS (seq m) U, U.2.1, U.2.2) w) *
              covY (truncS (seq m) U, U.2.1, U.2.2) w).im| ≤
              ‖covX (truncS (seq m) U, U.2.1, U.2.2) w‖ * ‖covY (truncS (seq m) U, U.2.1, U.2.2) w‖ :=
            (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
          have h2 : ‖covX (truncS (seq m) U, U.2.1, U.2.2) w‖ * ‖covY (truncS (seq m) U, U.2.1, U.2.2) w‖ ≤
              (3 * M0) * (3 * M0) := mul_le_mul hcx hcy (norm_nonneg _) (by positivity)
          linarith
        rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add ht_a ht_b)
      · simp [F_m, Set.indicator_of_notMem hw]
    have hFm_meas : ∀ m, AEStronglyMeasurable (F_m m) volume := by
      intro m
      have hψ_cd := truncS_contDiffS (hseq_pos m) hok.1
      have hcx_c : Continuous (covX (truncS (seq m) U, U.2.1, U.2.2)) := by
        have heq : covX (truncS (seq m) U, U.2.1, U.2.2) = fun w =>
            fderiv ℝ (truncS (seq m) U) w 1 - Complex.I * (U.2.1 w : ℂ) * truncS (seq m) U w :=
          funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hψ_cd.differentiable smTop_ne_zero) w]
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hψ_cd.continuous_fderiv smTop_ne_zero)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.1.continuous)).mul hψ_cd.continuous)
      have hcy_c : Continuous (covY (truncS (seq m) U, U.2.1, U.2.2)) := by
        have heq : covY (truncS (seq m) U, U.2.1, U.2.2) = fun w =>
            fderiv ℝ (truncS (seq m) U) w Complex.I - Complex.I * (U.2.2 w : ℂ) * truncS (seq m) U w :=
          funext fun w => by unfold covY; rw [deriv_line_eq_fderiv (hψ_cd.differentiable smTop_ne_zero) w Complex.I]
        rw [heq]
        exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hψ_cd.continuous_fderiv smTop_ne_zero)).sub
          ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.2.continuous)).mul hψ_cd.continuous)
      have hB_c : Continuous (magB U) := magB_continuous hok
      have hc : Continuous (fun w => magB U w * (1 - ‖truncS (seq m) U w‖ ^ 2) +
          2 * (starRingEnd ℂ (covX (truncS (seq m) U, U.2.1, U.2.2) w) *
            covY (truncS (seq m) U, U.2.1, U.2.2) w).im) :=
        (hB_c.mul (continuous_const.sub ((continuous_norm.comp hψ_cd.continuous).pow 2))).add
          (continuous_const.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hcx_c).mul hcy_c)))
      exact (hc.measurable.indicator measurableSet_ball).aestronglyMeasurable
    have hFm_ae : ∀ᵐ w : ℂ, Tendsto (fun m => F_m m w) atTop (nhds (F_lim w)) := by
      have hgood_ae : ∀ᵐ w : ℂ, ‖U.1 w‖ ^ 2 ≠ 1 ∨
          ((starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w 1).re = 0 ∧
           (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w Complex.I).re = 0) := by
        have h : ∀ᵐ w : ℂ, ¬(‖U.1 w‖ ^ 2 = 1 ∧
            ((starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w 1).re ≠ 0 ∨
             (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w Complex.I).re ≠ 0)) := by
          rw [ae_iff]; exact measure_mono_null (fun w hw => not_not.mp hw) hZ0
        filter_upwards [h] with w hw
        by_cases h1 : ‖U.1 w‖ ^ 2 = 1
        · right; by_contra hbad; push Not at hbad
          apply hw
          refine ⟨h1, ?_⟩
          by_cases hx : (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w 1).re = 0
          · exact Or.inr (hbad hx)
          · exact Or.inl hx
        · exact Or.inl h1
      filter_upwards [hgood_ae] with w hgood
      by_cases hw : w ∈ Metric.ball (0 : ℂ) R
      · simp only [F_m, F_lim, Set.indicator_of_mem hw]
        have hdd_s : (2 * Real.pi) * degreeDensity U w =
            magB U w * (1 - ‖trunc U w‖ ^ 2) + 2 * (starRingEnd ℂ (dxT U w) * dyT U w).im := by
          unfold degreeDensity; field_simp [Real.pi_pos.ne']
        rw [hdd_s]
        have htr_t := htruncS_tend w
        have hdx_lim : Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + (t : ℂ))) 0) atTop
            (nhds (deriv (fun t : ℝ => trunc U (w + (t : ℂ))) 0)) := by
          by_cases h1 : ‖U.1 w‖ ^ 2 = 1
          · have hre1 : (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w 1).re = 0 :=
              (hgood.resolve_left (not_not.mpr h1)).1
            simpa only [one_mul] using htruncS_d_tend_flat w 1 h1 hre1
          · simpa only [one_mul] using htruncS_d_tend w 1 h1
        have hdy_lim : Tendsto (fun m => deriv (fun t : ℝ => truncS (seq m) U (w + Complex.I * (t : ℂ))) 0) atTop
            (nhds (deriv (fun t : ℝ => trunc U (w + Complex.I * (t : ℂ))) 0)) := by
          by_cases h1 : ‖U.1 w‖ ^ 2 = 1
          · have hre2 : (starRingEnd ℂ (U.1 w) * fderiv ℝ U.1 w Complex.I).re = 0 :=
              (hgood.resolve_left (not_not.mpr h1)).2
            exact htruncS_d_tend_flat w Complex.I h1 hre2
          · exact htruncS_d_tend w Complex.I h1
        have hcx_t : Tendsto (fun m => covX (truncS (seq m) U, U.2.1, U.2.2) w) atTop (nhds (dxT U w)) :=
          hdx_lim.sub ((tendsto_const_nhds (x := Complex.I * (U.2.1 w : ℂ))).mul htr_t)
        have hcy_t : Tendsto (fun m => covY (truncS (seq m) U, U.2.1, U.2.2) w) atTop (nhds (dyT U w)) :=
          hdy_lim.sub ((tendsto_const_nhds (x := Complex.I * (U.2.2 w : ℂ))).mul htr_t)
        exact ((tendsto_const_nhds (x := magB U w)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (htr_t.norm.pow 2))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (Complex.continuous_im.tendsto _ |>.comp
            (((Complex.continuous_conj.tendsto _).comp hcx_t).mul hcy_t)))
      · simp [F_m, F_lim, Set.indicator_of_notMem hw]
    have hbd_int : Integrable ((Metric.ball (0 : ℂ) R).indicator (fun _ => Cbd)) volume :=
      (integrableOn_const (hs := by
        rw [Complex.volume_ball]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)).integrable_indicator measurableSet_ball
    have hdct := tendsto_integral_of_dominated_convergence _ hFm_meas hbd_int
      (fun m => Eventually.of_forall (hFm_bd m)) hFm_ae
    have hpol_m : ∀ m, (∫ w : ℂ, F_m m w) = ∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (magB U (pt r θ) * (1 - ‖truncS (seq m) U (pt r θ)‖ ^ 2) +
          2 * (starRingEnd ℂ (covX (truncS (seq m) U, U.2.1, U.2.2) (pt r θ)) *
            covY (truncS (seq m) U, U.2.1, U.2.2) (pt r θ)).im) := by
      intro m
      have hi : Integrable (F_m m) := hbd_int.mono' (hFm_meas m) (Eventually.of_forall (hFm_bd m))
      rw [polar_integral_eq hi]
      have hsplit : (∫ r in Ioi (0 : ℝ), r * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_m m (pt r θ)) =
          ∫ r in Ioo (0 : ℝ) R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_m m (pt r θ) := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
        congr 1; funext r
        by_cases h1 : r ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h1]
          by_cases h2 : r ∈ Ioo (0 : ℝ) R
          · rw [Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem h2]
            have hge : R ≤ r := by
              simp only [mem_Ioo, mem_Ioi, not_and, not_lt] at h1 h2; exact h2 h1
            have hz : ∀ θ : ℝ, F_m m (pt r θ) = 0 := fun θ => by
              dsimp only [F_m]
              apply Set.indicator_of_notMem
              rw [Metric.mem_ball, dist_zero_right, show ‖pt r θ‖ = r by
                simp [pt, Complex.norm_real, Real.norm_of_nonneg h1.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]]
              linarith
            simp [hz]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun (h : r ∈ Ioo (0 : ℝ) R) => h1 h.1)]
      rw [hsplit, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
      refine intervalIntegral.integral_congr_ae ?_
      have hneR : ∀ᵐ r : ℝ, r ≠ R := by
        rw [ae_iff]; simp
      filter_upwards [hneR] with r hne hr
      rw [uIoc_of_le hR.le] at hr
      have hlt : r < R := lt_of_le_of_ne hr.2 hne
      congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      have hm : pt r θ ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, show ‖pt r θ‖ = r by
          simp [pt, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]]
        exact hlt
      dsimp only [F_m]; rw [Set.indicator_of_mem hm]
    have hpol_lim : (∫ w : ℂ, F_lim w) = ∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi) * degreeDensity U (pt r θ) := by
      have hi : Integrable F_lim := hbd_int.mono'
        (aestronglyMeasurable_of_tendsto_ae atTop hFm_meas hFm_ae)
        (by filter_upwards [hFm_ae] with w hw; exact le_of_tendsto (hw.norm) (Eventually.of_forall fun m => hFm_bd m w))
      rw [polar_integral_eq hi]
      have hsplit : (∫ r in Ioi (0 : ℝ), r * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_lim (pt r θ)) =
          ∫ r in Ioc (0 : ℝ) R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_lim (pt r θ) := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
        congr 1; funext r
        by_cases h1 : r ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h1]
          by_cases h2 : r ∈ Ioc (0 : ℝ) R
          · rw [Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem h2]
            have hgt : R < r := by
              simp only [mem_Ioc, mem_Ioi, not_and, not_le] at h1 h2; exact h2 h1
            have hz : ∀ θ : ℝ, F_lim (pt r θ) = 0 := fun θ => by
              dsimp only [F_lim]
              apply Set.indicator_of_notMem
              rw [Metric.mem_ball, dist_zero_right, show ‖pt r θ‖ = r by
                simp [pt, Complex.norm_real, Real.norm_of_nonneg h1.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]]
              linarith
            simp [hz]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun (h : r ∈ Ioc (0 : ℝ) R) => h1 h.1)]
      rw [hsplit, ← intervalIntegral.integral_of_le hR.le]
      refine intervalIntegral.integral_congr_ae ?_
      have hneR : ∀ᵐ r : ℝ, r ≠ R := by
        rw [ae_iff]; simp
      filter_upwards [hneR] with r hne hr
      rw [uIoc_of_le hR.le] at hr
      have hlt : r < R := lt_of_le_of_ne hr.2 hne
      congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      have hm : pt r θ ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, show ‖pt r θ‖ = r by
          simp [pt, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]]
        exact hlt
      dsimp only [F_lim]; rw [Set.indicator_of_mem hm]
    simpa [hpol_m, hpol_lim] using hdct
  -- Limit on RHS: `Im(conj ψ_δ ∂_τ ψ_δ) = (|φ|^2 / s_δ(|φ|^2)) * Im(conj ψ̂ ∂_τ ψ̂)` pointwise everywhere!
  have hRHS_tend : Tendsto (fun m => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        R * (-(U.2.1 (pt R θ) + (jδ (seq m) (pt R θ)).1) * Real.sin θ +
             (U.2.2 (pt R θ) + (jδ (seq m) (pt R θ)).2) * Real.cos θ)) atTop
      (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi),
        let z := pt R θ
        let ψ := U.1 z / (‖U.1 z‖ : ℂ)
        let dψ := deriv (fun t : ℝ => U.1 (pt R t) / (‖U.1 (pt R t)‖ : ℂ)) θ
        let Aτ := -U.2.1 z * Real.sin θ + U.2.2 z * Real.cos θ
        (1 - ‖trunc U z‖ ^ 2) * (R * Aτ) + ‖trunc U z‖ ^ 2 * (starRingEnd ℂ ψ * dψ).im)) := by
    have hpt_eq : ∀ m θ,
        R * (-(U.2.1 (pt R θ) + (jδ (seq m) (pt R θ)).1) * Real.sin θ +
             (U.2.2 (pt R θ) + (jδ (seq m) (pt R θ)).2) * Real.cos θ) =
        let z := pt R θ
        let ψ := U.1 z / (‖U.1 z‖ : ℂ)
        let dψ := deriv (fun t : ℝ => U.1 (pt R t) / (‖U.1 (pt R t)‖ : ℂ)) θ
        let Aτ := -U.2.1 z * Real.sin θ + U.2.2 z * Real.cos θ
        (1 - ‖truncS (seq m) U z‖ ^ 2) * (R * Aτ) + ‖truncS (seq m) U z‖ ^ 2 * (starRingEnd ℂ ψ * dψ).im :=
      fun m θ => smooth_rhs_pt_eq hok (hseq_pos m) (lt_trans ht₀ (hcirc θ))
    simp_rw [hpt_eq]
    have hψ_cont := circle_phase_deriv_continuous hok ht₀ hcirc
    have hA_cont : Continuous (fun θ : ℝ => R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ)) := by
      have hpr : Continuous (fun t : ℝ => pt R t) := by fun_prop
      exact continuous_const.mul (((hok.2.1.continuous.comp hpr).neg.mul Real.continuous_sin).add
        ((hok.2.2.continuous.comp hpr).mul Real.continuous_cos))
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      (hA_cont.norm.add hψ_cont.norm).continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => max B 0) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun m => ?_
      have htc : Continuous (fun θ : ℝ => ‖truncS (seq m) U (pt R θ)‖ ^ 2) :=
        (continuous_norm.comp ((truncS_contDiffS (hseq_pos m) hok.1).continuous.comp (by fun_prop))).pow 2
      exact (((continuous_const.sub htc).mul hA_cont).add (htc.mul hψ_cont)).aestronglyMeasurable
    · refine Eventually.of_forall fun m => ae_of_all _ fun θ hθ => ?_
      have hθ' : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith [Real.pi_pos])] at hθ)
      have ht1 := truncS_norm_le_one (seq m) U (pt R θ)
      have h01 : 0 ≤ ‖truncS (seq m) U (pt R θ)‖ ^ 2 ∧ ‖truncS (seq m) U (pt R θ)‖ ^ 2 ≤ 1 :=
        ⟨sq_nonneg _, by nlinarith [norm_nonneg (truncS (seq m) U (pt R θ))]⟩
      have hle := hB θ hθ'
      have hle' : ‖R * (-U.2.1 (pt R θ) * Real.sin θ + U.2.2 (pt R θ) * Real.cos θ)‖ +
          ‖(starRingEnd ℂ (U.1 (pt R θ) / (‖U.1 (pt R θ)‖ : ℂ)) *
            deriv (fun t : ℝ => U.1 (pt R t) / (‖U.1 (pt R t)‖ : ℂ)) θ).im‖ ≤ B := by
        dsimp only [Pi.add_apply] at hle
        rwa [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hle
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (1 - _), norm_mul (‖truncS (seq m) U (pt R θ)‖ ^ 2),
        Real.norm_of_nonneg (sub_nonneg.mpr h01.2), Real.norm_of_nonneg h01.1]
      exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 h01.1))
        (mul_le_of_le_one_left (norm_nonneg _) h01.2)).trans (hle'.trans (le_max_left B 0))
    · refine ae_of_all _ fun θ _ => ?_
      have htr := (htruncS_tend (pt R θ)).norm.pow 2
      exact (((tendsto_const_nhds (x := (1 : ℝ))).sub htr).mul_const _).add (htr.mul_const _)
  have heq_lim := tendsto_nhds_unique (hLHS_tend.congr fun m => hgreen_m m) hRHS_tend
  have hL : (∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) * degreeDensity U (pt r θ)) =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), degreeDensity U (pt r θ) := by
    calc (∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) * degreeDensity U (pt r θ))
        = ∫ r in (0 : ℝ)..R, (2 * Real.pi) * (r * ∫ θ in (0 : ℝ)..(2 * Real.pi), degreeDensity U (pt r θ)) :=
          intervalIntegral.integral_congr fun r _ => by rw [intervalIntegral.integral_const_mul]; ring
      _ = (2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), degreeDensity U (pt r θ) :=
          intervalIntegral.integral_const_mul _ _
  rw [hL] at heq_lim
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [one_div]; exact (eq_inv_mul_iff_mul_eq₀ h2pi).mpr heq_lim

end GeoSmoothTypeOne
