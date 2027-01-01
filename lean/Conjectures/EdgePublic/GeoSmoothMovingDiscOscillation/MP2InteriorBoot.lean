import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Interior

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

private lemma dx_add_ {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dx (fun w => f w + g w) z = dx f z + dx g z := by
  dsimp [dx]; exact (((hasDerivAt_x_comp (hf z)).congr_deriv (dx_eq_fderiv (hf z)).symm).add
    ((hasDerivAt_x_comp (hg z)).congr_deriv (dx_eq_fderiv (hg z)).symm)).deriv

private lemma dy_add_ {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dy (fun w => f w + g w) z = dy f z + dy g z := by
  dsimp [dy]; exact (((hasDerivAt_y_comp (hf z)).congr_deriv (dy_eq_fderiv (hf z)).symm).add
    ((hasDerivAt_y_comp (hg z)).congr_deriv (dy_eq_fderiv (hg z)).symm)).deriv

private lemma dx_sub_ {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dx (fun w => f w - g w) z = dx f z - dx g z := by
  dsimp [dx]; exact (((hasDerivAt_x_comp (hf z)).congr_deriv (dx_eq_fderiv (hf z)).symm).sub
    ((hasDerivAt_x_comp (hg z)).congr_deriv (dx_eq_fderiv (hg z)).symm)).deriv

private lemma dy_sub_ {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dy (fun w => f w - g w) z = dy f z - dy g z := by
  dsimp [dy]; exact (((hasDerivAt_y_comp (hf z)).congr_deriv (dy_eq_fderiv (hf z)).symm).sub
    ((hasDerivAt_y_comp (hg z)).congr_deriv (dy_eq_fderiv (hg z)).symm)).deriv

private lemma dx_cmul_ (c : ℝ) {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    dx (fun w => c * f w) z = c * dx f z := by
  dsimp [dx]; exact (((hasDerivAt_x_comp (hf z)).congr_deriv (dx_eq_fderiv (hf z)).symm).const_mul c).deriv

private lemma dy_cmul_ (c : ℝ) {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    dy (fun w => c * f w) z = c * dy f z := by
  dsimp [dy]; exact (((hasDerivAt_y_comp (hf z)).congr_deriv (dy_eq_fderiv (hf z)).symm).const_mul c).deriv

private lemma dx_sq_ {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    dx (fun w => f w ^ 2) z = 2 * f z * dx f z := by
  dsimp [dx]; exact ((((hasDerivAt_x_comp (hf z)).congr_deriv (dx_eq_fderiv (hf z)).symm).pow 2).congr_deriv (by
    change ((2 : ℕ) : ℝ) * f (z + ((0 : ℝ) : ℂ)) ^ 1 * dx f z = 2 * f z * dx f z; simp)).deriv

private lemma dy_sq_ {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    dy (fun w => f w ^ 2) z = 2 * f z * dy f z := by
  dsimp [dy]; exact ((((hasDerivAt_y_comp (hf z)).congr_deriv (dy_eq_fderiv (hf z)).symm).pow 2).congr_deriv (by
    change ((2 : ℕ) : ℝ) * f (z + Complex.I * ((0 : ℝ) : ℂ)) ^ 1 * dy f z = 2 * f z * dy f z; simp)).deriv

private lemma iterInt_eq_setInt_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ s in a..b, ∫ t in c..d, f ⟨s, t⟩ =
      ∫ w in {w : ℂ | w.re ∈ Set.Icc a b ∧ w.im ∈ Set.Icc c d}, f w := by
  let R : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  have h1 : ∫ s in a..b, ∫ t in c..d, f ⟨s, t⟩ = ∫ p in R, f ⟨p.1, p.2⟩ := by
    rw [intervalIntegral.integral_of_le hab]
    have hrew : ∀ s : ℝ, ∫ t in c..d, f ⟨s, t⟩ = ∫ t in Set.Icc c d, f ⟨s, t⟩ := fun s => by
      rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
    simp_rw [hrew]
    rw [← integral_Icc_eq_integral_Ioc]
    have hfc : Continuous (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) :=
      hf.comp (Complex.equivRealProdCLM.symm.continuous)
    have hInt : IntegrableOn (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) R (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hfc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) hInt]
  rw [h1]
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) ⁻¹' R = {w : ℂ | w.re ∈ Set.Icc a b ∧ w.im ∈ Set.Icc c d} := by
    ext w; dsimp [R]; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      Complex.measurableEquivRealProd_apply]
  have h2 := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) R
  rw [hpre] at h2
  have heq_f : (fun x : ℂ => f ⟨(Complex.measurableEquivRealProd x).1, (Complex.measurableEquivRealProd x).2⟩) = f :=
    funext fun x => congrArg f (by apply Complex.ext <;> simp)
  rw [heq_f] at h2
  exact h2.symm

private lemma complex_rect_L4_le {r R : ℝ} (hr : 1 / 2 ≤ r) (hR_pos : 0 ≤ R) (hR : r ^ 2 + r ^ 2 ≤ R ^ 2)
    {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) :
    ∫ w in {w : ℂ | w.re ∈ Set.Icc (-r) r ∧ w.im ∈ Set.Icc (-r) r}, f w ^ 4 ≤
      4 * (∫ w in Metric.closedBall (0 : ℂ) R, (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2)) ^ 2 := by
  let S : Set ℂ := {w : ℂ | w.re ∈ Set.Icc (-r) r ∧ w.im ∈ Set.Icc (-r) r}
  have hsub : S ⊆ Metric.closedBall (0 : ℂ) R := fun w hw => by
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h1 : w.re ^ 2 ≤ r ^ 2 := by nlinarith only [hw.1.1, hw.1.2]
    have h2 : w.im ^ 2 ≤ r ^ 2 := by nlinarith only [hw.2.1, hw.2.2]
    have hns : ‖w‖ ^ 2 ≤ R ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith only [h1, h2, hR]
    nlinarith only [hns, norm_nonneg w, hR_pos]
  have hle_ab : -r ≤ r := by linarith only [hr]
  have hcd_f : Continuous (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) := hf.continuous.comp Complex.equivRealProdCLM.symm.continuous
  have hcd_fx : Continuous (fun p : ℝ × ℝ => dx f ⟨p.1, p.2⟩) := (contDiff_dx hf).continuous.comp Complex.equivRealProdCLM.symm.continuous
  have hcd_fy : Continuous (fun p : ℝ × ℝ => dy f ⟨p.1, p.2⟩) := (contDiff_dy hf).continuous.comp Complex.equivRealProdCLM.symm.continuous
  have hdx' : ∀ x ∈ Set.Icc (-r) r, ∀ y ∈ Set.Icc (-r) r,
      HasDerivAt (fun s : ℝ => f ⟨s, y⟩) (dx f ⟨x, y⟩) x := fun x _ y _ => by
    have h1 : HasDerivAt (fun s : ℝ => (⟨x, y⟩ : ℂ) + ((s - x : ℝ) : ℂ)) (1 : ℂ) x := by
      have h0 : HasDerivAt (fun s : ℝ => s - x) 1 x := (hasDerivAt_id x).sub_const x
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h0).const_add (⟨x, y⟩ : ℂ)).congr_deriv (by simp)
    have hfd : HasFDerivAt f (fderiv ℝ f ⟨x, y⟩) ((⟨x, y⟩ : ℂ) + ((x - x : ℝ) : ℂ)) := by
      simpa only [sub_self, Complex.ofReal_zero, add_zero] using (hf.differentiable smTop_ne_zero ⟨x, y⟩).hasFDerivAt
    have hc := hfd.comp_hasDerivAt x h1
    have hfun : (fun s : ℝ => f (⟨x, y⟩ + ((s - x : ℝ) : ℂ))) = fun s => f ⟨s, y⟩ := funext fun s => by
      congr 1; apply Complex.ext <;> simp
    exact (by simpa only [Function.comp_def, hfun] using hc : HasDerivAt (fun s => f ⟨s, y⟩) _ x).congr_deriv
      (dx_eq_fderiv (hf.differentiable smTop_ne_zero ⟨x, y⟩)).symm
  have hdy' : ∀ x ∈ Set.Icc (-r) r, ∀ y ∈ Set.Icc (-r) r,
      HasDerivAt (fun t : ℝ => f ⟨x, t⟩) (dy f ⟨x, y⟩) y := fun x _ y _ => by
    have h1 : HasDerivAt (fun t : ℝ => (⟨x, y⟩ : ℂ) + Complex.I * ((t - y : ℝ) : ℂ)) Complex.I y := by
      have h0 : HasDerivAt (fun t : ℝ => t - y) 1 y := (hasDerivAt_id y).sub_const y
      exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0).const_mul Complex.I).const_add (⟨x, y⟩ : ℂ)).congr_deriv (by simp)
    have hfd : HasFDerivAt f (fderiv ℝ f ⟨x, y⟩) ((⟨x, y⟩ : ℂ) + Complex.I * ((y - y : ℝ) : ℂ)) := by
      simpa only [sub_self, Complex.ofReal_zero, mul_zero, add_zero] using (hf.differentiable smTop_ne_zero ⟨x, y⟩).hasFDerivAt
    have hc := hfd.comp_hasDerivAt y h1
    have hfun : (fun t : ℝ => f (⟨x, y⟩ + Complex.I * ((t - y : ℝ) : ℂ))) = fun t => f ⟨x, t⟩ := funext fun t => by
      congr 1; apply Complex.ext <;> simp
    exact (by simpa only [Function.comp_def, hfun] using hc : HasDerivAt (fun t => f ⟨x, t⟩) _ y).congr_deriv
      (dy_eq_fderiv (hf.differentiable smTop_ne_zero ⟨x, y⟩)).symm
  have hlad := rect_ladyzhenskaya (by linarith only [hr] : 1 ≤ r - (-r)) (by linarith only [hr] : 1 ≤ r - (-r))
    hcd_f.continuousOn hcd_fx.continuousOn hcd_fy.continuousOn hdx' hdy'
  dsimp only at hlad
  rw [iterInt_eq_setInt_rect hle_ab hle_ab (f := fun w => f w ^ 4) ((continuous_pow 4).comp hf.continuous),
      iterInt_eq_setInt_rect hle_ab hle_ab (f := fun w => f w ^ 2) ((continuous_pow 2).comp hf.continuous),
      iterInt_eq_setInt_rect hle_ab hle_ab (f := fun w => dx f w ^ 2) ((continuous_pow 2).comp (contDiff_dx hf).continuous),
      iterInt_eq_setInt_rect hle_ab hle_ab (f := fun w => dy f w ^ 2) ((continuous_pow 2).comp (contDiff_dy hf).continuous)] at hlad
  have hI_f : IntegrableOn (fun w => f w ^ 2) (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_pow 2).comp hf.continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hI_fx : IntegrableOn (fun w => dx f w ^ 2) (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_pow 2).comp (contDiff_dx hf).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hI_fy : IntegrableOn (fun w => dy f w ^ 2) (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_pow 2).comp (contDiff_dy hf).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have h1 : ∫ w in S, f w ^ 2 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, f w ^ 2 :=
    setIntegral_mono_set hI_f (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have h2 : ∫ w in S, dx f w ^ 2 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, dx f w ^ 2 :=
    setIntegral_mono_set hI_fx (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have h3 : ∫ w in S, dy f w ^ 2 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, dy f w ^ 2 :=
    setIntegral_mono_set hI_fy (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have hnn_f : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, f w ^ 2 := setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hnn_fx : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, dx f w ^ 2 := setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hnn_fy : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, dy f w ^ 2 := setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hsplit : ∫ w in Metric.closedBall (0 : ℂ) R, (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2) =
      (∫ w in Metric.closedBall (0 : ℂ) R, f w ^ 2) + (∫ w in Metric.closedBall (0 : ℂ) R, dx f w ^ 2) +
      (∫ w in Metric.closedBall (0 : ℂ) R, dy f w ^ 2) := by
    have ha1 := integral_add (μ := volume.restrict (Metric.closedBall (0 : ℂ) R)) hI_f hI_fx
    have ha2 := integral_add (μ := volume.restrict (Metric.closedBall (0 : ℂ) R)) (hI_f.add hI_fx) hI_fy
    dsimp only [Pi.add_apply] at ha1 ha2; linarith only [ha1, ha2]
  have hf1 : 2 * (∫ w in S, f w ^ 2) + ∫ w in S, dx f w ^ 2 ≤
      2 * ∫ w in Metric.closedBall (0 : ℂ) R, (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2) := by
    linarith only [h1, h2, hsplit, hnn_fx, hnn_fy]
  have hf2 : 2 * (∫ w in S, f w ^ 2) + ∫ w in S, dy f w ^ 2 ≤
      2 * ∫ w in Metric.closedBall (0 : ℂ) R, (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2) := by
    linarith only [h1, h3, hsplit, hnn_fx, hnn_fy]
  have hS_m : MeasurableSet S :=
    ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)).measurableSet
  have hnn1 : 0 ≤ 2 * (∫ w in S, f w ^ 2) + ∫ w in S, dx f w ^ 2 := add_nonneg (mul_nonneg (by norm_num) (setIntegral_nonneg hS_m fun _ _ => sq_nonneg _))
      (setIntegral_nonneg hS_m fun _ _ => sq_nonneg _)
  have hnn2 : 0 ≤ 2 * (∫ w in S, f w ^ 2) + ∫ w in S, dy f w ^ 2 := add_nonneg (mul_nonneg (by norm_num) (setIntegral_nonneg hS_m fun _ _ => sq_nonneg _))
      (setIntegral_nonneg hS_m fun _ _ => sq_nonneg _)
  exact hlad.trans ((mul_le_mul hf1 hf2 hnn2 (by linarith only [hsplit, hnn_f, hnn_fx, hnn_fy])).trans_eq (by ring))

private lemma complex_sobolev_zero_le {r R : ℝ} (hr : 1 / 2 ≤ r) (hR_pos : 0 ≤ R) (hR : r ^ 2 + r ^ 2 ≤ R ^ 2)
    {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) :
    f 0 ^ 2 ≤
      4 * ∫ w in Metric.closedBall (0 : ℂ) R,
        (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2 + dx (dy f) w ^ 2) := by
  let S : Set ℂ := {w : ℂ | w.re ∈ Set.Icc (-r) r ∧ w.im ∈ Set.Icc (-r) r}
  have hsub : S ⊆ Metric.closedBall (0 : ℂ) R := fun w hw => by
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h1 : w.re ^ 2 ≤ r ^ 2 := by nlinarith only [hw.1.1, hw.1.2]
    have h2 : w.im ^ 2 ≤ r ^ 2 := by nlinarith only [hw.2.1, hw.2.2]
    have hns : ‖w‖ ^ 2 ≤ R ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith only [h1, h2, hR]
    nlinarith only [hns, norm_nonneg w, hR_pos]
  have hle_ab : -r ≤ r := by linarith only [hr]
  have h0m : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith only [hr], by linarith only [hr]⟩
  have hdx' : ∀ (g : ℂ → ℝ), ContDiff ℝ smTop g → ∀ x ∈ Set.Icc (-r) r, ∀ y ∈ Set.Icc (-r) r,
      HasDerivAt (fun s : ℝ => g ⟨s, y⟩) (dx g ⟨x, y⟩) x := fun g hg x _ y _ => by
    have h1 : HasDerivAt (fun s : ℝ => (⟨x, y⟩ : ℂ) + ((s - x : ℝ) : ℂ)) (1 : ℂ) x := by
      have h0 : HasDerivAt (fun s : ℝ => s - x) 1 x := (hasDerivAt_id x).sub_const x
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h0).const_add (⟨x, y⟩ : ℂ)).congr_deriv (by simp)
    have hfd : HasFDerivAt g (fderiv ℝ g ⟨x, y⟩) ((⟨x, y⟩ : ℂ) + ((x - x : ℝ) : ℂ)) := by
      simpa only [sub_self, Complex.ofReal_zero, add_zero] using (hg.differentiable smTop_ne_zero ⟨x, y⟩).hasFDerivAt
    have hc := hfd.comp_hasDerivAt x h1
    have hfun : (fun s : ℝ => g (⟨x, y⟩ + ((s - x : ℝ) : ℂ))) = fun s => g ⟨s, y⟩ := funext fun s => by
      congr 1; apply Complex.ext <;> simp
    exact (by simpa only [Function.comp_def, hfun] using hc : HasDerivAt (fun s => g ⟨s, y⟩) _ x).congr_deriv
      (dx_eq_fderiv (hg.differentiable smTop_ne_zero ⟨x, y⟩)).symm
  have hdy' : ∀ (g : ℂ → ℝ), ContDiff ℝ smTop g → ∀ x ∈ Set.Icc (-r) r, ∀ y ∈ Set.Icc (-r) r,
      HasDerivAt (fun t : ℝ => g ⟨x, t⟩) (dy g ⟨x, y⟩) y := fun g hg x _ y _ => by
    have h1 : HasDerivAt (fun t : ℝ => (⟨x, y⟩ : ℂ) + Complex.I * ((t - y : ℝ) : ℂ)) Complex.I y := by
      have h0 : HasDerivAt (fun t : ℝ => t - y) 1 y := (hasDerivAt_id y).sub_const y
      exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0).const_mul Complex.I).const_add (⟨x, y⟩ : ℂ)).congr_deriv (by simp)
    have hfd : HasFDerivAt g (fderiv ℝ g ⟨x, y⟩) ((⟨x, y⟩ : ℂ) + Complex.I * ((y - y : ℝ) : ℂ)) := by
      simpa only [sub_self, Complex.ofReal_zero, mul_zero, add_zero] using (hg.differentiable smTop_ne_zero ⟨x, y⟩).hasFDerivAt
    have hc := hfd.comp_hasDerivAt y h1
    have hfun : (fun t : ℝ => g (⟨x, y⟩ + Complex.I * ((t - y : ℝ) : ℂ))) = fun t => g ⟨x, t⟩ := funext fun t => by
      congr 1; apply Complex.ext <;> simp
    exact (by simpa only [Function.comp_def, hfun] using hc : HasDerivAt (fun t => g ⟨x, t⟩) _ y).congr_deriv
      (dy_eq_fderiv (hg.differentiable smTop_ne_zero ⟨x, y⟩)).symm
  have hsob := rect_sobolev_linf (by linarith only [hr] : 1 ≤ r - (-r)) (by linarith only [hr] : 1 ≤ r - (-r))
    (f := fun p => f ⟨p.1, p.2⟩) (fx := fun p => dx f ⟨p.1, p.2⟩)
    (fy := fun p => dy f ⟨p.1, p.2⟩) (fxy := fun p => dy (dx f) ⟨p.1, p.2⟩)
    (hf.continuous.comp Complex.equivRealProdCLM.symm.continuous).continuousOn
    ((contDiff_dx hf).continuous.comp Complex.equivRealProdCLM.symm.continuous).continuousOn
    ((contDiff_dy hf).continuous.comp Complex.equivRealProdCLM.symm.continuous).continuousOn
    ((contDiff_dy (contDiff_dx hf)).continuous.comp Complex.equivRealProdCLM.symm.continuous).continuousOn
    (hdx' f hf) (hdy' f hf) (hdy' (dx f) (contDiff_dx hf)) 0 h0m 0 h0m
  simp_rw [← dx_dy_comm hf] at hsob
  rw [iterInt_eq_setInt_rect hle_ab hle_ab (f := fun w => f w ^ 2) ((continuous_pow 2).comp hf.continuous),
      iterInt_eq_setInt_rect hle_ab hle_ab (f := fun w => dy f w ^ 2) ((continuous_pow 2).comp (contDiff_dy hf).continuous),
      iterInt_eq_setInt_rect hle_ab hle_ab (f := fun w => dx f w ^ 2) ((continuous_pow 2).comp (contDiff_dx hf).continuous),
      iterInt_eq_setInt_rect hle_ab hle_ab (f := fun w => dx (dy f) w ^ 2) ((continuous_pow 2).comp (contDiff_dx (contDiff_dy hf)).continuous)] at hsob
  have hI_f : IntegrableOn (fun w => f w ^ 2) (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_pow 2).comp hf.continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hI_fx : IntegrableOn (fun w => dx f w ^ 2) (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_pow 2).comp (contDiff_dx hf).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hI_fy : IntegrableOn (fun w => dy f w ^ 2) (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_pow 2).comp (contDiff_dy hf).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hI_fxy : IntegrableOn (fun w => dx (dy f) w ^ 2) (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_pow 2).comp (contDiff_dx (contDiff_dy hf)).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have m1 := setIntegral_mono_set hI_f (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have m2 := setIntegral_mono_set hI_fy (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have m3 := setIntegral_mono_set hI_fx (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have m4 := setIntegral_mono_set hI_fxy (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
  have hsplit : ∫ w in Metric.closedBall (0 : ℂ) R, (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2 + dx (dy f) w ^ 2) =
      (∫ w in Metric.closedBall (0 : ℂ) R, f w ^ 2) + (∫ w in Metric.closedBall (0 : ℂ) R, dx f w ^ 2) +
      (∫ w in Metric.closedBall (0 : ℂ) R, dy f w ^ 2) + (∫ w in Metric.closedBall (0 : ℂ) R, dx (dy f) w ^ 2) := by
    have ha1 := integral_add (μ := volume.restrict (Metric.closedBall (0 : ℂ) R)) hI_f hI_fx
    have ha2 := integral_add (μ := volume.restrict (Metric.closedBall (0 : ℂ) R)) (hI_f.add hI_fx) hI_fy
    have ha3 := integral_add (μ := volume.restrict (Metric.closedBall (0 : ℂ) R)) ((hI_f.add hI_fx).add hI_fy) hI_fxy
    dsimp only [Pi.add_apply] at ha1 ha2 ha3; linarith only [ha1, ha2, ha3]
  have hf0 : (⟨0, 0⟩ : ℂ) = 0 := Complex.ext rfl rfl
  rw [hf0] at hsob
  have hn1 : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, dx f w ^ 2 := setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hn2 : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, dy f w ^ 2 := setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hn3 : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) R, dx (dy f) w ^ 2 := setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  linarith only [hsob, m1, m2, m3, m4, hsplit, hn1, hn2, hn3]

private lemma boot_lap_step {A_max C₂ C₄ Q2 L4_a L4_u rhs_dl H3 C_h2c : ℝ}
    (hCh2c_pos : 0 < C_h2c)
    (hH2c : ∀ (f : ℂ → ℝ), ContDiff ℝ smTop f →
      ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx f) w ^ 2 + dx (dy f) w ^ 2 + dy (dy f) w ^ 2) ≤
        C_h2c * ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2 + (dx (dx f) w + dy (dy f) w) ^ 2))
    (hrhs_eq : rhs_dl = 4 * (8 * (L4_a + L4_u) + 8 * A_max ^ 2 * Q2 + 8 * A_max ^ 2 * C₄ + (4 * (2 * A_max ^ 2) ^ 2 + 9) * C₂))
    (hH3_eq : H3 = C_h2c * (C₂ + Q2 + rhs_dl))
    {a b : ℂ → ℝ} (ha : ContDiff ℝ smTop a) (hb : ContDiff ℝ smTop b)
    (hAb : ∀ w ∈ Metric.closedBall (0 : ℂ) (24 / 10), |a w| ≤ A_max ∧ |b w| ≤ A_max)
    (hH1_A : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), (dx a w ^ 2 + dy a w ^ 2 + dx b w ^ 2 + dy b w ^ 2) ≤ C₄)
    (hL4_ax : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), dx a w ^ 4 ≤ L4_a)
    (hL4_ay : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), dy a w ^ 4 ≤ L4_a)
    (hL4_bx : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), dx b w ^ 4 ≤ L4_a)
    (hL4_by : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), dy b w ^ 4 ≤ L4_a)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (isX : Bool)
    (p q : ℂ → ℝ) (hp : ContDiff ℝ smTop p) (hq : ContDiff ℝ smTop q)
    (hpq_n : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), p w ^ 2 + q w ^ 2 ≤ 1)
    (hpq_pde : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
      dx (dx p) w + dy (dy p) w = s * 2 * (a w * dx q w + b w * dy q w) + (a w ^ 2 + b w ^ 2) * p w - (1 / 2) * (1 - p w ^ 2 - q w ^ 2) * p w)
    (hH2p : ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (dx (dx p) w ^ 2 + dx (dy p) w ^ 2 + dy (dy p) w ^ 2) ≤ Q2)
    (hH2q : ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (dx (dx q) w ^ 2 + dx (dy q) w ^ 2 + dy (dy q) w ^ 2) ≤ Q2)
    (hgrad_pq : ∫ w in Metric.closedBall (0 : ℂ) (24 / 10), (dx p w ^ 2 + dy p w ^ 2 + dx q w ^ 2 + dy q w ^ 2) ≤ C₂)
    (hL4_q : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx q w ^ 4 + dy q w ^ 4) ≤ 2 * L4_u) :
    let dp := if isX then dx p else dy p
    ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx dp) w ^ 2 + dx (dy dp) w ^ 2 + dy (dy dp) w ^ 2) ≤ H3 := by
  intro dp
  have hsub_24_25 : Metric.closedBall (0 : ℂ) (24 / 10) ⊆ Metric.ball (0 : ℂ) (5 / 2) := fun w hw => by
    have hn : ‖w‖ ≤ 24 / 10 := by simpa [Metric.mem_closedBall] using hw
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hn]
  have hsub_12_18 : Metric.closedBall (0 : ℂ) (12 / 10) ⊆ Metric.closedBall (0 : ℂ) (18 / 10) := Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_12_24 : Metric.closedBall (0 : ℂ) (12 / 10) ⊆ Metric.closedBall (0 : ℂ) (24 / 10) := Metric.closedBall_subset_closedBall (by norm_num)
  have hcont_i2 : ∀ (r : ℝ) (f : ℂ → ℝ), Continuous f → IntegrableOn (fun w => f w ^ 2) (Metric.closedBall (0 : ℂ) r) :=
    fun r f hf => ((continuous_pow 2).comp hf).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
  let da : ℂ → ℝ := if isX then dx a else dy a
  let db : ℂ → ℝ := if isX then dx b else dy b
  let dp_self : ℂ → ℝ := if isX then dx p else dy p
  let dq_self : ℂ → ℝ := if isX then dx q else dy q
  rw [hH3_eq]
  have hdp_cd : ContDiff ℝ smTop dp := by cases isX <;> dsimp [dp] <;> [exact contDiff_dy hp; exact contDiff_dx hp]
  refine (hH2c dp hdp_cd).trans (mul_le_mul_of_nonneg_left ?_ hCh2c_pos.le)
  let dqx : ℂ → ℝ := if isX then dx (dx q) else dx (dy q)
  let dqy : ℂ → ℝ := if isX then dx (dy q) else dy (dy q)
  have hda_cd : ContDiff ℝ smTop da := by cases isX <;> dsimp [da] <;> [exact contDiff_dy ha; exact contDiff_dx ha]
  have hdb_cd : ContDiff ℝ smTop db := by cases isX <;> dsimp [db] <;> [exact contDiff_dy hb; exact contDiff_dx hb]
  have hdq_cd : ContDiff ℝ smTop dq_self := by cases isX <;> dsimp [dq_self] <;> [exact contDiff_dy hq; exact contDiff_dx hq]
  have hdqx_cd : ContDiff ℝ smTop dqx := by cases isX <;> dsimp [dqx] <;> [exact contDiff_dx (contDiff_dy hq); exact contDiff_dx (contDiff_dx hq)]
  have hdqy_cd : ContDiff ℝ smTop dqy := by cases isX <;> dsimp [dqy] <;> [exact contDiff_dy (contDiff_dy hq); exact contDiff_dx (contDiff_dy hq)]
  have hlap_eq : ∀ w ∈ Metric.closedBall (0 : ℂ) (12 / 10),
      dx (dx dp) w + dy (dy dp) w =
        s * 2 * (da w * dx q w + db w * dy q w) +
        s * 2 * (a w * dqx w + b w * dqy w) +
        (2 * a w * da w + 2 * b w * db w) * p w +
        ((a w ^ 2 + b w ^ 2) * dp_self w - (1 / 2) * (1 - p w ^ 2 - q w ^ 2) * dp_self w +
          (p w * dp_self w + q w * dq_self w) * p w) := fun w hw => by
    have hwb : w ∈ Metric.ball (0 : ℂ) (5 / 2) := hsub_24_25 (hsub_12_24 hw)
    have hev : (fun z => dx (dx p) z + dy (dy p) z) =ᶠ[𝓝 w]
        fun z => s * 2 * (a z * dx q z + b z * dy q z) + (a z ^ 2 + b z ^ 2) * p z -
          (1 / 2) * (1 - p z ^ 2 - q z ^ 2) * p z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hwb) hpq_pde
    have hder_lhs : dx (dx dp) w + dy (dy dp) w = if isX then dx (fun z => dx (dx p) z + dy (dy p) z) w else dy (fun z => dx (dx p) z + dy (dy p) z) w := by
      cases isX <;> dsimp only [dp, Bool.false_eq_true, ↓reduceIte]
      · rw [dy_add_ ((contDiff_dx (contDiff_dx hp)).differentiable smTop_ne_zero) ((contDiff_dy (contDiff_dy hp)).differentiable smTop_ne_zero) w,
            ← dx_dy_comm (contDiff_dx hp) w]
        congr 1; exact congrArg (fun f => dx f w) (funext (dx_dy_comm hp))
      · rw [dx_add_ ((contDiff_dx (contDiff_dx hp)).differentiable smTop_ne_zero) ((contDiff_dy (contDiff_dy hp)).differentiable smTop_ne_zero) w,
            dx_dy_comm (contDiff_dy hp) w]
        congr 1; exact congrArg (fun f => dy f w) (funext fun z => (dx_dy_comm hp z).symm)
    rw [hder_lhs]
    have hcd_rhs1 : ContDiff ℝ smTop (fun z => s * 2 * (a z * dx q z + b z * dy q z)) :=
      contDiff_const.mul ((ha.mul (contDiff_dx hq)).add (hb.mul (contDiff_dy hq)))
    have hcd_rhs2 : ContDiff ℝ smTop (fun z => (a z ^ 2 + b z ^ 2) * p z) := ((ha.pow 2).add (hb.pow 2)).mul hp
    have hcd_rhs3 : ContDiff ℝ smTop (fun z => (1 / 2) * (1 - p z ^ 2 - q z ^ 2) * p z) :=
      (contDiff_const.mul ((contDiff_const.sub (hp.pow 2)).sub (hq.pow 2))).mul hp
    cases isX
    · dsimp only [Bool.false_eq_true, ↓reduceIte, da, db, dp_self, dq_self, dqx, dqy]
      have heq_d : dy (fun z => dx (dx p) z + dy (dy p) z) w =
          dy (fun z => s * 2 * (a z * dx q z + b z * dy q z) + (a z ^ 2 + b z ^ 2) * p z -
            (1 / 2) * (1 - p z ^ 2 - q z ^ 2) * p z) w := by
        have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
        dsimp only [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev hty)
      rw [heq_d, dy_sub_ ((hcd_rhs1.add hcd_rhs2).differentiable smTop_ne_zero) (hcd_rhs3.differentiable smTop_ne_zero) w,
          dy_add_ (hcd_rhs1.differentiable smTop_ne_zero) (hcd_rhs2.differentiable smTop_ne_zero) w,
          dy_cmul_ (s * 2) (((ha.mul (contDiff_dx hq)).add (hb.mul (contDiff_dy hq))).differentiable smTop_ne_zero) w,
          dy_add_ ((ha.mul (contDiff_dx hq)).differentiable smTop_ne_zero) ((hb.mul (contDiff_dy hq)).differentiable smTop_ne_zero) w,
          EL.dy_mul ha (contDiff_dx hq) w, EL.dy_mul hb (contDiff_dy hq) w,
          EL.dy_mul ((ha.pow 2).add (hb.pow 2)) hp w,
          dy_add_ ((ha.pow 2).differentiable smTop_ne_zero) ((hb.pow 2).differentiable smTop_ne_zero) w,
          dy_sq_ (ha.differentiable smTop_ne_zero) w, dy_sq_ (hb.differentiable smTop_ne_zero) w,
          EL.dy_mul (contDiff_const.mul ((contDiff_const.sub (hp.pow 2)).sub (hq.pow 2))) hp w,
          dy_cmul_ (1 / 2) (((contDiff_const.sub (hp.pow 2)).sub (hq.pow 2)).differentiable smTop_ne_zero) w,
          dy_sub_ ((contDiff_const.sub (hp.pow 2)).differentiable smTop_ne_zero) ((hq.pow 2).differentiable smTop_ne_zero) w,
          dy_sub_ (contDiff_const.differentiable smTop_ne_zero) ((hp.pow 2).differentiable smTop_ne_zero) w,
          dy_sq_ (hp.differentiable smTop_ne_zero) w, dy_sq_ (hq.differentiable smTop_ne_zero) w,
          show dy (fun _ : ℂ => (1 : ℝ)) w = 0 by simp [dy, deriv_const],
          ← dx_dy_comm hq w]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · dsimp only [↓reduceIte, da, db, dp_self, dq_self, dqx, dqy]
      have heq_d : dx (fun z => dx (dx p) z + dy (dy p) z) w =
          dx (fun z => s * 2 * (a z * dx q z + b z * dy q z) + (a z ^ 2 + b z ^ 2) * p z -
            (1 / 2) * (1 - p z ^ 2 - q z ^ 2) * p z) w := by
        have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
          simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
        dsimp only [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev htx)
      rw [heq_d, dx_sub_ ((hcd_rhs1.add hcd_rhs2).differentiable smTop_ne_zero) (hcd_rhs3.differentiable smTop_ne_zero) w,
          dx_add_ (hcd_rhs1.differentiable smTop_ne_zero) (hcd_rhs2.differentiable smTop_ne_zero) w,
          dx_cmul_ (s * 2) (((ha.mul (contDiff_dx hq)).add (hb.mul (contDiff_dy hq))).differentiable smTop_ne_zero) w,
          dx_add_ ((ha.mul (contDiff_dx hq)).differentiable smTop_ne_zero) ((hb.mul (contDiff_dy hq)).differentiable smTop_ne_zero) w,
          EL.dx_mul ha (contDiff_dx hq) w, EL.dx_mul hb (contDiff_dy hq) w,
          EL.dx_mul ((ha.pow 2).add (hb.pow 2)) hp w,
          dx_add_ ((ha.pow 2).differentiable smTop_ne_zero) ((hb.pow 2).differentiable smTop_ne_zero) w,
          dx_sq_ (ha.differentiable smTop_ne_zero) w, dx_sq_ (hb.differentiable smTop_ne_zero) w,
          EL.dx_mul (contDiff_const.mul ((contDiff_const.sub (hp.pow 2)).sub (hq.pow 2))) hp w,
          dx_cmul_ (1 / 2) (((contDiff_const.sub (hp.pow 2)).sub (hq.pow 2)).differentiable smTop_ne_zero) w,
          dx_sub_ ((contDiff_const.sub (hp.pow 2)).differentiable smTop_ne_zero) ((hq.pow 2).differentiable smTop_ne_zero) w,
          dx_sub_ (contDiff_const.differentiable smTop_ne_zero) ((hp.pow 2).differentiable smTop_ne_zero) w,
          dx_sq_ (hp.differentiable smTop_ne_zero) w, dx_sq_ (hq.differentiable smTop_ne_zero) w,
          show dx (fun _ : ℂ => (1 : ℝ)) w = 0 by simp [dx, deriv_const]]; simp only [↓reduceIte]; ring
  -- Bound integral of `(Δ dp)²` on `closedBall 0 1.2` by `rhs_dl`.
  have hpt_dl : ∀ w ∈ Metric.closedBall (0 : ℂ) (12 / 10),
      (dx (dx dp) w + dy (dy dp) w) ^ 2 ≤
        16 * (da w ^ 4 + db w ^ 4 + dx q w ^ 4 + dy q w ^ 4) +
        32 * A_max ^ 2 * (dqx w ^ 2 + dqy w ^ 2) +
        32 * A_max ^ 2 * (da w ^ 2 + db w ^ 2) +
        4 * (4 * (2 * A_max ^ 2) ^ 2 + 9) * (dx p w ^ 2 + dy p w ^ 2 + dx q w ^ 2 + dy q w ^ 2) := fun w hw => by
    rw [hlap_eq w hw]
    have hwb : w ∈ Metric.ball (0 : ℂ) (5 / 2) := hsub_24_25 (hsub_12_24 hw)
    have hn := hpq_n w hwb
    have hp2 : p w ^ 2 ≤ 1 := by linarith only [hn, sq_nonneg (q w)]
    have hq2 : q w ^ 2 ≤ 1 := by linarith only [hn, sq_nonneg (p w)]
    have h1pq : (1 - p w ^ 2 - q w ^ 2) ^ 2 ≤ 1 := by nlinarith only [hn, sq_nonneg (p w), sq_nonneg (q w)]
    obtain ⟨ha', hb'⟩ := hAb w (hsub_12_24 hw)
    have ha2 : a w ^ 2 ≤ A_max ^ 2 := by nlinarith only [ha', abs_le.mp ha']
    have hb2 : b w ^ 2 ≤ A_max ^ 2 := by nlinarith only [hb', abs_le.mp hb']
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hcs4 : ∀ x1 x2 x3 x4 : ℝ, (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) :=
      fun x1 x2 x3 x4 => by nlinarith only [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]
    have h0 := hcs4 (s * 2 * (da w * dx q w + db w * dy q w)) (s * 2 * (a w * dqx w + b w * dqy w))
      ((2 * a w * da w + 2 * b w * db w) * p w)
      ((a w ^ 2 + b w ^ 2) * dp_self w - (1 / 2) * (1 - p w ^ 2 - q w ^ 2) * dp_self w +
        (p w * dp_self w + q w * dq_self w) * p w)
    have t1 : (s * 2 * (da w * dx q w + db w * dy q w)) ^ 2 ≤ 4 * (da w ^ 4 + db w ^ 4 + dx q w ^ 4 + dy q w ^ 4) := by
      have hsq : (s * 2 * (da w * dx q w + db w * dy q w)) ^ 2 = 4 * (da w * dx q w + db w * dy q w) ^ 2 := by
        rw [mul_pow, mul_pow, hs2]; ring
      rw [hsq]
      nlinarith only [sq_nonneg (da w * dx q w - db w * dy q w),
        sq_nonneg (da w ^ 2 - dx q w ^ 2), sq_nonneg (db w ^ 2 - dy q w ^ 2)]
    have t2 : (s * 2 * (a w * dqx w + b w * dqy w)) ^ 2 ≤ 8 * A_max ^ 2 * (dqx w ^ 2 + dqy w ^ 2) := by
      have hsq : (s * 2 * (a w * dqx w + b w * dqy w)) ^ 2 = 4 * (a w * dqx w + b w * dqy w) ^ 2 := by
        rw [mul_pow, mul_pow, hs2]; ring
      rw [hsq]
      nlinarith only [sq_nonneg (a w * dqx w - b w * dqy w), ha2, hb2, sq_nonneg (dqx w), sq_nonneg (dqy w)]
    have t3 : ((2 * a w * da w + 2 * b w * db w) * p w) ^ 2 ≤ 8 * A_max ^ 2 * (da w ^ 2 + db w ^ 2) := by
      rw [mul_pow]
      have hm : (2 * a w * da w + 2 * b w * db w) ^ 2 ≤ 8 * A_max ^ 2 * (da w ^ 2 + db w ^ 2) := by
        nlinarith only [sq_nonneg (a w * da w - b w * db w), ha2, hb2, sq_nonneg (da w), sq_nonneg (db w)]
      nlinarith only [hm, hp2, sq_nonneg (2 * a w * da w + 2 * b w * db w)]
    have t4 : ((a w ^ 2 + b w ^ 2) * dp_self w - (1 / 2) * (1 - p w ^ 2 - q w ^ 2) * dp_self w +
        (p w * dp_self w + q w * dq_self w) * p w) ^ 2 ≤
        (4 * (2 * A_max ^ 2) ^ 2 + 9) * (dx p w ^ 2 + dy p w ^ 2 + dx q w ^ 2 + dy q w ^ 2) := by
      have hcs3 : ∀ x y z : ℝ, (x - y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
        nlinarith only [sq_nonneg (x + y), sq_nonneg (x - z), sq_nonneg (y + z)]
      have hc := hcs3 ((a w ^ 2 + b w ^ 2) * dp_self w) ((1 / 2) * (1 - p w ^ 2 - q w ^ 2) * dp_self w)
        ((p w * dp_self w + q w * dq_self w) * p w)
      have u1 : ((a w ^ 2 + b w ^ 2) * dp_self w) ^ 2 ≤ (2 * A_max ^ 2) ^ 2 * dp_self w ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith only [ha2, hb2, sq_nonneg A_max]) (sq_nonneg _)
      have u2 : ((1 / 2) * (1 - p w ^ 2 - q w ^ 2) * dp_self w) ^ 2 ≤ (1 / 4) * dp_self w ^ 2 := by
        rw [show ((1 / 2) * (1 - p w ^ 2 - q w ^ 2) * dp_self w) ^ 2 = (1 / 4) * (1 - p w ^ 2 - q w ^ 2) ^ 2 * dp_self w ^ 2 by ring]
        nlinarith only [h1pq, sq_nonneg (dp_self w)]
      have u3 : ((p w * dp_self w + q w * dq_self w) * p w) ^ 2 ≤ 2 * (dp_self w ^ 2 + dq_self w ^ 2) := by
        rw [mul_pow]
        have hm : (p w * dp_self w + q w * dq_self w) ^ 2 ≤ 2 * (dp_self w ^ 2 + dq_self w ^ 2) := by
          nlinarith only [sq_nonneg (p w * dp_self w - q w * dq_self w), hp2, hq2, sq_nonneg (dp_self w), sq_nonneg (dq_self w)]
        nlinarith only [hm, hp2, sq_nonneg (p w * dp_self w + q w * dq_self w)]
      have hdp_le : dp_self w ^ 2 ≤ dx p w ^ 2 + dy p w ^ 2 := by
        cases isX <;> dsimp [dp_self] <;> nlinarith only [sq_nonneg (dx p w), sq_nonneg (dy p w)]
      have hdq_le : dq_self w ^ 2 ≤ dx q w ^ 2 + dy q w ^ 2 := by
        cases isX <;> dsimp [dq_self] <;> nlinarith only [sq_nonneg (dx q w), sq_nonneg (dy q w)]
      have hsum_u : 3 * (((a w ^ 2 + b w ^ 2) * dp_self w) ^ 2 +
          ((1 / 2) * (1 - p w ^ 2 - q w ^ 2) * dp_self w) ^ 2 +
          ((p w * dp_self w + q w * dq_self w) * p w) ^ 2) ≤
          (3 * (2 * A_max ^ 2) ^ 2 + 27 / 4) * dp_self w ^ 2 + 6 * dq_self w ^ 2 := by
        linarith only [u1, u2, u3]
      have hA2_nn : 0 ≤ (2 * A_max ^ 2) ^ 2 := sq_nonneg _
      have hbd1 : (3 * (2 * A_max ^ 2) ^ 2 + 27 / 4) * dp_self w ^ 2 ≤
          (4 * (2 * A_max ^ 2) ^ 2 + 9) * (dx p w ^ 2 + dy p w ^ 2) :=
        mul_le_mul (by linarith only [hA2_nn]) hdp_le (sq_nonneg _) (by positivity)
      have hbd2 : 6 * dq_self w ^ 2 ≤
          (4 * (2 * A_max ^ 2) ^ 2 + 9) * (dx q w ^ 2 + dy q w ^ 2) :=
        mul_le_mul (by linarith only [hA2_nn]) hdq_le (sq_nonneg _) (by positivity)
      linarith only [hc, hsum_u, hbd1, hbd2]
    linarith only [h0, t1, t2, t3, t4]
  have hI_l4 : IntegrableOn (fun w => da w ^ 4 + db w ^ 4 + dx q w ^ 4 + dy q w ^ 4) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
    (((((continuous_pow 4).comp hda_cd.continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10))).add
      (((continuous_pow 4).comp hdb_cd.continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10)))).add
      (((continuous_pow 4).comp (contDiff_dx hq).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10)))).add
      (((continuous_pow 4).comp (contDiff_dy hq).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10)))
  have hI_dq2 : IntegrableOn (fun w => dqx w ^ 2 + dqy w ^ 2) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
    (hcont_i2 (12 / 10) dqx hdqx_cd.continuous).add (hcont_i2 (12 / 10) dqy hdqy_cd.continuous)
  have hI_da2 : IntegrableOn (fun w => da w ^ 2 + db w ^ 2) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
    (hcont_i2 (12 / 10) da hda_cd.continuous).add (hcont_i2 (12 / 10) db hdb_cd.continuous)
  have hI_g : IntegrableOn (fun w => dx p w ^ 2 + dy p w ^ 2 + dx q w ^ 2 + dy q w ^ 2) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
    (((hcont_i2 (12 / 10) _ (contDiff_dx hp).continuous).add (hcont_i2 (12 / 10) _ (contDiff_dy hp).continuous)).add
     (hcont_i2 (12 / 10) _ (contDiff_dx hq).continuous)).add (hcont_i2 (12 / 10) _ (contDiff_dy hq).continuous)
  have hI_dl : IntegrableOn (fun w => (dx (dx dp) w + dy (dy dp) w) ^ 2) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
    hcont_i2 (12 / 10) _ ((contDiff_dx (contDiff_dx hdp_cd)).continuous.add (contDiff_dy (contDiff_dy hdp_cd)).continuous)
  have hI_dp : IntegrableOn (fun w => dp w ^ 2) (Metric.closedBall (0 : ℂ) (12 / 10)) := hcont_i2 (12 / 10) dp hdp_cd.continuous
  have hI_dpx := hcont_i2 (12 / 10) (dx dp) (contDiff_dx hdp_cd).continuous
  have hI_dpy := hcont_i2 (12 / 10) (dy dp) (contDiff_dy hdp_cd).continuous
  have hsum_dp : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dp w ^ 2 + dx dp w ^ 2 + dy dp w ^ 2 + (dx (dx dp) w + dy (dy dp) w) ^ 2) =
      (∫ w in Metric.closedBall (0 : ℂ) (12 / 10), dp w ^ 2) +
      (∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx dp w ^ 2 + dy dp w ^ 2)) +
      (∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx (dx dp) w + dy (dy dp) w) ^ 2) := by
    have a1 := integral_add ((hI_dp.add hI_dpx).add hI_dpy) hI_dl
    have a2 := integral_add (hI_dp.add hI_dpx) hI_dpy
    have a3 := integral_add hI_dp hI_dpx
    have a4 := integral_add hI_dpx hI_dpy
    dsimp only [Pi.add_apply] at a1 a2 a3 a4; linarith only [a1, a2, a3, a4]
  rw [hsum_dp]
  have hb1 : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), dp w ^ 2 ≤ C₂ :=
    (setIntegral_mono_on hI_dp hI_g measurableSet_closedBall fun w _ => by
      cases isX <;> dsimp [dp] <;> nlinarith only [sq_nonneg (dx p w), sq_nonneg (dy p w), sq_nonneg (dx q w), sq_nonneg (dy q w)]).trans
    ((setIntegral_mono_set
      ((((hcont_i2 (24 / 10) _ (contDiff_dx hp).continuous).add (hcont_i2 (24 / 10) _ (contDiff_dy hp).continuous)).add
        (hcont_i2 (24 / 10) _ (contDiff_dx hq).continuous)).add (hcont_i2 (24 / 10) _ (contDiff_dy hq).continuous))
      (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; positivity) (Filter.Eventually.of_forall hsub_12_24)).trans hgrad_pq)
  have hb2 : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx dp w ^ 2 + dy dp w ^ 2) ≤ Q2 :=
    (setIntegral_mono_on (hI_dpx.add hI_dpy)
      (((hcont_i2 (12 / 10) _ (contDiff_dx (contDiff_dx hp)).continuous).add (hcont_i2 (12 / 10) _ (contDiff_dx (contDiff_dy hp)).continuous)).add
       (hcont_i2 (12 / 10) _ (contDiff_dy (contDiff_dy hp)).continuous))
      measurableSet_closedBall fun w _ => by
        dsimp only [Pi.add_apply]; cases isX <;> dsimp [dp]
        · nlinarith only [sq_nonneg (dx (dx p) w)]
        · rw [← dx_dy_comm hp w]; nlinarith only [sq_nonneg (dy (dy p) w)]).trans
    ((setIntegral_mono_set
      (((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hp)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hp)).continuous)).add
       (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hp)).continuous))
      (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; positivity) (Filter.Eventually.of_forall hsub_12_18)).trans hH2p)
  have hb3 : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx (dx dp) w + dy (dy dp) w) ^ 2 ≤ rhs_dl := by
    have hm := setIntegral_mono_on hI_dl ((((hI_l4.const_mul 16).add (hI_dq2.const_mul (32 * A_max ^ 2))).add
      (hI_da2.const_mul (32 * A_max ^ 2))).add (hI_g.const_mul (4 * (4 * (2 * A_max ^ 2) ^ 2 + 9))))
      measurableSet_closedBall hpt_dl
    have hs1 := integral_add (((hI_l4.const_mul 16).add (hI_dq2.const_mul (32 * A_max ^ 2))).add (hI_da2.const_mul (32 * A_max ^ 2)))
      (hI_g.const_mul (4 * (4 * (2 * A_max ^ 2) ^ 2 + 9)))
    have hs2 := integral_add ((hI_l4.const_mul 16).add (hI_dq2.const_mul (32 * A_max ^ 2))) (hI_da2.const_mul (32 * A_max ^ 2))
    have hs3 := integral_add (hI_l4.const_mul 16) (hI_dq2.const_mul (32 * A_max ^ 2))
    dsimp only [Pi.add_apply] at hm hs1 hs2 hs3
    rw [hs1, hs2, hs3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hm
    have hl4_bd : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (da w ^ 4 + db w ^ 4 + dx q w ^ 4 + dy q w ^ 4) ≤ 2 * (L4_a + L4_u) := by
      have hIa : IntegrableOn (fun w => da w ^ 4 + db w ^ 4) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
        ((continuous_pow 4).comp hda_cd.continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10)) |>.add
        (((continuous_pow 4).comp hdb_cd.continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10)))
      have hIq : IntegrableOn (fun w => dx q w ^ 4 + dy q w ^ 4) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
        ((continuous_pow 4).comp (contDiff_dx hq).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10)) |>.add
        (((continuous_pow 4).comp (contDiff_dy hq).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10)))
      have h1' : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (da w ^ 4 + db w ^ 4) ≤ 2 * L4_a := by
        have hadd_a := integral_add
          (((continuous_pow 4).comp hda_cd.continuous).continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 (12 / 10)))
          (((continuous_pow 4).comp hdb_cd.continuous).continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 (12 / 10)))
        dsimp only [Pi.add_apply, Function.comp_apply] at hadd_a
        have : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), da w ^ 4 ≤ L4_a ∧ ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), db w ^ 4 ≤ L4_a := by
          cases isX <;> dsimp [da, db]
          · exact ⟨hL4_ay, hL4_by⟩
          · exact ⟨hL4_ax, hL4_bx⟩
        linarith only [hadd_a, this.1, this.2]
      have h2' : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx q w ^ 4 + dy q w ^ 4) ≤ 2 * L4_u := hL4_q
      have hsum_aq := integral_add hIa hIq
      have hassoc : (fun w => da w ^ 4 + db w ^ 4 + dx q w ^ 4 + dy q w ^ 4) =
          fun w => (da w ^ 4 + db w ^ 4) + (dx q w ^ 4 + dy q w ^ 4) := funext fun _ => by ring
      rw [hassoc]
      linarith only [hsum_aq, h1', h2']
    have hdq_bd : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dqx w ^ 2 + dqy w ^ 2) ≤ Q2 :=
      (setIntegral_mono_on hI_dq2
        (((hcont_i2 (12 / 10) _ (contDiff_dx (contDiff_dx hq)).continuous).add (hcont_i2 (12 / 10) _ (contDiff_dx (contDiff_dy hq)).continuous)).add
         (hcont_i2 (12 / 10) _ (contDiff_dy (contDiff_dy hq)).continuous))
        measurableSet_closedBall fun w _ => by
          dsimp only [Pi.add_apply]; cases isX <;> dsimp [dqx, dqy]
          · nlinarith only [sq_nonneg (dx (dx q) w)]
          · nlinarith only [sq_nonneg (dy (dy q) w)]).trans
      ((setIntegral_mono_set
        (((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hq)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hq)).continuous)).add
         (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hq)).continuous))
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; positivity) (Filter.Eventually.of_forall hsub_12_18)).trans hH2q)
    have hda_bd : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (da w ^ 2 + db w ^ 2) ≤ C₄ := by
      have hI_allA : IntegrableOn (fun w => dx a w ^ 2 + dy a w ^ 2 + dx b w ^ 2 + dy b w ^ 2) (Metric.closedBall (0 : ℂ) (20 / 10)) :=
        (((hcont_i2 (20 / 10) _ (contDiff_dx ha).continuous).add (hcont_i2 (20 / 10) _ (contDiff_dy ha).continuous)).add
         (hcont_i2 (20 / 10) _ (contDiff_dx hb).continuous)).add (hcont_i2 (20 / 10) _ (contDiff_dy hb).continuous)
      have hsub_12_20 : Metric.closedBall (0 : ℂ) (12 / 10) ⊆ Metric.closedBall (0 : ℂ) (20 / 10) := Metric.closedBall_subset_closedBall (by norm_num)
      exact (setIntegral_mono_on hI_da2
        (hI_allA.mono_set hsub_12_20)
        measurableSet_closedBall fun w _ => by
          cases isX <;> dsimp [da, db] <;> nlinarith only [sq_nonneg (dx a w), sq_nonneg (dy a w), sq_nonneg (dx b w), sq_nonneg (dy b w)]).trans
        ((setIntegral_mono_set hI_allA (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall hsub_12_20)).trans hH1_A)
    have hg_bd : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx p w ^ 2 + dy p w ^ 2 + dx q w ^ 2 + dy q w ^ 2) ≤ C₂ :=
      (setIntegral_mono_set
        ((((hcont_i2 (24 / 10) _ (contDiff_dx hp).continuous).add (hcont_i2 (24 / 10) _ (contDiff_dy hp).continuous)).add
          (hcont_i2 (24 / 10) _ (contDiff_dx hq).continuous)).add (hcont_i2 (24 / 10) _ (contDiff_dy hq).continuous))
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; positivity) (Filter.Eventually.of_forall hsub_12_24)).trans hgrad_pq
    rw [hrhs_eq]
    nlinarith only [hm, hl4_bd, hdq_bd, hda_bd, hg_bd, sq_nonneg A_max, sq_nonneg (2 * A_max ^ 2)]
  linarith only [hb1, hb2, hb3]

private lemma boot_h2_A {A_max M_B C₁ C_dc1 C_dc2 : ℝ} (hCdc1_pos : 0 < C_dc1) (hCdc2_pos : 0 < C_dc2)
    (hDC1 : ∀ (u v : ℂ → ℝ), ContDiff ℝ smTop u → ContDiff ℝ smTop v →
      ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) ≤
        C_dc1 * ∫ w in Metric.closedBall (0 : ℂ) (22 / 10), (u w ^ 2 + v w ^ 2 + (dx v w - dy u w) ^ 2 + (dx u w + dy v w) ^ 2))
    (hDC2 : ∀ (u v : ℂ → ℝ), ContDiff ℝ smTop u → ContDiff ℝ smTop v →
      ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) ≤
        C_dc2 * ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), (u w ^ 2 + v w ^ 2 + (dx v w - dy u w) ^ 2 + (dx u w + dy v w) ^ 2))
    {a b : ℂ → ℝ} (ha : ContDiff ℝ smTop a) (hb : ContDiff ℝ smTop b)
    (hAb : ∀ w ∈ Metric.closedBall (0 : ℂ) (24 / 10), |a w| ≤ A_max ∧ |b w| ≤ A_max)
    (hdiv : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), dx a w + dy b w = 0)
    (hBbd : ∀ w ∈ Metric.closedBall (0 : ℂ) (22 / 10), |dx b w - dy a w| ≤ M_B)
    (hBgrad : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), (dx (fun z => dx b z - dy a z) w ^ 2 + dy (fun z => dx b z - dy a z) w ^ 2) ≤ C₁) :
    let vol22 : ℝ := Real.pi * (22 / 10) ^ 2
    let C₄ : ℝ := C_dc1 * ((2 * A_max ^ 2 + M_B ^ 2) * vol22)
    let C₅ : ℝ := C_dc2 * (C₄ + C₁)
    ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), (dx a w ^ 2 + dy a w ^ 2 + dx b w ^ 2 + dy b w ^ 2) ≤ C₄ ∧
    ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (dx (dx a) w ^ 2 + dy (dx a) w ^ 2 + dx (dx b) w ^ 2 + dy (dx b) w ^ 2) ≤ C₅ ∧
    ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (dx (dy a) w ^ 2 + dy (dy a) w ^ 2 + dx (dy b) w ^ 2 + dy (dy b) w ^ 2) ≤ C₅ := by
  intro vol22 C₄ C₅
  have hsub_24_25 : Metric.closedBall (0 : ℂ) (24 / 10) ⊆ Metric.ball (0 : ℂ) (5 / 2) := fun w hw => by
    have hn : ‖w‖ ≤ 24 / 10 := by simpa [Metric.mem_closedBall] using hw
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hn]
  have hsub_22_24 : Metric.closedBall (0 : ℂ) (22 / 10) ⊆ Metric.closedBall (0 : ℂ) (24 / 10) := Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_20_22 : Metric.closedBall (0 : ℂ) (20 / 10) ⊆ Metric.closedBall (0 : ℂ) (22 / 10) := Metric.closedBall_subset_closedBall (by norm_num)
  have hvol_eq : ∀ r : ℝ, 0 ≤ r → (volume (Metric.closedBall (0 : ℂ) r)).toReal = Real.pi * r ^ 2 := fun r hr => by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
    change r ^ 2 * Real.pi = Real.pi * r ^ 2; ring
  have hH1_A : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10),
      (dx a w ^ 2 + dy a w ^ 2 + dx b w ^ 2 + dy b w ^ 2) ≤ C₄ := by
    refine (hDC1 a b ha hb).trans (mul_le_mul_of_nonneg_left ?_ hCdc1_pos.le)
    have hm1 := setIntegral_mono_on
      (((((continuous_pow 2).comp ha.continuous).add ((continuous_pow 2).comp hb.continuous)).add
        ((continuous_pow 2).comp ((contDiff_dx hb).continuous.sub (contDiff_dy ha).continuous)) |>.add
        ((continuous_pow 2).comp ((contDiff_dx ha).continuous.add (contDiff_dy hb).continuous))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (22 / 10)))
      (integrableOn_const (C := 2 * A_max ^ 2 + M_B ^ 2) (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := 22 / 10)).ne)
      measurableSet_closedBall fun w hw => by
        obtain ⟨ha', hb'⟩ := hAb w (hsub_22_24 hw)
        have hbb := hBbd w hw
        have hd0 := hdiv w (hsub_24_25 (hsub_22_24 hw))
        change a w ^ 2 + b w ^ 2 + (dx b w - dy a w) ^ 2 + (dx a w + dy b w) ^ 2 ≤ _
        rw [hd0]; nlinarith only [ha', abs_le.mp ha', hb', abs_le.mp hb', hbb, abs_le.mp hbb]
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_eq (22 / 10) (by norm_num)] at hm1
    dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at hm1
    change _ ≤ (2 * A_max ^ 2 + M_B ^ 2) * vol22
    rw [show vol22 = Real.pi * (22 / 10) ^ 2 from rfl]
    linarith only [hm1]
  have hH2_A : ∫ w in Metric.closedBall (0 : ℂ) (18 / 10),
      (dx (dx a) w ^ 2 + dy (dx a) w ^ 2 + dx (dx b) w ^ 2 + dy (dx b) w ^ 2) ≤ C₅ ∧
      ∫ w in Metric.closedBall (0 : ℂ) (18 / 10),
      (dx (dy a) w ^ 2 + dy (dy a) w ^ 2 + dx (dy b) w ^ 2 + dy (dy b) w ^ 2) ≤ C₅ := by
    have hdiv_x : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), dx (dx a) w + dy (dx b) w = 0 := fun w hw => by
      have hev : (fun z => dx a z + dy b z) =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hdiv
      have h0 : dx (fun z => dx a z + dy b z) w = 0 := by
        have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
          simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
        dsimp only [dx]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev htx)).trans (deriv_const 0 0)
      rw [dx_add_ ((contDiff_dx ha).differentiable smTop_ne_zero) ((contDiff_dy hb).differentiable smTop_ne_zero) w,
          dx_dy_comm hb w] at h0; exact h0
    have hdiv_y : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), dx (dy a) w + dy (dy b) w = 0 := fun w hw => by
      have hev : (fun z => dx a z + dy b z) =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hdiv
      have h0 : dy (fun z => dx a z + dy b z) w = 0 := by
        have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
          have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
        dsimp only [dy]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev hty)).trans (deriv_const 0 0)
      rw [dy_add_ ((contDiff_dx ha).differentiable smTop_ne_zero) ((contDiff_dy hb).differentiable smTop_ne_zero) w,
          ← dx_dy_comm ha w] at h0; exact h0
    constructor
    · refine (hDC2 (dx a) (dx b) (contDiff_dx ha) (contDiff_dx hb)).trans (mul_le_mul_of_nonneg_left ?_ hCdc2_pos.le)
      have heq : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10),
          (dx a w ^ 2 + dx b w ^ 2 + (dx (dx b) w - dy (dx a) w) ^ 2 + (dx (dx a) w + dy (dx b) w) ^ 2) =
          ∫ w in Metric.closedBall (0 : ℂ) (20 / 10),
          (dx a w ^ 2 + dx b w ^ 2 + dx (fun z => dx b z - dy a z) w ^ 2) :=
        setIntegral_congr_fun measurableSet_closedBall fun w hw => by
          rw [hdiv_x w (hsub_24_25 (hsub_22_24 (hsub_20_22 hw))),
              dx_sub_ ((contDiff_dx hb).differentiable smTop_ne_zero) ((contDiff_dy ha).differentiable smTop_ne_zero) w,
              dx_dy_comm ha w]; ring
      rw [heq]
      have hi1 : IntegrableOn (fun w => dx a w ^ 2 + dx b w ^ 2) (Metric.closedBall (0 : ℂ) (20 / 10)) :=
        (((continuous_pow 2).comp (contDiff_dx ha).continuous).add ((continuous_pow 2).comp (contDiff_dx hb).continuous)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10))
      have hi2 : IntegrableOn (fun w => dx (fun z => dx b z - dy a z) w ^ 2) (Metric.closedBall (0 : ℂ) (20 / 10)) :=
        ((continuous_pow 2).comp (contDiff_dx ((contDiff_dx hb).sub (contDiff_dy ha))).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10))
      rw [integral_add hi1 hi2]
      have h1' : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), (dx a w ^ 2 + dx b w ^ 2) ≤ C₄ :=
        (setIntegral_mono_on hi1
          ((((continuous_pow 2).comp (contDiff_dx ha).continuous).add ((continuous_pow 2).comp (contDiff_dy ha).continuous) |>.add
            ((continuous_pow 2).comp (contDiff_dx hb).continuous) |>.add ((continuous_pow 2).comp (contDiff_dy hb).continuous)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10)))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply, Function.comp_apply]; nlinarith only [sq_nonneg (dy a w), sq_nonneg (dy b w)]).trans hH1_A
      have h2' : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), dx (fun z => dx b z - dy a z) w ^ 2 ≤ C₁ :=
        (setIntegral_mono_on hi2
          (((continuous_pow 2).comp (contDiff_dx ((contDiff_dx hb).sub (contDiff_dy ha))).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10)) |>.add
           (((continuous_pow 2).comp (contDiff_dy ((contDiff_dx hb).sub (contDiff_dy ha))).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10))))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply, Function.comp_apply]; nlinarith only [sq_nonneg (dy (fun z => dx b z - dy a z) w)]).trans hBgrad
      linarith only [h1', h2']
    · refine (hDC2 (dy a) (dy b) (contDiff_dy ha) (contDiff_dy hb)).trans (mul_le_mul_of_nonneg_left ?_ hCdc2_pos.le)
      have heq : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10),
          (dy a w ^ 2 + dy b w ^ 2 + (dx (dy b) w - dy (dy a) w) ^ 2 + (dx (dy a) w + dy (dy b) w) ^ 2) =
          ∫ w in Metric.closedBall (0 : ℂ) (20 / 10),
          (dy a w ^ 2 + dy b w ^ 2 + dy (fun z => dx b z - dy a z) w ^ 2) :=
        setIntegral_congr_fun measurableSet_closedBall fun w hw => by
          rw [hdiv_y w (hsub_24_25 (hsub_22_24 (hsub_20_22 hw))),
              dy_sub_ ((contDiff_dx hb).differentiable smTop_ne_zero) ((contDiff_dy ha).differentiable smTop_ne_zero) w,
              ← dx_dy_comm hb w]; ring
      rw [heq]
      have hi1 : IntegrableOn (fun w => dy a w ^ 2 + dy b w ^ 2) (Metric.closedBall (0 : ℂ) (20 / 10)) :=
        (((continuous_pow 2).comp (contDiff_dy ha).continuous).add ((continuous_pow 2).comp (contDiff_dy hb).continuous)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10))
      have hi2 : IntegrableOn (fun w => dy (fun z => dx b z - dy a z) w ^ 2) (Metric.closedBall (0 : ℂ) (20 / 10)) :=
        ((continuous_pow 2).comp (contDiff_dy ((contDiff_dx hb).sub (contDiff_dy ha))).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10))
      rw [integral_add hi1 hi2]
      have h1' : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), (dy a w ^ 2 + dy b w ^ 2) ≤ C₄ :=
        (setIntegral_mono_on hi1
          ((((continuous_pow 2).comp (contDiff_dx ha).continuous).add ((continuous_pow 2).comp (contDiff_dy ha).continuous) |>.add
            ((continuous_pow 2).comp (contDiff_dx hb).continuous) |>.add ((continuous_pow 2).comp (contDiff_dy hb).continuous)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10)))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply, Function.comp_apply]; nlinarith only [sq_nonneg (dx a w), sq_nonneg (dx b w)]).trans hH1_A
      have h2' : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), dy (fun z => dx b z - dy a z) w ^ 2 ≤ C₁ :=
        (setIntegral_mono_on hi2
          (((continuous_pow 2).comp (contDiff_dx ((contDiff_dx hb).sub (contDiff_dy ha))).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10)) |>.add
           (((continuous_pow 2).comp (contDiff_dy ((contDiff_dx hb).sub (contDiff_dy ha))).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (20 / 10))))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply, Function.comp_apply]; nlinarith only [sq_nonneg (dx (fun z => dx b z - dy a z) w)]).trans hBgrad
      linarith only [h1', h2']
  exact ⟨hH1_A, hH2_A.1, hH2_A.2⟩

private lemma boot_h2_pde {A_max C_h2b C₂ Q2 s : ℝ} {p q a b : ℂ → ℝ}
    (hs : s = 1 ∨ s = -1)
    (hCh2b_pos : 0 < C_h2b)
    (hH2b : ∀ f : ℂ → ℝ, ContDiff ℝ smTop f →
      ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (dx (dx f) w ^ 2 + dx (dy f) w ^ 2 + dy (dy f) w ^ 2) ≤
        C_h2b * ∫ w in Metric.closedBall (0 : ℂ) (24 / 10),
          (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2 + (dx (dx f) w + dy (dy f) w) ^ 2))
    (hQ2 : Q2 = C_h2b * (Real.pi * (24 / 10) ^ 2 + C₂ +
      (24 * A_max ^ 2 * C₂ + (3 * (2 * A_max ^ 2) ^ 2 + 1) * (Real.pi * (24 / 10) ^ 2))))
    (hp : ContDiff ℝ smTop p) (hq : ContDiff ℝ smTop q)
    (hnorm : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), p w ^ 2 + q w ^ 2 ≤ 1)
    (hAb : ∀ w ∈ Metric.closedBall (0 : ℂ) (24 / 10), |a w| ≤ A_max ∧ |b w| ≤ A_max)
    (hgrad : ∫ w in Metric.closedBall (0 : ℂ) (24 / 10),
      (dx p w ^ 2 + dy p w ^ 2 + dx q w ^ 2 + dy q w ^ 2) ≤ C₂)
    (hpde_p : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
      dx (dx p) w + dy (dy p) w =
        s * 2 * (a w * dx q w + b w * dy q w) + (a w ^ 2 + b w ^ 2) * p w -
        (1 / 2) * (1 - p w ^ 2 - q w ^ 2) * p w) :
    ∫ w in Metric.closedBall (0 : ℂ) (18 / 10),
      (dx (dx p) w ^ 2 + dx (dy p) w ^ 2 + dy (dy p) w ^ 2) ≤ Q2 := by
  have hsub_24_25 : Metric.closedBall (0 : ℂ) (24 / 10) ⊆ Metric.ball (0 : ℂ) (5 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hvol_eq : (volume (Metric.closedBall (0 : ℂ) (24 / 10))).toReal = Real.pi * (24 / 10) ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal]
    change (24 / 10 : ℝ) ^ 2 * Real.pi = Real.pi * (24 / 10) ^ 2; ring
  rw [hQ2]
  refine (hH2b p hp).trans (mul_le_mul_of_nonneg_left ?_ hCh2b_pos.le)
  have hpt : ∀ w ∈ Metric.closedBall (0 : ℂ) (24 / 10),
      (dx (dx p) w + dy (dy p) w) ^ 2 ≤
        24 * A_max ^ 2 * (dx q w ^ 2 + dy q w ^ 2) + (3 * (2 * A_max ^ 2) ^ 2 + 1) := fun w hw => by
    rw [hpde_p w (hsub_24_25 hw)]
    have hn := hnorm w (hsub_24_25 hw)
    have hp2 : p w ^ 2 ≤ 1 := by linarith only [hn, sq_nonneg (q w)]
    have h1pq : (1 - p w ^ 2 - q w ^ 2) ^ 2 ≤ 1 := by nlinarith only [hn, sq_nonneg (p w), sq_nonneg (q w)]
    obtain ⟨ha', hb'⟩ := hAb w hw
    have ha2 : a w ^ 2 ≤ A_max ^ 2 := by nlinarith only [ha', abs_le.mp ha']
    have hb2 : b w ^ 2 ≤ A_max ^ 2 := by nlinarith only [hb', abs_le.mp hb']
    have hcs3 : ∀ x y z : ℝ, (x + y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
      nlinarith only [sq_nonneg (x - y), sq_nonneg (x + z), sq_nonneg (y + z)]
    have h0 := hcs3 (s * 2 * (a w * dx q w + b w * dy q w)) ((a w ^ 2 + b w ^ 2) * p w)
      ((1 / 2) * (1 - p w ^ 2 - q w ^ 2) * p w)
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h1 : (s * 2 * (a w * dx q w + b w * dy q w)) ^ 2 ≤ 8 * A_max ^ 2 * (dx q w ^ 2 + dy q w ^ 2) := by
      have hsq : (a w * dx q w + b w * dy q w) ^ 2 ≤ 2 * (a w ^ 2 * dx q w ^ 2 + b w ^ 2 * dy q w ^ 2) := by
        nlinarith only [sq_nonneg (a w * dx q w - b w * dy q w)]
      rw [show (s * 2 * (a w * dx q w + b w * dy q w)) ^ 2 = 4 * s ^ 2 * (a w * dx q w + b w * dy q w) ^ 2 by ring,
          hs2, mul_one]
      nlinarith only [hsq, ha2, hb2, sq_nonneg (dx q w), sq_nonneg (dy q w)]
    have h2 : ((a w ^ 2 + b w ^ 2) * p w) ^ 2 ≤ (2 * A_max ^ 2) ^ 2 := by
      rw [mul_pow]; nlinarith only [ha2, hb2, hp2, sq_nonneg (a w ^ 2 + b w ^ 2), sq_nonneg A_max]
    have h3 : ((1 / 2) * (1 - p w ^ 2 - q w ^ 2) * p w) ^ 2 ≤ 1 / 4 := by
      rw [show ((1 / 2) * (1 - p w ^ 2 - q w ^ 2) * p w) ^ 2 = (1 / 4) * (1 - p w ^ 2 - q w ^ 2) ^ 2 * p w ^ 2 by ring]
      nlinarith only [h1pq, hp2, sq_nonneg (1 - p w ^ 2 - q w ^ 2)]
    linarith only [h0, h1, h2, h3]
  have hI_l : IntegrableOn (fun w => p w ^ 2 + dx p w ^ 2 + dy p w ^ 2 + (dx (dx p) w + dy (dy p) w) ^ 2) (Metric.closedBall (0 : ℂ) (24 / 10)) :=
    (((((continuous_pow 2).comp hp.continuous).add ((continuous_pow 2).comp (contDiff_dx hp).continuous)).add
      ((continuous_pow 2).comp (contDiff_dy hp).continuous)).add
      ((continuous_pow 2).comp ((contDiff_dx (contDiff_dx hp)).continuous.add (contDiff_dy (contDiff_dy hp)).continuous))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (24 / 10))
  have hI_g : IntegrableOn (fun w => dx p w ^ 2 + dy p w ^ 2 + dx q w ^ 2 + dy q w ^ 2) (Metric.closedBall (0 : ℂ) (24 / 10)) :=
    ((((continuous_pow 2).comp (contDiff_dx hp).continuous).add ((continuous_pow 2).comp (contDiff_dy hp).continuous)).add
     ((continuous_pow 2).comp (contDiff_dx hq).continuous) |>.add ((continuous_pow 2).comp (contDiff_dy hq).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (24 / 10))
  have hI_c : IntegrableOn (fun _ : ℂ => 1 + (3 * (2 * A_max ^ 2) ^ 2 + 1)) (Metric.closedBall (0 : ℂ) (24 / 10)) :=
    integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := 24 / 10)).ne
  have hm1 := setIntegral_mono_on hI_l ((hI_g.const_mul (1 + 24 * A_max ^ 2)).add hI_c) measurableSet_closedBall fun w hw => by
    have hp' := hpt w hw
    have hp2 : p w ^ 2 ≤ 1 := by linarith only [hnorm w (hsub_24_25 hw), sq_nonneg (q w)]
    dsimp only [Pi.add_apply]
    nlinarith only [hp', hp2, sq_nonneg (dx p w), sq_nonneg (dy p w), sq_nonneg (dx q w), sq_nonneg (dy q w), sq_nonneg A_max]
  have hadd1 := integral_add (hI_g.const_mul (1 + 24 * A_max ^ 2)) hI_c
  dsimp only [Pi.add_apply] at hadd1 hm1
  rw [hadd1, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, hvol_eq] at hm1
  have hvp : 0 ≤ Real.pi * (24 / 10 : ℝ) ^ 2 := by positivity
  nlinarith only [hm1, hgrad, sq_nonneg A_max, hvp]

/-- Pure-`L²` interior bootstrap: given `|u|, |v| ≤ √(u²+v²) ≤ 1`, `|a|, |b| ≤ A_max`,
    `div(a,b) = 0`, `|curl(a,b)| ≤ M_B`, `‖∇ curl(a,b)‖_{L²(2.2)} ≤ √C₁`,
    `‖∇u, ∇v‖_{L²(2.4)} ≤ √C₂`, and the real/imag GL PDEs on `ball 0 2.5`,
    we conclude `dx u 0 ^ 2 + dy u 0 ^ 2 + dx v 0 ^ 2 + dy v 0 ^ 2 ≤ C_boot`! -/
lemma mp2_interior_bootstrap {A_max M_B C₁ C₂ : ℝ}
    (hA : 0 ≤ A_max) (hMB : 0 ≤ M_B) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) :
    ∃ C_boot : ℝ, 0 < C_boot ∧
      ∀ {u v a b : ℂ → ℝ},
        ContDiff ℝ smTop u → ContDiff ℝ smTop v →
        ContDiff ℝ smTop a → ContDiff ℝ smTop b →
        (∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), u w ^ 2 + v w ^ 2 ≤ 1) →
        (∀ w ∈ Metric.closedBall (0 : ℂ) (24 / 10), |a w| ≤ A_max ∧ |b w| ≤ A_max) →
        (∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), dx a w + dy b w = 0) →
        (∀ w ∈ Metric.closedBall (0 : ℂ) (22 / 10), |dx b w - dy a w| ≤ M_B) →
        (∫ w in Metric.closedBall (0 : ℂ) (20 / 10),
          (dx (fun z => dx b z - dy a z) w ^ 2 + dy (fun z => dx b z - dy a z) w ^ 2) ≤ C₁) →
        (∫ w in Metric.closedBall (0 : ℂ) (24 / 10),
          (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) ≤ C₂) →
        (∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
          dx (dx u) w + dy (dy u) w =
            -2 * (a w * dx v w + b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
            (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w ∧
          dx (dx v) w + dy (dy v) w =
            2 * (a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
            (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w) →
        dx u 0 ^ 2 + dy u 0 ^ 2 + dx v 0 ^ 2 + dy v 0 ^ 2 ≤ C_boot := by
  obtain ⟨C_h2b, hCh2b_pos, hH2b⟩ := local_H2_bound (by norm_num : (0 : ℝ) < 18 / 10) (by norm_num : (18 / 10 : ℝ) < 24 / 10)
  obtain ⟨C_dc1, hCdc1_pos, hDC1⟩ := local_divcurl_bound (by norm_num : (0 : ℝ) < 20 / 10) (by norm_num : (20 / 10 : ℝ) < 22 / 10)
  obtain ⟨C_dc2, hCdc2_pos, hDC2⟩ := local_divcurl_bound (by norm_num : (0 : ℝ) < 18 / 10) (by norm_num : (18 / 10 : ℝ) < 20 / 10)
  obtain ⟨C_h2c, hCh2c_pos, hH2c⟩ := local_H2_bound (by norm_num : (0 : ℝ) < 8 / 10) (by norm_num : (8 / 10 : ℝ) < 12 / 10)
  let vol24 : ℝ := Real.pi * (24 / 10) ^ 2
  let vol22 : ℝ := Real.pi * (22 / 10) ^ 2
  let rhs_lap : ℝ := 24 * A_max ^ 2 * C₂ + (3 * (2 * A_max ^ 2) ^ 2 + 1) * vol24
  let Q2 : ℝ := C_h2b * (vol24 + C₂ + rhs_lap)
  let C₄ : ℝ := C_dc1 * ((2 * A_max ^ 2 + M_B ^ 2) * vol22)
  let C₅ : ℝ := C_dc2 * (C₄ + C₁)
  let L4_u : ℝ := 4 * (C₂ + Q2) ^ 2
  let L4_a : ℝ := 4 * (C₄ + C₅) ^ 2
  let rhs_dl : ℝ := 4 * (8 * (L4_a + L4_u) + 8 * A_max ^ 2 * Q2 + 8 * A_max ^ 2 * C₄ +
    (4 * (2 * A_max ^ 2) ^ 2 + 9) * C₂)
  let H3 : ℝ := C_h2c * (C₂ + Q2 + rhs_dl)
  let S_bd : ℝ := 4 * (C₂ + Q2 + H3)
  refine ⟨4 * S_bd + 1, by positivity, ?_⟩
  intro u v a b hu hv ha hb hnorm hAb hdiv hBbd hBgrad hgradU hpde
  have hsub_24_25 : Metric.closedBall (0 : ℂ) (24 / 10) ⊆ Metric.ball (0 : ℂ) (5 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hsub_22_24 : Metric.closedBall (0 : ℂ) (22 / 10) ⊆ Metric.closedBall (0 : ℂ) (24 / 10) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_20_22 : Metric.closedBall (0 : ℂ) (20 / 10) ⊆ Metric.closedBall (0 : ℂ) (22 / 10) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_18_20 : Metric.closedBall (0 : ℂ) (18 / 10) ⊆ Metric.closedBall (0 : ℂ) (20 / 10) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_18_24 : Metric.closedBall (0 : ℂ) (18 / 10) ⊆ Metric.closedBall (0 : ℂ) (24 / 10) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_12_18 : Metric.closedBall (0 : ℂ) (12 / 10) ⊆ Metric.closedBall (0 : ℂ) (18 / 10) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_08_12 : Metric.closedBall (0 : ℂ) (8 / 10) ⊆ Metric.closedBall (0 : ℂ) (12 / 10) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_08_18 : Metric.closedBall (0 : ℂ) (8 / 10) ⊆ Metric.closedBall (0 : ℂ) (18 / 10) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hsub_12_24 : Metric.closedBall (0 : ℂ) (12 / 10) ⊆ Metric.closedBall (0 : ℂ) (24 / 10) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hvol_eq : ∀ r : ℝ, 0 ≤ r → (volume (Metric.closedBall (0 : ℂ) r)).toReal = Real.pi * r ^ 2 := fun r hr => by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
    change r ^ 2 * Real.pi = Real.pi * r ^ 2; ring
  -- Helper: pointwise bound on `(Δ u)²` and `(Δ v)²` on `closedBall 0 2.4`.
  have hgrad_vu24 : ∫ w in Metric.closedBall (0 : ℂ) (24 / 10),
      (dx v w ^ 2 + dy v w ^ 2 + dx u w ^ 2 + dy u w ^ 2) ≤ C₂ := by
    convert hgradU using 2; ext w; ring
  have hH2_u := boot_h2_pde (A_max := A_max) (C_h2b := C_h2b) (C₂ := C₂) (Q2 := Q2) (s := -1)
    (Or.inr rfl) hCh2b_pos hH2b rfl hu hv hnorm hAb hgradU
    (fun w hw => by have h := (hpde w hw).1; linarith only [h])
  have hH2_v := boot_h2_pde (A_max := A_max) (C_h2b := C_h2b) (C₂ := C₂) (Q2 := Q2) (s := 1)
    (Or.inl rfl) hCh2b_pos hH2b rfl hv hu
    (fun w hw => by linarith only [hnorm w hw]) hAb hgrad_vu24
    (fun w hw => by have h := (hpde w hw).2; linarith only [h])
  have hA_all := boot_h2_A hCdc1_pos hCdc2_pos hDC1 hDC2 ha hb hAb hdiv hBbd hBgrad
  have hH1_A : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10), (dx a w ^ 2 + dy a w ^ 2 + dx b w ^ 2 + dy b w ^ 2) ≤ C₄ := hA_all.1
  have hH2_A : ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (dx (dx a) w ^ 2 + dy (dx a) w ^ 2 + dx (dx b) w ^ 2 + dy (dx b) w ^ 2) ≤ C₅ ∧
      ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (dx (dy a) w ^ 2 + dy (dy a) w ^ 2 + dx (dy b) w ^ 2 + dy (dy b) w ^ 2) ≤ C₅ := ⟨hA_all.2.1, hA_all.2.2⟩
  -- `L⁴` bounds on `closedBall 0 1.2 ⊆ [-1.2, 1.2]² ⊆ closedBall 0 1.8`!
  let R12 : Set ℂ := {w : ℂ | w.re ∈ Set.Icc (-(12 / 10 : ℝ)) (12 / 10) ∧ w.im ∈ Set.Icc (-(12 / 10 : ℝ)) (12 / 10)}
  have h12_sub : Metric.closedBall (0 : ℂ) (12 / 10) ⊆ R12 := fun w hw => by
    have hn : ‖w‖ ≤ 12 / 10 := by simpa [Metric.mem_closedBall] using hw
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm w).trans hn), abs_le.mp ((Complex.abs_im_le_norm w).trans hn)⟩
  have hL4_of : ∀ (f : ℂ → ℝ) (B : ℝ), ContDiff ℝ smTop f →
      (∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2) ≤ B) →
      ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), f w ^ 4 ≤ 4 * B ^ 2 := fun f B hf hB => by
    have hnn_int : 0 ≤ ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (f w ^ 2 + dx f w ^ 2 + dy f w ^ 2) :=
      setIntegral_nonneg measurableSet_closedBall fun _ _ => by positivity
    have h1 : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), f w ^ 4 ≤ ∫ w in R12, f w ^ 4 :=
      setIntegral_mono_set (((continuous_pow 4).comp hf.continuous).continuousOn.integrableOn_compact
        (by
          have : R12 ⊆ Metric.closedBall (0 : ℂ) (18 / 10) := fun w hw => by
            simp only [Metric.mem_closedBall, dist_zero_right]
            have hns : ‖w‖ ^ 2 ≤ (18 / 10 : ℝ) ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              nlinarith only [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
            nlinarith only [hns, norm_nonneg w]
          exact (isCompact_closedBall (0 : ℂ) (18 / 10)).of_isClosed_subset
            ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)) this))
        (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall h12_sub)
    have h2 := complex_rect_L4_le (r := 12 / 10) (R := 18 / 10) (by norm_num) (by norm_num) (by norm_num) hf
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn_int hB 2) (by norm_num)))
  -- Helper: bound `∫_{18/10} (f² + f_x² + f_y²)` for `f ∈ {dx u, dy u, dx v, dy v}` and `{dx a, dy a, dx b, dy b}`
  have hint_add3 : ∀ {s : Set ℂ} {f g h : ℂ → ℝ}, IntegrableOn f s → IntegrableOn g s → IntegrableOn h s →
      ∫ w in s, (f w + g w + h w) = (∫ w in s, f w) + (∫ w in s, g w) + (∫ w in s, h w) := fun hf hg hh => by
    have a1 := integral_add hf hg
    have a2 := integral_add (hf.add hg) hh
    dsimp only [Pi.add_apply] at a1 a2; linarith only [a1, a2]
  have hcont_i2 : ∀ (r : ℝ) (f : ℂ → ℝ), Continuous f → IntegrableOn (fun w => f w ^ 2) (Metric.closedBall (0 : ℂ) r) :=
    fun r f hf => ((continuous_pow 2).comp hf).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
  have hsub_u_18 : ∀ (g : ℂ → ℝ) (h0 : ContDiff ℝ smTop g) (h1 : g = dx u ∨ g = dy u ∨ g = dx v ∨ g = dy v),
      ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (g w ^ 2 + dx g w ^ 2 + dy g w ^ 2) ≤ C₂ + Q2 := fun g hgc hg => by
    have hI_g := hcont_i2 (18 / 10) g hgc.continuous
    have hI_gx := hcont_i2 (18 / 10) (dx g) (contDiff_dx hgc).continuous
    have hI_gy := hcont_i2 (18 / 10) (dy g) (contDiff_dy hgc).continuous
    rw [hint_add3 hI_g hI_gx hI_gy]
    have hpart_grad : ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), g w ^ 2 ≤ C₂ := by
      have hI_all : IntegrableOn (fun w => dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) (Metric.closedBall (0 : ℂ) (24 / 10)) :=
        (((hcont_i2 (24 / 10) (dx u) (contDiff_dx hu).continuous).add (hcont_i2 (24 / 10) (dy u) (contDiff_dy hu).continuous)).add
         (hcont_i2 (24 / 10) (dx v) (contDiff_dx hv).continuous) |>.add (hcont_i2 (24 / 10) (dy v) (contDiff_dy hv).continuous))
      have hm1 := setIntegral_mono_set hI_all (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hsub_18_24)
      have hm2 := setIntegral_mono_on hI_g (hI_all.mono_set hsub_18_24) measurableSet_closedBall fun w _ => by
        rcases hg with rfl | rfl | rfl | rfl <;> nlinarith only [sq_nonneg (dx u w), sq_nonneg (dy u w), sq_nonneg (dx v w), sq_nonneg (dy v w)]
      linarith only [hm1, hm2, hgradU]
    have hpart_h2 : (∫ w in Metric.closedBall (0 : ℂ) (18 / 10), dx g w ^ 2) +
        (∫ w in Metric.closedBall (0 : ℂ) (18 / 10), dy g w ^ 2) ≤ Q2 := by
      rw [← integral_add hI_gx hI_gy]
      rcases hg with rfl | rfl | rfl | rfl
      · exact (setIntegral_mono_on (hI_gx.add hI_gy)
          ((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hu)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hu)).continuous) |>.add
           (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hu)).continuous))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; rw [← dx_dy_comm hu w]; nlinarith only [sq_nonneg (dy (dy u) w)]).trans hH2_u
      · exact (setIntegral_mono_on (hI_gx.add hI_gy)
          ((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hu)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hu)).continuous) |>.add
           (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hu)).continuous))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; nlinarith only [sq_nonneg (dx (dx u) w)]).trans hH2_u
      · exact (setIntegral_mono_on (hI_gx.add hI_gy)
          ((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hv)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hv)).continuous) |>.add
           (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hv)).continuous))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; rw [← dx_dy_comm hv w]; nlinarith only [sq_nonneg (dy (dy v) w)]).trans hH2_v
      · exact (setIntegral_mono_on (hI_gx.add hI_gy)
          ((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hv)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hv)).continuous) |>.add
           (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hv)).continuous))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; nlinarith only [sq_nonneg (dx (dx v) w)]).trans hH2_v
    linarith only [hpart_grad, hpart_h2]
  have hsub_a_18 : ∀ (g : ℂ → ℝ) (h0 : ContDiff ℝ smTop g) (h1 : g = dx a ∨ g = dy a ∨ g = dx b ∨ g = dy b),
      ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), (g w ^ 2 + dx g w ^ 2 + dy g w ^ 2) ≤ C₄ + C₅ := fun g hgc hg => by
    have hI_g := hcont_i2 (18 / 10) g hgc.continuous
    have hI_gx := hcont_i2 (18 / 10) (dx g) (contDiff_dx hgc).continuous
    have hI_gy := hcont_i2 (18 / 10) (dy g) (contDiff_dy hgc).continuous
    rw [hint_add3 hI_g hI_gx hI_gy]
    have hp1 : ∫ w in Metric.closedBall (0 : ℂ) (18 / 10), g w ^ 2 ≤ C₄ := by
      have hI_all : IntegrableOn (fun w => dx a w ^ 2 + dy a w ^ 2 + dx b w ^ 2 + dy b w ^ 2) (Metric.closedBall (0 : ℂ) (20 / 10)) :=
        (((hcont_i2 (20 / 10) (dx a) (contDiff_dx ha).continuous).add (hcont_i2 (20 / 10) (dy a) (contDiff_dy ha).continuous)).add
         (hcont_i2 (20 / 10) (dx b) (contDiff_dx hb).continuous) |>.add (hcont_i2 (20 / 10) (dy b) (contDiff_dy hb).continuous))
      have hm1 := setIntegral_mono_set hI_all (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hsub_18_20)
      have hm2 := setIntegral_mono_on hI_g (hI_all.mono_set hsub_18_20) measurableSet_closedBall fun w _ => by
        rcases hg with rfl | rfl | rfl | rfl <;> nlinarith only [sq_nonneg (dx a w), sq_nonneg (dy a w), sq_nonneg (dx b w), sq_nonneg (dy b w)]
      linarith only [hm1, hm2, hH1_A]
    have hp2 : (∫ w in Metric.closedBall (0 : ℂ) (18 / 10), dx g w ^ 2) +
        (∫ w in Metric.closedBall (0 : ℂ) (18 / 10), dy g w ^ 2) ≤ C₅ := by
      rw [← integral_add hI_gx hI_gy]
      rcases hg with rfl | rfl | rfl | rfl
      · exact (setIntegral_mono_on (hI_gx.add hI_gy)
          ((((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx ha)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dx ha)).continuous)).add
            (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hb)).continuous)).add (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dx hb)).continuous))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; nlinarith only [sq_nonneg (dx (dx b) w), sq_nonneg (dy (dx b) w)]).trans hH2_A.1
      · exact (setIntegral_mono_on (hI_gx.add hI_gy)
          ((((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy ha)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy ha)).continuous)).add
            (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hb)).continuous)).add (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hb)).continuous))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; nlinarith only [sq_nonneg (dx (dy b) w), sq_nonneg (dy (dy b) w)]).trans hH2_A.2
      · exact (setIntegral_mono_on (hI_gx.add hI_gy)
          ((((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx ha)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dx ha)).continuous)).add
            (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hb)).continuous)).add (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dx hb)).continuous))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; nlinarith only [sq_nonneg (dx (dx a) w), sq_nonneg (dy (dx a) w)]).trans hH2_A.1
      · exact (setIntegral_mono_on (hI_gx.add hI_gy)
          ((((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy ha)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy ha)).continuous)).add
            (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hb)).continuous)).add (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hb)).continuous))
          measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; nlinarith only [sq_nonneg (dx (dy a) w), sq_nonneg (dy (dy a) w)]).trans hH2_A.2
    linarith only [hp1, hp2]
  have hL4_ux := hL4_of (dx u) (C₂ + Q2) (contDiff_dx hu) (hsub_u_18 _ (contDiff_dx hu) (Or.inl rfl))
  have hL4_uy := hL4_of (dy u) (C₂ + Q2) (contDiff_dy hu) (hsub_u_18 _ (contDiff_dy hu) (Or.inr (Or.inl rfl)))
  have hL4_vx := hL4_of (dx v) (C₂ + Q2) (contDiff_dx hv) (hsub_u_18 _ (contDiff_dx hv) (Or.inr (Or.inr (Or.inl rfl))))
  have hL4_vy := hL4_of (dy v) (C₂ + Q2) (contDiff_dy hv) (hsub_u_18 _ (contDiff_dy hv) (Or.inr (Or.inr (Or.inr rfl))))
  have hL4_ax := hL4_of (dx a) (C₄ + C₅) (contDiff_dx ha) (hsub_a_18 _ (contDiff_dx ha) (Or.inl rfl))
  have hL4_ay := hL4_of (dy a) (C₄ + C₅) (contDiff_dy ha) (hsub_a_18 _ (contDiff_dy ha) (Or.inr (Or.inl rfl)))
  have hL4_bx := hL4_of (dx b) (C₄ + C₅) (contDiff_dx hb) (hsub_a_18 _ (contDiff_dx hb) (Or.inr (Or.inr (Or.inl rfl))))
  have hL4_by := hL4_of (dy b) (C₄ + C₅) (contDiff_dy hb) (hsub_a_18 _ (contDiff_dy hb) (Or.inr (Or.inr (Or.inr rfl))))
  -- Reusable pointwise + integral bound for `Δ(∂_j p)` where `Δ p = s * 2 (a q_x + b q_y) + (a²+b²) p - (1/2)(1 - p² - q²) p`!
  have hlap_step := boot_lap_step (C₂ := C₂) (Q2 := Q2) (L4_u := L4_u) (rhs_dl := rhs_dl) (H3 := H3)
    hCh2c_pos hH2c rfl rfl ha hb hAb hH1_A hL4_ax hL4_ay hL4_bx hL4_by
  -- Apply `hlap_step` and `complex_sobolev_zero_le` to all 4 components `dx u, dy u, dx v, dy v`!
  have hL4_uu : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx u w ^ 4 + dy u w ^ 4) ≤ 2 * L4_u := by
    have h1 : IntegrableOn (fun w => dx u w ^ 4) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
      ((continuous_pow 4).comp (contDiff_dx hu).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10))
    have h2 : IntegrableOn (fun w => dy u w ^ 4) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
      ((continuous_pow 4).comp (contDiff_dy hu).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10))
    have s1 := integral_add h1 h2; linarith only [s1, hL4_ux, hL4_uy]
  have hL4_vv : ∫ w in Metric.closedBall (0 : ℂ) (12 / 10), (dx v w ^ 4 + dy v w ^ 4) ≤ 2 * L4_u := by
    have h1 : IntegrableOn (fun w => dx v w ^ 4) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
      ((continuous_pow 4).comp (contDiff_dx hv).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10))
    have h2 : IntegrableOn (fun w => dy v w ^ 4) (Metric.closedBall (0 : ℂ) (12 / 10)) :=
      ((continuous_pow 4).comp (contDiff_dy hv).continuous).continuousOn.integrableOn_compact (isCompact_closedBall 0 (12 / 10))
    have s1 := integral_add h1 h2; linarith only [s1, hL4_vx, hL4_vy]
  have hgrad_vu : ∫ w in Metric.closedBall (0 : ℂ) (24 / 10), (dx v w ^ 2 + dy v w ^ 2 + dx u w ^ 2 + dy u w ^ 2) ≤ C₂ := by
    convert hgradU using 2; ext w; ring
  have h3_ux := hlap_step (-1) (Or.inr rfl) true u v hu hv hnorm
    (fun w hw => by have h := (hpde w hw).1; linarith only [h]) hH2_u hH2_v hgradU hL4_vv
  have h3_uy := hlap_step (-1) (Or.inr rfl) false u v hu hv hnorm
    (fun w hw => by have h := (hpde w hw).1; linarith only [h]) hH2_u hH2_v hgradU hL4_vv
  have h3_vx := hlap_step 1 (Or.inl rfl) true v u hv hu
    (fun w hw => by linarith only [hnorm w hw])
    (fun w hw => by have h := (hpde w hw).2; linarith only [h]) hH2_v hH2_u hgrad_vu hL4_uu
  have h3_vy := hlap_step 1 (Or.inl rfl) false v u hv hu
    (fun w hw => by linarith only [hnorm w hw])
    (fun w hw => by have h := (hpde w hw).2; linarith only [h]) hH2_v hH2_u hgrad_vu hL4_uu
  change ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx (dx u)) w ^ 2 + dx (dy (dx u)) w ^ 2 + dy (dy (dx u)) w ^ 2) ≤ H3 at h3_ux
  change ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx (dy u)) w ^ 2 + dx (dy (dy u)) w ^ 2 + dy (dy (dy u)) w ^ 2) ≤ H3 at h3_uy
  change ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx (dx v)) w ^ 2 + dx (dy (dx v)) w ^ 2 + dy (dy (dx v)) w ^ 2) ≤ H3 at h3_vx
  change ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx (dy v)) w ^ 2 + dx (dy (dy v)) w ^ 2 + dy (dy (dy v)) w ^ 2) ≤ H3 at h3_vy
  have hsob_of : ∀ (g : ℂ → ℝ), ContDiff ℝ smTop g →
      (∫ w in Metric.closedBall (0 : ℂ) (8 / 10), g w ^ 2 ≤ C₂) →
      (∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx g w ^ 2 + dy g w ^ 2) ≤ Q2) →
      (∫ w in Metric.closedBall (0 : ℂ) (8 / 10), dx (dy g) w ^ 2 ≤ H3) →
      g 0 ^ 2 ≤ S_bd := fun g hgc b0 b1 b2 => by
    have hs := complex_sobolev_zero_le (r := 1 / 2) (R := 8 / 10) le_rfl (by norm_num) (by norm_num) hgc
    have i0 := hcont_i2 (8 / 10) g hgc.continuous
    have ix := hcont_i2 (8 / 10) (dx g) (contDiff_dx hgc).continuous
    have iy := hcont_i2 (8 / 10) (dy g) (contDiff_dy hgc).continuous
    have ixy := hcont_i2 (8 / 10) (dx (dy g)) (contDiff_dx (contDiff_dy hgc)).continuous
    have s1 := integral_add ((i0.add ix).add iy) ixy
    have s2 := integral_add (i0.add ix) iy
    have s3 := integral_add i0 ix
    have s4 := integral_add ix iy
    dsimp only [Pi.add_apply] at s1 s2 s3 s4
    change g 0 ^ 2 ≤ 4 * (C₂ + Q2 + H3); linarith only [hs, s1, s2, s3, s4, b0, b1, b2]
  have hI_grad24 : IntegrableOn (fun w => dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) (Metric.closedBall (0 : ℂ) (24 / 10)) :=
    ((((hcont_i2 (24 / 10) (dx u) (contDiff_dx hu).continuous).add (hcont_i2 (24 / 10) (dy u) (contDiff_dy hu).continuous)).add
      (hcont_i2 (24 / 10) (dx v) (contDiff_dx hv).continuous)).add (hcont_i2 (24 / 10) (dy v) (contDiff_dy hv).continuous))
  have hI_grad08 : IntegrableOn (fun w => dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) (Metric.closedBall (0 : ℂ) (8 / 10)) :=
    hI_grad24.mono_set (Metric.closedBall_subset_closedBall (by norm_num))
  have hgrad08_le : ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) ≤ C₂ :=
    (setIntegral_mono_set hI_grad24 (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall (by norm_num)))).trans hgradU
  have hH2_08_u : ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx u) w ^ 2 + dx (dy u) w ^ 2 + dy (dy u) w ^ 2) ≤ Q2 :=
    (setIntegral_mono_set
      (((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hu)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hu)).continuous)).add
       (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hu)).continuous))
      (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; positivity) (Filter.Eventually.of_forall hsub_08_18)).trans hH2_u
  have hH2_08_v : ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx v) w ^ 2 + dx (dy v) w ^ 2 + dy (dy v) w ^ 2) ≤ Q2 :=
    (setIntegral_mono_set
      (((hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dx hv)).continuous).add (hcont_i2 (18 / 10) _ (contDiff_dx (contDiff_dy hv)).continuous)).add
       (hcont_i2 (18 / 10) _ (contDiff_dy (contDiff_dy hv)).continuous))
      (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; positivity) (Filter.Eventually.of_forall hsub_08_18)).trans hH2_v
  have hI_H2u : IntegrableOn (fun w => dx (dx u) w ^ 2 + dx (dy u) w ^ 2 + dy (dy u) w ^ 2) (Metric.closedBall (0 : ℂ) (8 / 10)) :=
    ((hcont_i2 (8 / 10) _ (contDiff_dx (contDiff_dx hu)).continuous).add (hcont_i2 (8 / 10) _ (contDiff_dx (contDiff_dy hu)).continuous)).add
      (hcont_i2 (8 / 10) _ (contDiff_dy (contDiff_dy hu)).continuous)
  have hI_H2v : IntegrableOn (fun w => dx (dx v) w ^ 2 + dx (dy v) w ^ 2 + dy (dy v) w ^ 2) (Metric.closedBall (0 : ℂ) (8 / 10)) :=
    ((hcont_i2 (8 / 10) _ (contDiff_dx (contDiff_dx hv)).continuous).add (hcont_i2 (8 / 10) _ (contDiff_dx (contDiff_dy hv)).continuous)).add
      (hcont_i2 (8 / 10) _ (contDiff_dy (contDiff_dy hv)).continuous)
  have h3_xy : ∀ (g : ℂ → ℝ), ContDiff ℝ smTop g →
      (∫ w in Metric.closedBall (0 : ℂ) (8 / 10), (dx (dx g) w ^ 2 + dx (dy g) w ^ 2 + dy (dy g) w ^ 2) ≤ H3) →
      ∫ w in Metric.closedBall (0 : ℂ) (8 / 10), dx (dy g) w ^ 2 ≤ H3 := fun g hgc hg3 =>
    (setIntegral_mono_on (hcont_i2 (8 / 10) (dx (dy g)) (contDiff_dx (contDiff_dy hgc)).continuous)
      (((hcont_i2 (8 / 10) (dx (dx g)) (contDiff_dx (contDiff_dx hgc)).continuous).add
        (hcont_i2 (8 / 10) (dx (dy g)) (contDiff_dx (contDiff_dy hgc)).continuous)).add
       (hcont_i2 (8 / 10) (dy (dy g)) (contDiff_dy (contDiff_dy hgc)).continuous))
      measurableSet_closedBall fun w _ => by
        dsimp only [Pi.add_apply]
        linarith only [sq_nonneg (dx (dx g) w), sq_nonneg (dy (dy g) w)]).trans hg3
  have hf_ux := hsob_of (dx u) (contDiff_dx hu)
    ((setIntegral_mono_on (hcont_i2 (8 / 10) (dx u) (contDiff_dx hu).continuous) hI_grad08
      measurableSet_closedBall fun w _ => by linarith only [sq_nonneg (dy u w), sq_nonneg (dx v w), sq_nonneg (dy v w)]).trans hgrad08_le)
    ((setIntegral_mono_on ((hcont_i2 (8 / 10) (dx (dx u)) (contDiff_dx (contDiff_dx hu)).continuous).add (hcont_i2 (8 / 10) (dy (dx u)) (contDiff_dy (contDiff_dx hu)).continuous))
      hI_H2u measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; rw [← dx_dy_comm hu w]; linarith only [sq_nonneg (dy (dy u) w)]).trans hH2_08_u)
    (h3_xy (dx u) (contDiff_dx hu) h3_ux)
  have hf_uy := hsob_of (dy u) (contDiff_dy hu)
    ((setIntegral_mono_on (hcont_i2 (8 / 10) (dy u) (contDiff_dy hu).continuous) hI_grad08
      measurableSet_closedBall fun w _ => by linarith only [sq_nonneg (dx u w), sq_nonneg (dx v w), sq_nonneg (dy v w)]).trans hgrad08_le)
    ((setIntegral_mono_on ((hcont_i2 (8 / 10) (dx (dy u)) (contDiff_dx (contDiff_dy hu)).continuous).add (hcont_i2 (8 / 10) (dy (dy u)) (contDiff_dy (contDiff_dy hu)).continuous))
      hI_H2u measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; linarith only [sq_nonneg (dx (dx u) w)]).trans hH2_08_u)
    (h3_xy (dy u) (contDiff_dy hu) h3_uy)
  have hf_vx := hsob_of (dx v) (contDiff_dx hv)
    ((setIntegral_mono_on (hcont_i2 (8 / 10) (dx v) (contDiff_dx hv).continuous) hI_grad08
      measurableSet_closedBall fun w _ => by linarith only [sq_nonneg (dx u w), sq_nonneg (dy u w), sq_nonneg (dy v w)]).trans hgrad08_le)
    ((setIntegral_mono_on ((hcont_i2 (8 / 10) (dx (dx v)) (contDiff_dx (contDiff_dx hv)).continuous).add (hcont_i2 (8 / 10) (dy (dx v)) (contDiff_dy (contDiff_dx hv)).continuous))
      hI_H2v measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; rw [← dx_dy_comm hv w]; linarith only [sq_nonneg (dy (dy v) w)]).trans hH2_08_v)
    (h3_xy (dx v) (contDiff_dx hv) h3_vx)
  have hf_vy := hsob_of (dy v) (contDiff_dy hv)
    ((setIntegral_mono_on (hcont_i2 (8 / 10) (dy v) (contDiff_dy hv).continuous) hI_grad08
      measurableSet_closedBall fun w _ => by linarith only [sq_nonneg (dx u w), sq_nonneg (dy u w), sq_nonneg (dx v w)]).trans hgrad08_le)
    ((setIntegral_mono_on ((hcont_i2 (8 / 10) (dx (dy v)) (contDiff_dx (contDiff_dy hv)).continuous).add (hcont_i2 (8 / 10) (dy (dy v)) (contDiff_dy (contDiff_dy hv)).continuous))
      hI_H2v measurableSet_closedBall fun w _ => by dsimp only [Pi.add_apply]; linarith only [sq_nonneg (dx (dx v) w)]).trans hH2_08_v)
    (h3_xy (dy v) (contDiff_dy hv) h3_vy)
  linarith only [hf_ux, hf_uy, hf_vx, hf_vy]

end GeoMovingDisc
