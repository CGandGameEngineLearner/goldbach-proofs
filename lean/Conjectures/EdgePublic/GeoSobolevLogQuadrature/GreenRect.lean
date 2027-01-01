import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenFrame

noncomputable section
namespace GSQ.Green
open MeasureTheory Set Real

def rad (h : ℂ → ℝ) (c : ℂ) (G M : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  G p.1 * p.1 * grad h (pt c p.1 p.2) (e p.2) - M p.1 * h (pt c p.1 p.2)

def ang (h : ℂ → ℝ) (c : ℂ) (G : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  G p.1 * grad h (pt c p.1 p.2) (j p.2)

variable {h : ℂ → ℝ} {c : ℂ} {G M M' : ℝ → ℝ}

lemma rad_diff (hh : ContDiff ℝ 2 h) (c : ℂ) {p : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G p.1) (hM : DifferentiableAt ℝ M p.1) :
    DifferentiableAt ℝ (rad h c G M) p := by
  have hg := (grad_diff hh).differentiable (by simp)
  have hpt := (pt_cont c).differentiable (by simp)
  have hf := hh.differentiable (by norm_num)
  have he : Differentiable ℝ e := fun θ => (e_deriv θ).differentiableAt
  exact (((hG.comp p differentiableAt_fst).mul differentiableAt_fst).mul
    (((hg _).comp p (hpt p)).clm_apply ((he _).comp p differentiableAt_snd))).sub
      ((hM.comp p differentiableAt_fst).mul ((hf _).comp p (hpt p)))

lemma ang_diff (hh : ContDiff ℝ 2 h) (c : ℂ) {p : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G p.1) : DifferentiableAt ℝ (ang h c G) p := by
  have hg := (grad_diff hh).differentiable (by simp)
  have hpt := (pt_cont c).differentiable (by simp)
  have hj : Differentiable ℝ j := fun θ => (j_deriv θ).differentiableAt
  exact (hG.comp p differentiableAt_fst).mul
    (((hg _).comp p (hpt p)).clm_apply ((hj _).comp p differentiableAt_snd))

lemma rad_deriv (hh : ContDiff ℝ 2 h) (c : ℂ) {r : ℝ} (θ : ℝ)
    (hG : HasDerivAt G (M r / r) r) (hM : HasDerivAt M (M' r) r) :
    fderiv ℝ (rad h c G M) (r,θ) (1,0) =
      (M r / r * r + G r * 1) * grad h (pt c r θ) (e θ) +
        G r * r * hes h (pt c r θ) (e θ) (e θ) -
        (M' r * h (pt c r θ) + M r * grad h (pt c r θ) (e θ)) := by
  have hp := pt_rad c r θ
  have hd := ((hh.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r hp)
  have hgd := (((grad_diff hh).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hp)
  have hG1 := hG.mul (hasDerivAt_id' r)
  have hg1 := hgd.clm_apply (hasDerivAt_const r (e θ))
  simp only [map_zero, add_zero] at hg1
  have hf := (hG1.mul hg1).sub (hM.mul hd)
  have hs := ((rad_diff hh c (p := (r,θ)) hG.differentiableAt hM.differentiableAt).hasFDerivAt.comp_hasDerivAt
    r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r θ)))
  exact hs.unique hf

lemma ang_deriv (hh : ContDiff ℝ 2 h) (c : ℂ) {r : ℝ} (θ : ℝ)
    (hG : DifferentiableAt ℝ G r) :
    fderiv ℝ (ang h c G) (r,θ) (0,1) =
      G r * (hes h (pt c r θ) (r • j θ) (j θ) + grad h (pt c r θ) (-e θ)) := by
  have hgd := (((grad_diff hh).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
    (pt_ang c r θ))
  have hf := (hgd.clm_apply (j_deriv θ)).const_mul (G r)
  have hs := ((ang_diff hh c (p := (r,θ)) hG).hasFDerivAt.comp_hasDerivAt
    θ ((hasDerivAt_const θ r).prodMk (hasDerivAt_id' θ)))
  exact hs.unique hf

lemma rect_div (hh : ContDiff ℝ 2 h) (c : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hG : HasDerivAt G (M r / r) r) (hM : HasDerivAt M (M' r) r) :
    fderiv ℝ (rad h c G M) (r,θ) (1,0) + fderiv ℝ (ang h c G) (r,θ) (0,1) =
      G r * r * lap h (pt c r θ) - M' r * h (pt c r θ) := by
  rw [rad_deriv hh c θ hG hM, ang_deriv hh c θ hG.differentiableAt, ← hes_lap hh _ θ,
    map_neg, map_smul, smul_apply, smul_eq_mul, div_mul_cancel₀ _ hr.ne']
  ring

def avg (h : ℂ → ℝ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, h (pt c r θ)

def flux (h : ℂ → ℝ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, r * grad h (pt c r θ) (e θ)

lemma avg_cont {h : ℂ → ℝ} (hh : Continuous h) (c : ℂ) : Continuous (avg h c) :=
  by
    unfold avg
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hh.comp (pt_cont c).continuous

lemma flux_cont (hh : ContDiff ℝ 2 h) (c : ℂ) : Continuous (flux h c) := by
  have he : Continuous e := continuous_iff_continuousAt.mpr fun θ => (e_deriv θ).continuousAt
  unfold flux
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_fst.mul (((grad_diff hh).continuous.comp (pt_cont c).continuous).clm_apply
      (he.comp continuous_snd))

lemma rad_integral (hh : ContDiff ℝ 2 h) (c : ℂ) (G M : ℝ → ℝ) (r : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, rad h c G M (r,θ)) = G r * flux h c r - M r * avg h c r := by
  have he : Continuous e := continuous_iff_continuousAt.mpr fun θ => (e_deriv θ).continuousAt
  have hp : Continuous (pt c r) := continuous_iff_continuousAt.mpr fun θ => (pt_ang c r θ).continuousAt
  simp only [rad, flux, avg, mul_assoc]
  rw [intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const_mul]
  · apply Continuous.intervalIntegrable
    exact continuous_const.mul (continuous_const.mul (((grad_diff hh).continuous.comp hp).clm_apply he))
  · apply Continuous.intervalIntegrable
    exact continuous_const.mul (hh.continuous.comp hp)

lemma rect_integral (hh : ContDiff ℝ 2 h) (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hG : ∀ r, 0 < r → HasDerivAt G (M r / r) r)
    (hM : ∀ r, 0 < r → HasDerivAt M (M' r) r)
    (hm : ∀ r, 0 < r → ContinuousAt M' r) :
    (∫ r in a..b, ∫ θ in (-Real.pi)..Real.pi,
      G r * r * lap h (pt c r θ) - M' r * h (pt c r θ)) =
    (G b * flux h c b - M b * avg h c b) - (G a * flux h c a - M a * avg h c a) := by
  let S := Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi
  have hr (x : ℝ × ℝ) (hx : x ∈ S) : 0 < x.1 := ha.trans_le (by
    have hs := hx.1; rw [Set.uIcc_of_le hab] at hs; exact hs.1)
  have hrd (x : ℝ × ℝ) (hx : x ∈ S) := rad_diff hh c
    (hG x.1 (hr x hx)).differentiableAt (hM x.1 (hr x hx)).differentiableAt (p := x)
  have had (x : ℝ × ℝ) (hx : x ∈ S) := ang_diff hh c (hG x.1 (hr x hx)).differentiableAt (p := x)
  have hdc : ContinuousOn (fun x : ℝ × ℝ =>
      fderiv ℝ (rad h c G M) x (1,0) + fderiv ℝ (ang h c G) x (0,1)) S := by
    refine ContinuousOn.congr (f := fun x : ℝ × ℝ =>
        G x.1 * x.1 * lap h (pt c x.1 x.2) - M' x.1 * h (pt c x.1 x.2)) ?_
      (fun x hx => rect_div hh c (hr x hx) x.2 (hG _ (hr x hx)) (hM _ (hr x hx)))
    intro x hx
    have hg := (hG _ (hr x hx)).continuousAt.comp (x := x) continuousAt_fst
    have hm1 := (hm _ (hr x hx)).comp (x := x) continuousAt_fst
    have hp := (pt_cont c).continuous.continuousAt (x := x)
    exact (((hg.mul continuousAt_fst).mul ((lap_cont hh).continuousAt.comp hp)).sub
      (hm1.mul (hh.continuous.continuousAt.comp hp))).continuousWithinAt
  have his : IsCompact S := isCompact_uIcc.prod isCompact_uIcc
  have hmain := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt
    (rad h c G M) (ang h c G) (fderiv ℝ (rad h c G M)) (fderiv ℝ (ang h c G))
    a (-Real.pi) b Real.pi
    (fun x hx => (hrd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (had x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hrd x ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩).hasFDerivAt)
    (fun x hx => (had x ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩).hasFDerivAt)
    (hdc.integrableOn_compact his)
  have heq : (fun x => ang h c G (x,Real.pi)) = (fun x => ang h c G (x,-Real.pi)) := by
    funext x; simp [ang, pt, e, j]
  rw [heq, sub_self, zero_add, rad_integral hh, rad_integral hh] at hmain
  refine Eq.trans ?_ hmain
  apply intervalIntegral.integral_congr
  intro r hrr
  rw [Set.uIcc_of_le hab] at hrr
  exact intervalIntegral.integral_congr fun θ _ =>
    (rect_div hh c (ha.trans_le hrr.1) θ (hG _ (ha.trans_le hrr.1)) (hM _ (ha.trans_le hrr.1))).symm

end GSQ.Green
