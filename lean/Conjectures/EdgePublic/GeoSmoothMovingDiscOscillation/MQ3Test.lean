import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ3Step

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Smooth norm approximation matching `‖w‖` for `‖w‖ ≥ 3/8`, strictly positive everywhere, and `≤ 1/2` for `‖w‖ ≤ 3/8`. -/
noncomputable def smNorm' (w : ℂ) : ℝ :=
  Real.sqrt (w.re ^ 2 + w.im ^ 2 + (1 / 16) * radCut (1 / 4) (3 / 8) w)

lemma smNorm'_pos (w : ℂ) : 0 < smNorm' w := by
  dsimp [smNorm']; apply Real.sqrt_pos.mpr
  by_cases h : ‖w‖ ≤ 1 / 4
  · rw [radCut_one_of_le (by norm_num) (by norm_num) h]; positivity
  · have hlt : 1 / 4 < ‖w‖ := not_le.mp h
    have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hrc := (radCut_mem_Icc (1 / 4) (3 / 8) w).1
    rw [hns]; nlinarith only [hlt, hrc]

lemma contDiff_smNorm' : ContDiff ℝ smTop smNorm' := by
  have hi : ContDiff ℝ smTop (fun w : ℂ => w.re ^ 2 + w.im ^ 2 + (1 / 16) * radCut (1 / 4) (3 / 8) w) :=
    (((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).add
      (contDiff_const.mul (contDiff_radCut (1 / 4) (3 / 8))))
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  have hpos : w.re ^ 2 + w.im ^ 2 + (1 / 16) * radCut (1 / 4) (3 / 8) w ≠ 0 := by
    have hp := smNorm'_pos w; dsimp [smNorm'] at hp
    exact (Real.sqrt_pos.mp hp).ne'
  have hs : ContDiffAt ℝ smTop Real.sqrt (w.re ^ 2 + w.im ^ 2 + (1 / 16) * radCut (1 / 4) (3 / 8) w) := by
    change ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt _
    exact contDiffAt_infty.mpr fun _ => Real.contDiffAt_sqrt hpos
  exact hs.comp w hi.contDiffAt

lemma smNorm'_eq_norm {w : ℂ} (hw : 3 / 8 ≤ ‖w‖) : smNorm' w = ‖w‖ := by
  dsimp [smNorm']
  rw [radCut_zero_of_ge (by norm_num) (by norm_num) hw, mul_zero, add_zero]
  have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hns, Real.sqrt_sq (norm_nonneg w)]

lemma smNorm'_le_half {w : ℂ} (hw : ‖w‖ ≤ 3 / 8) : smNorm' w ≤ 1 / 2 := by
  have hrc := (radCut_mem_Icc (1 / 4) (3 / 8) w).2
  have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  dsimp [smNorm']
  have hlt : w.re ^ 2 + w.im ^ 2 + (1 / 16) * radCut (1 / 4) (3 / 8) w < (1 / 2) ^ 2 := by
    rw [hns]; nlinarith only [hw, norm_nonneg w, hrc]
  exact (Real.sqrt_le_sqrt hlt.le).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2))

/-- Smooth radial projection onto the circle of radius `t` (exact on `‖w‖ ≥ 3/8`). -/
noncomputable def smProj (t : ℝ) (w : ℂ) : ℂ := (t / smNorm' w) • w

lemma contDiff_smProj (t : ℝ) : ContDiff ℝ smTop (smProj t) :=
  (contDiff_const.div contDiff_smNorm' fun w => (smNorm'_pos w).ne').smul contDiff_id

lemma smProj_norm_le {t : ℝ} (ht : 0 ≤ t) (w : ℂ) : ‖smProj t w‖ ≤ t := by
  dsimp [smProj]; rw [← Complex.real_smul, norm_smul, Real.norm_of_nonneg (div_nonneg ht (smNorm'_pos w).le)]
  have hle : ‖w‖ ≤ smNorm' w := by
    dsimp [smNorm']
    have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hrc := (radCut_mem_Icc (1 / 4) (3 / 8) w).1
    exact (Real.sqrt_sq (norm_nonneg w)).symm.le.trans (Real.sqrt_le_sqrt (by rw [hns]; linarith only [hrc]))
  calc t / smNorm' w * ‖w‖ ≤ t / smNorm' w * smNorm' w :=
        mul_le_mul_of_nonneg_left hle (div_nonneg ht (smNorm'_pos w).le)
    _ = t := div_mul_cancel₀ t (smNorm'_pos w).ne'

/-- Smooth radial cutoffs for the 3-layer `MQ3` filling competitor (`1/2 ≤ r₃ < r₂ < r₁ < t ≤ 1`). -/
noncomputable def mq3S1 (t Q : ℝ) (w : ℂ) : ℝ := ramp (Q * (smNorm' w - (t - 1 / Q)))
noncomputable def mq3S2 (t Q : ℝ) (w : ℂ) : ℝ := ramp (Q * (smNorm' w - (t - 2 / Q)))
noncomputable def mq3U (t Q δ : ℝ) (w : ℂ) : ℝ := 1 - ramp ((smNorm' w - (t - 2 / Q - δ)) / δ)

/-- Smooth global competitor `mq3TestP Pg t Q δ α` matching `Pg` on `‖w‖ ≥ t` and `1` on `‖w‖ ≤ r₃`. -/
noncomputable def mq3TestP (Pg : ℂ → ℂ) (t Q δ : ℝ) (α w : ℂ) : ℂ :=
  let p := Pg (smProj t w)
  let q := ((1 - mq3U t Q δ w : ℝ) : ℂ) * p + (mq3U t Q δ w : ℂ)
  let r := regRet Q α q
  (mq3S1 t Q w : ℂ) * Pg w + ((1 - mq3S1 t Q w : ℝ) : ℂ) *
    ((mq3S2 t Q w : ℂ) * p + ((1 - mq3S2 t Q w : ℝ) : ℂ) * r)

lemma contDiff_mq3TestP {Pg : ℂ → ℂ} (hPg : ContDiff ℝ smTop Pg)
    {t Q δ : ℝ} (hQ : 0 < Q) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4) :
    ContDiff ℝ smTop (mq3TestP Pg t Q δ α) := by
  have hs1 : ContDiff ℝ smTop (mq3S1 t Q) := contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  have hs2 : ContDiff ℝ smTop (mq3S2 t Q) := contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  have hu : ContDiff ℝ smTop (mq3U t Q δ) := contDiff_const.sub (contDiff_ramp.comp ((contDiff_smNorm'.sub contDiff_const).div_const δ))
  have hp : ContDiff ℝ smTop (fun w => Pg (smProj t w)) := hPg.comp (contDiff_smProj t)
  have hq : ContDiff ℝ smTop (fun w => ((1 - mq3U t Q δ w : ℝ) : ℂ) * Pg (smProj t w) + (mq3U t Q δ w : ℂ)) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hu)).mul hp).add (Complex.ofRealCLM.contDiff.comp hu)
  have hr : ContDiff ℝ smTop (fun w => regRet Q α (((1 - mq3U t Q δ w : ℝ) : ℂ) * Pg (smProj t w) + (mq3U t Q δ w : ℂ))) :=
    (contDiff_regRet hQ hα).comp hq
  exact ((Complex.ofRealCLM.contDiff.comp hs1).mul hPg).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs1)).mul
      (((Complex.ofRealCLM.contDiff.comp hs2).mul hp).add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs2)).mul hr)))

/-- Joint continuity of `‖fderiv ℝ (regRet Q α) q‖` on `closedBall 0 (1/4) × ℂ`! -/
lemma contOn_norm_fderiv_regRet {Q : ℝ} (hQ : 0 < Q) :
    ContinuousOn (fun p : ℂ × ℂ => ‖fderiv ℝ (regRet Q p.1) p.2‖ ^ 2)
      (Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ Set.univ) := by
  intro ⟨α, w⟩ ⟨hα, _⟩
  have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
  let G : ℂ × ℂ → ℂ := fun p => regRet Q p.1 p.2
  have hfd_cont : ContinuousAt (fun p : ℂ × ℂ => fderiv ℝ (regRet Q p.1) p.2) (α, w) := by
    by_cases h1 : ‖w - α‖ < 1 / (2 * Q)
    · have hev : (fun p : ℂ × ℂ => fderiv ℝ (regRet Q p.1) p.2) =ᶠ[𝓝 (α, w)] fun _ => 0 := by
        let ε := (1 / (2 * Q) - ‖w - α‖) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith only [h1]
        have hopen : IsOpen {p : ℂ × ℂ | ‖p.2 - p.1‖ < 1 / (2 * Q)} :=
          isOpen_lt (continuous_snd.sub continuous_fst).norm (continuous_const (y := 1 / (2 * Q)))
        refine Filter.eventually_of_mem (hopen.mem_nhds h1) fun p hp => ?_
        have hev_p : regRet Q p.1 =ᶠ[𝓝 p.2] fun _ => 0 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds p.2 (sub_pos.mpr hp)) fun q hq => by
            have hd : ‖q - p.2‖ < 1 / (2 * Q) - ‖p.2 - p.1‖ := by
              rw [Metric.mem_ball, dist_eq_norm] at hq; exact hq
            have ht : ‖q - p.1‖ ≤ ‖q - p.2‖ + ‖p.2 - p.1‖ := by
              calc ‖q - p.1‖ = ‖(q - p.2) + (p.2 - p.1)‖ := by congr 1; ring
                _ ≤ _ := norm_add_le _ _
            simp [regRet, holeCut_zero_of_le hQ p.1 q (by linarith only [hd, ht])]
        dsimp only; rw [hev_p.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
      exact continuousAt_const.congr hev.symm
    · have hne : w ≠ α := fun h => by rw [h, sub_self, norm_zero] at h1; exact h1 (by positivity)
      have hv_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => p.2 - p.1) := contDiff_snd.sub contDiff_fst
      have hc_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => p.1.re * (p.2 - p.1).re + p.1.im * (p.2 - p.1).im) :=
        ((Complex.reCLM.contDiff.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp hv_cd)).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).mul (Complex.imCLM.contDiff.comp hv_cd))
      have hvn_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => ‖p.2 - p.1‖ ^ 2) := by
        have heq : (fun p : ℂ × ℂ => ‖p.2 - p.1‖ ^ 2) = fun p => (p.2 - p.1).re ^ 2 + (p.2 - p.1).im ^ 2 :=
          funext fun p => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [heq]; exact ((Complex.reCLM.contDiff.comp hv_cd).pow 2).add ((Complex.imCLM.contDiff.comp hv_cd).pow 2)
      have hhc_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => holeCut Q p.1 p.2) :=
        contDiff_ramp.comp (((contDiff_const.mul hvn_cd).sub contDiff_const).div_const 3)
      have hs_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ =>
          (p.1.re * (p.2 - p.1).re + p.1.im * (p.2 - p.1).im) ^ 2 + (1 - ‖p.1‖ ^ 2) * ‖p.2 - p.1‖ ^ 2) := by
        have han_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => ‖p.1‖ ^ 2) := by
          have heq : (fun p : ℂ × ℂ => ‖p.1‖ ^ 2) = fun p => p.1.re ^ 2 + p.1.im ^ 2 :=
            funext fun p => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [heq]; exact ((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)
        exact (hc_cd.pow 2).add ((contDiff_const.sub han_cd).mul hvn_cd)
      have hs_pos : 0 < (α.re * (w - α).re + α.im * (w - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖w - α‖ ^ 2 :=
        lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2))
          (ray_disc_pos hαn hne)
      have hsqrt_cd : ContDiffAt ℝ smTop Real.sqrt
          ((α.re * (w - α).re + α.im * (w - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖w - α‖ ^ 2) := by
        change ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt _
        exact contDiffAt_infty.mpr fun _ => Real.contDiffAt_sqrt hs_pos.ne'
      have hrt_cd : ContDiffAt ℝ smTop (fun p : ℂ × ℂ => rayT p.1 p.2) (α, w) :=
        (hc_cd.neg.contDiffAt.add (hsqrt_cd.comp (α, w) hs_cd.contDiffAt)).div hvn_cd.contDiffAt
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
      have hG_cd : ContDiffAt ℝ smTop G (α, w) :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp (α, w) hhc_cd.contDiffAt).mul
          (contDiff_fst.contDiffAt.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp (α, w) hrt_cd).mul hv_cd.contDiffAt))
      have hG_c1 : ContDiffAt ℝ 1 G (α, w) := hG_cd.of_le one_le_smTop
      have hfd_G : ContinuousAt (fderiv ℝ G) (α, w) := hG_c1.continuousAt_fderiv one_ne_zero
      have hev_eq : (fun p : ℂ × ℂ => fderiv ℝ (regRet Q p.1) p.2) =ᶠ[𝓝 (α, w)]
          fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℂ ℂ) :=
        ((hG_c1.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero).mono fun p hp => by
          have hc := hp.hasFDerivAt.comp p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
          exact hc.fderiv
      exact (((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip (ContinuousLinearMap.inr ℝ ℂ ℂ)).continuous.continuousAt.comp
        hfd_G).congr hev_eq.symm
  exact (hfd_cont.norm.pow 2).continuousWithinAt

/-- Joint continuity of `regRet Q α w` on `closedBall 0 (1/4) × ℂ`. -/
lemma contOn_regRet_joint {Q : ℝ} (hQ : 0 < Q) :
    ContinuousOn (fun p : ℂ × ℂ => regRet Q p.1 p.2)
      (Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ Set.univ) := by
  intro ⟨α, w⟩ ⟨hα, _⟩
  have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
  by_cases h1 : ‖w - α‖ < 1 / (2 * Q)
  · have hopen : IsOpen {p : ℂ × ℂ | ‖p.2 - p.1‖ < 1 / (2 * Q)} :=
      isOpen_lt (continuous_snd.sub continuous_fst).norm (continuous_const (y := 1 / (2 * Q)))
    have hev : (fun p : ℂ × ℂ => regRet Q p.1 p.2) =ᶠ[𝓝 (α, w)] fun _ => 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds h1) fun p hp => by
        simp [regRet, holeCut_zero_of_le hQ p.1 p.2 hp.le]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · have hne : w ≠ α := fun h => by rw [h, sub_self, norm_zero] at h1; exact h1 (by positivity)
    have hhc : ContinuousAt (fun p : ℂ × ℂ => holeCut Q p.1 p.2) (α, w) := by
      dsimp only [holeCut]; exact contDiff_ramp.continuous.continuousAt.comp (by fun_prop)
    have hv : ContinuousAt (fun p : ℂ × ℂ => p.2 - p.1) (α, w) := by fun_prop
    have hc : ContinuousAt (fun p : ℂ × ℂ => p.1.re * (p.2 - p.1).re + p.1.im * (p.2 - p.1).im) (α, w) := by fun_prop
    have hvn : ContinuousAt (fun p : ℂ × ℂ => ‖p.2 - p.1‖ ^ 2) (α, w) := by fun_prop
    have hrt : ContinuousAt (fun p : ℂ × ℂ => rayT p.1 p.2) (α, w) :=
      (hc.neg.add (Real.continuous_sqrt.continuousAt.comp ((hc.pow 2).add ((continuousAt_const.sub (continuous_fst.norm.continuousAt.pow 2)).mul hvn)))).div
        hvn (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
    exact ((Complex.continuous_ofReal.continuousAt.comp hhc).mul
      (continuous_fst.continuousAt.add ((Complex.continuous_ofReal.continuousAt.comp hrt).mul hv))).continuousWithinAt

private lemma rot_norm_sq_add (A B : ℂ) (θ : ℝ) :
    ‖Real.cos θ • A + Real.sin θ • B‖ ^ 2 + ‖-(Real.sin θ • A) + Real.cos θ • B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hns, hns, hns, hns]
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (A.re ^ 2 + A.im ^ 2 + B.re ^ 2 + B.im ^ 2) * hcs

/-- Complex gradient norm-squared equals radial + tangential derivatives squared in polar coordinates. -/
lemma grad_sq_polar {f : ℂ → ℂ} (hf : ContDiff ℝ smTop f) {ρ θ : ℝ} (hρ : 0 < ρ) :
    let w := Complex.polarCoord.symm (ρ, θ)
    ‖deriv (fun t : ℝ => f (w + (t : ℂ))) 0‖ ^ 2 + ‖deriv (fun t : ℝ => f (w + Complex.I * (t : ℂ))) 0‖ ^ 2 =
      ‖deriv (fun s : ℝ => f (Complex.polarCoord.symm (s, θ))) ρ‖ ^ 2 +
      ρ⁻¹ ^ 2 * ‖deriv (fun ψ : ℝ => f (Complex.polarCoord.symm (ρ, ψ))) θ‖ ^ 2 := by
  intro w
  let e_r : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I
  let e_t : ℂ := -(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I
  have h1_eq : deriv (fun t : ℝ => f (w + (t : ℂ))) 0 = fderiv ℝ f w 1 :=
    deriv_x_eq_fderiv (hf.differentiable smTop_ne_zero w)
  have hI_eq : deriv (fun t : ℝ => f (w + Complex.I * (t : ℂ))) 0 = fderiv ℝ f w Complex.I :=
    deriv_y_eq_fderiv (hf.differentiable smTop_ne_zero w)
  have hr_eq : deriv (fun s : ℝ => f (Complex.polarCoord.symm (s, θ))) ρ = fderiv ℝ f w e_r := by
    have hs : HasDerivAt (fun s : ℝ => (s : ℂ) * e_r) e_r ρ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).mul_const e_r
    have heq : (fun s : ℝ => f (Complex.polarCoord.symm (s, θ))) = fun s : ℝ => f ((s : ℂ) * e_r) :=
      funext fun s => congrArg f (Complex.polarCoord_symm_apply (s, θ))
    have hfw : HasFDerivAt f (fderiv ℝ f w) ((ρ : ℂ) * e_r) := by
      rw [show (ρ : ℂ) * e_r = w from (Complex.polarCoord_symm_apply (ρ, θ)).symm]
      exact (hf.differentiable smTop_ne_zero w).hasFDerivAt
    rw [heq]; exact (hfw.comp_hasDerivAt ρ hs).deriv
  have ht_eq : deriv (fun ψ : ℝ => f (Complex.polarCoord.symm (ρ, ψ))) θ = fderiv ℝ f w ((ρ : ℂ) * e_t) := by
    have hcos : HasDerivAt (fun ψ : ℝ => (Real.cos ψ : ℂ)) (-(Real.sin θ : ℂ)) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).congr_deriv (by simp)
    have hsin : HasDerivAt (fun ψ : ℝ => (Real.sin ψ : ℂ)) (Real.cos θ : ℂ) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).congr_deriv (by simp)
    have hψ : HasDerivAt (fun ψ : ℝ => (ρ : ℂ) * ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I))
        ((ρ : ℂ) * e_t) θ :=
      (hcos.add (hsin.mul_const Complex.I)).const_mul (ρ : ℂ)
    have heq : (fun ψ : ℝ => f (Complex.polarCoord.symm (ρ, ψ))) = fun ψ : ℝ => f ((ρ : ℂ) * ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I)) :=
      funext fun ψ => congrArg f (Complex.polarCoord_symm_apply (ρ, ψ))
    have hfw : HasFDerivAt f (fderiv ℝ f w) ((ρ : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) := by
      rw [show (ρ : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = w from (Complex.polarCoord_symm_apply (ρ, θ)).symm]
      exact (hf.differentiable smTop_ne_zero w).hasFDerivAt
    rw [heq]; exact (hfw.comp_hasDerivAt θ hψ).deriv
  rw [h1_eq, hI_eq, hr_eq, ht_eq]
  have hr_lin : fderiv ℝ f w e_r = Real.cos θ • fderiv ℝ f w 1 + Real.sin θ • fderiv ℝ f w Complex.I := by
    have he : e_r = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by apply Complex.ext <;> simp [e_r, Complex.real_smul]
    rw [he, map_add, map_smul, map_smul]
  have ht_lin : fderiv ℝ f w ((ρ : ℂ) * e_t) = ρ • (-Real.sin θ • fderiv ℝ f w 1 + Real.cos θ • fderiv ℝ f w Complex.I) := by
    have he : (ρ : ℂ) * e_t = ρ • (-Real.sin θ • (1 : ℂ) + Real.cos θ • Complex.I) := by
      apply Complex.ext <;> simp [e_t, Complex.real_smul]
    rw [he, map_smul, map_add, map_smul, map_smul, neg_smul]
  rw [hr_lin, ht_lin, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow, ← mul_assoc,
      show ρ⁻¹ ^ 2 * ρ ^ 2 = 1 by field_simp [hρ.ne'], one_mul, neg_smul]
  exact (rot_norm_sq_add (fderiv ℝ f w 1) (fderiv ℝ f w Complex.I) θ).symm

lemma smNorm'_lt_half {w : ℂ} (hw : ‖w‖ ≤ 3 / 8) : smNorm' w < 1 / 2 := by
  have hrc := (radCut_mem_Icc (1 / 4) (3 / 8) w).2
  have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  dsimp [smNorm']
  have hlt : w.re ^ 2 + w.im ^ 2 + (1 / 16) * radCut (1 / 4) (3 / 8) w < (1 / 2) ^ 2 := by
    rw [hns]; nlinarith only [hw, norm_nonneg w, hrc]
  have hnn : 0 ≤ w.re ^ 2 + w.im ^ 2 + (1 / 16) * radCut (1 / 4) (3 / 8) w := by
    have := (radCut_mem_Icc (1 / 4) (3 / 8) w).1; positivity
  exact (Real.sqrt_lt_sqrt hnn hlt).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2))

/-- Operator norm squared bound from coordinate derivatives. -/
lemma mq3_fderiv_norm_sq_le {f : ℂ → ℂ} (hf : ContDiff ℝ smTop f) (w : ℂ) :
    ‖fderiv ℝ f w‖ ^ 2 ≤
      2 * (‖deriv (fun t : ℝ => f (w + (t : ℂ))) 0‖ ^ 2 + ‖deriv (fun t : ℝ => f (w + Complex.I * (t : ℂ))) 0‖ ^ 2) := by
  have h1 := deriv_x_eq_fderiv (hf.differentiable smTop_ne_zero w)
  have hI := deriv_y_eq_fderiv (hf.differentiable smTop_ne_zero w)
  have hop : ‖fderiv ℝ f w‖ ≤ ‖fderiv ℝ f w 1‖ + ‖fderiv ℝ f w Complex.I‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp [Complex.real_smul]
    calc ‖fderiv ℝ f w v‖ = ‖v.re • fderiv ℝ f w 1 + v.im • fderiv ℝ f w Complex.I‖ := by
          conv_lhs => rw [hv]
          rw [map_add, map_smul, map_smul]
      _ ≤ ‖v.re • fderiv ℝ f w 1‖ + ‖v.im • fderiv ℝ f w Complex.I‖ := norm_add_le _ _
      _ = |v.re| * ‖fderiv ℝ f w 1‖ + |v.im| * ‖fderiv ℝ f w Complex.I‖ := by simp
      _ ≤ ‖v‖ * ‖fderiv ℝ f w 1‖ + ‖v‖ * ‖fderiv ℝ f w Complex.I‖ := add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm v) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm v) (norm_nonneg _))
      _ = (‖fderiv ℝ f w 1‖ + ‖fderiv ℝ f w Complex.I‖) * ‖v‖ := by ring
  rw [h1, hI]
  nlinarith only [hop, norm_nonneg (fderiv ℝ f w),
    sq_nonneg (‖fderiv ℝ f w 1‖ - ‖fderiv ℝ f w Complex.I‖)]

end GeoMovingDisc
