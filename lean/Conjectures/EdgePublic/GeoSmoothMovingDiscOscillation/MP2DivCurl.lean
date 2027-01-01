import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.InteriorReg

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Symmetry of mixed second coordinate derivatives for `smTop` real functions. -/
lemma dx_dy_comm {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z : ℂ) :
    dx (dy f) z = dy (dx f) z := by
  have hf2 : ContDiffAt ℝ 2 f z := (hf.of_le two_le_smTop).contDiffAt
  have hsym := hf2.isSymmSndFDerivAt (by norm_num : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 2)
  have hd_f : Differentiable ℝ f := hf.differentiable smTop_ne_zero
  have hd_df : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right le_rfl).differentiable smTop_ne_zero z
  have h1 : dx (dy f) z = fderiv ℝ (fderiv ℝ f) z 1 Complex.I := by
    have heq : dy f = fun w => fderiv ℝ f w Complex.I := funext fun w => dy_eq_fderiv (hd_f w)
    rw [heq, dx_eq_fderiv (hd_df.clm_apply (differentiableAt_const _))]
    have := (hd_df.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)).fderiv
    rw [this]; simp
  have h2 : dy (dx f) z = fderiv ℝ (fderiv ℝ f) z Complex.I 1 := by
    have heq : dx f = fun w => fderiv ℝ f w 1 := funext fun w => dx_eq_fderiv (hd_f w)
    rw [heq, dy_eq_fderiv (hd_df.clm_apply (differentiableAt_const _))]
    have := (hd_df.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).fderiv
    rw [this]; simp
  rw [h1, h2]
  exact hsym 1 Complex.I

/-- Integration by parts on `ℂ` for compactly supported `smTop` real functions: `x`-direction. -/
lemma ibp_x_univ {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hsupp : HasCompactSupport f) :
    ∫ z : ℂ, f z * dx g z = -∫ z : ℂ, dx f z * g z := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : ℂ)
  let R' := max R 1 + 1
  have hR'_pos : 0 < R' := by positivity
  have hsub : tsupport f ⊆ Metric.ball (0 : ℂ) R' :=
    hR.trans (Metric.ball_subset_ball (by linarith only [le_max_left R 1]))
  have hdom : SmoothDom (Metric.ball (0 : ℂ) R') := by
    refine ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) R').isConnected (Metric.nonempty_ball.mpr hR'_pos),
      isCompact_closedBall (0 : ℂ) R' |>.of_isClosed_subset isClosed_closure
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall), ?_⟩
    intro z hz
    have hnz : ‖z‖ = R' := by
      have : z ∈ Metric.sphere (0 : ℂ) R' := by
        rwa [frontier_ball (0 : ℂ) hR'_pos.ne'] at hz
      simpa using this
    let fn : ℂ → ℝ := fun w => ‖w‖ ^ 2 - R' ^ 2
    have hfn_cd : ContDiff ℝ smTop fn := by
      have : fn = fun w => w.re ^ 2 + w.im ^ 2 - R' ^ 2 := funext fun w => by
        dsimp [fn]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]
      exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const
    have hdx_fn : dx fn z = 2 * z.re := by
      have : fn = fun w => w.re ^ 2 + w.im ^ 2 - R' ^ 2 := funext fun w => by
        dsimp [fn]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]
      have h1 : HasDerivAt (fun t : ℝ => (z + (t : ℂ)).re ^ 2 + (z + (t : ℂ)).im ^ 2 - R' ^ 2) (2 * z.re) 0 := by
        have hr : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id 0).const_add z.re
        have hi : HasDerivAt (fun _ : ℝ => z.im) 0 0 := hasDerivAt_const 0 z.im
        convert ((hr.pow 2).add (hi.pow 2)).sub_const (R' ^ 2) using 1; simp; ring
      exact h1.deriv
    have hdy_fn : dy fn z = 2 * z.im := by
      have : fn = fun w => w.re ^ 2 + w.im ^ 2 - R' ^ 2 := funext fun w => by
        dsimp [fn]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]
      have h1 : HasDerivAt (fun t : ℝ => (z + Complex.I * (t : ℂ)).re ^ 2 + (z + Complex.I * (t : ℂ)).im ^ 2 - R' ^ 2) (2 * z.im) 0 := by
        have hr : HasDerivAt (fun _ : ℝ => z.re) 0 0 := hasDerivAt_const 0 z.re
        have hi : HasDerivAt (fun t : ℝ => z.im + t) 1 0 := (hasDerivAt_id 0).const_add z.im
        convert ((hr.pow 2).add (hi.pow 2)).sub_const (R' ^ 2) using 1; simp; ring
      exact h1.deriv
    refine ⟨fn, 1, one_pos, hfn_cd, by dsimp [fn]; rw [hnz, sub_self], ?_, fun w _ => ?_⟩
    · by_contra h; push Not at h
      rw [hdx_fn, hdy_fn] at h
      have hre : z.re = 0 := by linarith only [h.1]
      have him : z.im = 0 := by linarith only [h.2]
      have hz0 : z = 0 := Complex.ext hre him
      rw [hz0, norm_zero] at hnz; linarith only [hnz, hR'_pos]
    · simp only [Metric.mem_ball, dist_zero_right, fn, sub_neg]
      constructor
      · intro hw; exact pow_lt_pow_left₀ hw (norm_nonneg w) (by norm_num)
      · intro hw; nlinarith only [hw, norm_nonneg w, hR'_pos]
  have hfr : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R'), f z = 0 := fun z hz => by
    by_contra hn
    have hm := hsub (subset_tsupport f hn)
    rw [frontier_ball (0 : ℂ) hR'_pos.ne'] at hz
    have h1 : ‖z‖ < R' := by simpa using hm
    have h2 : ‖z‖ = R' := by simpa using hz
    linarith only [h1, h2]
  have hibp := EL.integral_mul_dx_eq_neg hdom hf hg (fun z hz => by rw [hfr z hz, zero_mul])
  have hzero1 : ∫ z : ℂ, f z * dx g z = ∫ z in Metric.ball (0 : ℂ) R', f z * dx g z := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : f z = 0 := by
      by_contra hn; exact hz (hsub (subset_tsupport f hn))
    simp [this]
  have hzero2 : ∫ z : ℂ, dx f z * g z = ∫ z in Metric.ball (0 : ℂ) R', dx f z * g z := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : dx f z = 0 := by
      by_contra hn
      exact hz (hsub (subset_tsupport f (by
        by_contra hnf
        have hev : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm => hz (hsub hm))
        exact hn (dx_zero_of_ev_zero hev))))
    simp [this]
  rw [hzero1, hzero2, hibp]

/-- Integration by parts on `ℂ` for compactly supported `smTop` real functions: `y`-direction. -/
lemma ibp_y_univ {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hsupp : HasCompactSupport f) :
    ∫ z : ℂ, f z * dy g z = -∫ z : ℂ, dy f z * g z := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : ℂ)
  let R' := max R 1 + 1
  have hR'_pos : 0 < R' := by positivity
  have hsub : tsupport f ⊆ Metric.ball (0 : ℂ) R' :=
    hR.trans (Metric.ball_subset_ball (by linarith only [le_max_left R 1]))
  have hdom : SmoothDom (Metric.ball (0 : ℂ) R') := by
    refine ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) R').isConnected (Metric.nonempty_ball.mpr hR'_pos),
      isCompact_closedBall (0 : ℂ) R' |>.of_isClosed_subset isClosed_closure
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall), ?_⟩
    intro z hz
    have hnz : ‖z‖ = R' := by
      have : z ∈ Metric.sphere (0 : ℂ) R' := by
        rwa [frontier_ball (0 : ℂ) hR'_pos.ne'] at hz
      simpa using this
    let fn : ℂ → ℝ := fun w => ‖w‖ ^ 2 - R' ^ 2
    have hfn_cd : ContDiff ℝ smTop fn := by
      have : fn = fun w => w.re ^ 2 + w.im ^ 2 - R' ^ 2 := funext fun w => by
        dsimp [fn]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]
      exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const
    have hdx_fn : dx fn z = 2 * z.re := by
      have : fn = fun w => w.re ^ 2 + w.im ^ 2 - R' ^ 2 := funext fun w => by
        dsimp [fn]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]
      have h1 : HasDerivAt (fun t : ℝ => (z + (t : ℂ)).re ^ 2 + (z + (t : ℂ)).im ^ 2 - R' ^ 2) (2 * z.re) 0 := by
        have hr : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id 0).const_add z.re
        have hi : HasDerivAt (fun _ : ℝ => z.im) 0 0 := hasDerivAt_const 0 z.im
        convert ((hr.pow 2).add (hi.pow 2)).sub_const (R' ^ 2) using 1; simp; ring
      exact h1.deriv
    have hdy_fn : dy fn z = 2 * z.im := by
      have : fn = fun w => w.re ^ 2 + w.im ^ 2 - R' ^ 2 := funext fun w => by
        dsimp [fn]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]
      have h1 : HasDerivAt (fun t : ℝ => (z + Complex.I * (t : ℂ)).re ^ 2 + (z + Complex.I * (t : ℂ)).im ^ 2 - R' ^ 2) (2 * z.im) 0 := by
        have hr : HasDerivAt (fun _ : ℝ => z.re) 0 0 := hasDerivAt_const 0 z.re
        have hi : HasDerivAt (fun t : ℝ => z.im + t) 1 0 := (hasDerivAt_id 0).const_add z.im
        convert ((hr.pow 2).add (hi.pow 2)).sub_const (R' ^ 2) using 1; simp; ring
      exact h1.deriv
    refine ⟨fn, 1, one_pos, hfn_cd, by dsimp [fn]; rw [hnz, sub_self], ?_, fun w _ => ?_⟩
    · by_contra h; push Not at h
      rw [hdx_fn, hdy_fn] at h
      have hz0 : z = 0 := Complex.ext (by simp; linarith only [h.1]) (by simp; linarith only [h.2])
      rw [hz0, norm_zero] at hnz; linarith only [hnz, hR'_pos]
    · simp only [Metric.mem_ball, dist_zero_right, fn, sub_neg]
      exact ⟨fun hw => pow_lt_pow_left₀ hw (norm_nonneg w) (by norm_num),
        fun hw => by nlinarith only [hw, norm_nonneg w, hR'_pos]⟩
  have hfr : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R'), f z = 0 := fun z hz => by
    by_contra hn
    have hm := hsub (subset_tsupport f hn)
    rw [frontier_ball (0 : ℂ) hR'_pos.ne'] at hz
    have h1 : ‖z‖ < R' := by simpa using hm
    have h2 : ‖z‖ = R' := by simpa using hz
    linarith only [h1, h2]
  have hibp := EL.integral_mul_dy_eq_neg hdom hf hg (fun z hz => by rw [hfr z hz, zero_mul])
  have hzero1 : ∫ z : ℂ, f z * dy g z = ∫ z in Metric.ball (0 : ℂ) R', f z * dy g z := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : f z = 0 := by by_contra hn; exact hz (hsub (subset_tsupport f hn))
    simp [this]
  have hzero2 : ∫ z : ℂ, dy f z * g z = ∫ z in Metric.ball (0 : ℂ) R', dy f z * g z := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : dy f z = 0 := by
      by_contra hn
      have hev : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm => hz (hsub hm))
      exact hn (dy_zero_of_ev_zero hev)
    simp [this]
  rw [hzero1, hzero2, hibp]

private lemma int_sq_cs {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hs : HasCompactSupport f) :
    Integrable (fun z => f z ^ 2) :=
  ((continuous_pow 2).comp hf.continuous).integrable_of_hasCompactSupport (hs.comp_left (zero_pow (by norm_num)))

private lemma int_mul_cs {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hs : HasCompactSupport f) : Integrable (fun z => f z * g z) :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right

/-- Fundamental `L²` Hessian identity: `∫ (f_xx² + 2 f_xy² + f_yy²) = ∫ (Δ f)²` for `f ∈ C_c^∞(ℂ)`. -/
lemma integral_hess_sq_eq_lap_sq {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f)
    (hsupp : HasCompactSupport f) :
    ∫ z : ℂ, (dx (dx f) z ^ 2 + 2 * dx (dy f) z ^ 2 + dy (dy f) z ^ 2) =
      ∫ z : ℂ, (dx (dx f) z + dy (dy f) z) ^ 2 := by
  have hcross : ∫ z : ℂ, dx (dx f) z * dy (dy f) z = ∫ z : ℂ, dx (dy f) z ^ 2 := by
    have h2 : ∫ z : ℂ, dx (dx f) z * dy (dy f) z = -∫ z : ℂ, dx f z * dy (dx (dy f)) z := by
      have hc : (fun z => dx (dx f) z * dy (dy f) z) = fun z => dy (dy f) z * dx (dx f) z :=
        funext fun z => mul_comm _ _
      have heq1 : ∫ z : ℂ, dx (dx f) z * dy (dy f) z = -∫ z : ℂ, dx (dy (dy f)) z * dx f z := by
        rw [hc]
        have := ibp_x_univ (contDiff_dy (contDiff_dy hf)) (contDiff_dx hf)
          (hasCompactSupport_dy (hasCompactSupport_dy hsupp))
        linarith only [this]
      rw [heq1]; congr 1; congr 1; ext z
      rw [dx_dy_comm (contDiff_dy hf) z, mul_comm]
    have h3 := ibp_y_univ (contDiff_dx hf) (contDiff_dx (contDiff_dy hf)) (hasCompactSupport_dx hsupp)
    rw [h2, h3, neg_neg]
    congr 1; ext z; rw [dx_dy_comm hf z, sq]
  have hI_xx : Integrable (fun z => dx (dx f) z ^ 2) :=
    int_sq_cs (contDiff_dx (contDiff_dx hf)) (hasCompactSupport_dx (hasCompactSupport_dx hsupp))
  have hI_xy : Integrable (fun z => dx (dy f) z ^ 2) :=
    int_sq_cs (contDiff_dx (contDiff_dy hf)) (hasCompactSupport_dx (hasCompactSupport_dy hsupp))
  have hI_yy : Integrable (fun z => dy (dy f) z ^ 2) :=
    int_sq_cs (contDiff_dy (contDiff_dy hf)) (hasCompactSupport_dy (hasCompactSupport_dy hsupp))
  have hI_cr : Integrable (fun z => dx (dx f) z * dy (dy f) z) :=
    int_mul_cs (contDiff_dx (contDiff_dx hf)) (contDiff_dy (contDiff_dy hf))
      (hasCompactSupport_dx (hasCompactSupport_dx hsupp))
  have hl : ∫ z : ℂ, (dx (dx f) z ^ 2 + 2 * dx (dy f) z ^ 2 + dy (dy f) z ^ 2) =
      (∫ z, dx (dx f) z ^ 2) + 2 * (∫ z, dx (dy f) z ^ 2) + ∫ z, dy (dy f) z ^ 2 := by
    have h1 := integral_add (μ := volume) (hI_xx.add (hI_xy.const_mul 2)) hI_yy
    have h2 := integral_add (μ := volume) hI_xx (hI_xy.const_mul 2)
    have h3 := integral_const_mul (μ := volume) (2 : ℝ) (fun z => dx (dy f) z ^ 2)
    dsimp only [Pi.add_apply] at h1
    linarith only [h1, h2, h3]
  have hr : ∫ z : ℂ, (dx (dx f) z + dy (dy f) z) ^ 2 =
      (∫ z, dx (dx f) z ^ 2) + 2 * (∫ z, dx (dx f) z * dy (dy f) z) + ∫ z, dy (dy f) z ^ 2 := by
    have he : (fun z => (dx (dx f) z + dy (dy f) z) ^ 2) =
        fun z => dx (dx f) z ^ 2 + 2 * (dx (dx f) z * dy (dy f) z) + dy (dy f) z ^ 2 := funext fun z => by ring
    rw [he]
    have h1 := integral_add (μ := volume) (hI_xx.add (hI_cr.const_mul 2)) hI_yy
    have h2 := integral_add (μ := volume) hI_xx (hI_cr.const_mul 2)
    have h3 := integral_const_mul (μ := volume) (2 : ℝ) (fun z => dx (dx f) z * dy (dy f) z)
    dsimp only [Pi.add_apply] at h1
    linarith only [h1, h2, h3]
  rw [hl, hr, hcross]

/-- Fundamental `L²` div-curl identity: `∫ (|∇u|² + |∇v|²) = ∫ ((v_x - u_y)² + (u_x + v_y)²)` for `u, v ∈ C_c^∞(ℂ)`. -/
lemma integral_grad_sq_eq_curl_sq_add_div_sq {u v : ℂ → ℝ}
    (hu : ContDiff ℝ smTop u) (hv : ContDiff ℝ smTop v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v) :
    ∫ z : ℂ, (dx u z ^ 2 + dy u z ^ 2 + dx v z ^ 2 + dy v z ^ 2) =
      ∫ z : ℂ, ((dx v z - dy u z) ^ 2 + (dx u z + dy v z) ^ 2) := by
  have hcross : ∫ z : ℂ, dx u z * dy v z = ∫ z : ℂ, dy u z * dx v z := by
    have h1 := ibp_x_univ hu (contDiff_dy hv) hsu
    have h2 : ∫ z : ℂ, u z * dx (dy v) z = ∫ z : ℂ, u z * dy (dx v) z := by
      congr 1; ext z; rw [dx_dy_comm hv z]
    have h3 := ibp_y_univ hu (contDiff_dx hv) hsu
    linarith only [h1, h2, h3]
  have hI_ux : Integrable (fun z => dx u z ^ 2) := int_sq_cs (contDiff_dx hu) (hasCompactSupport_dx hsu)
  have hI_uy : Integrable (fun z => dy u z ^ 2) := int_sq_cs (contDiff_dy hu) (hasCompactSupport_dy hsu)
  have hI_vx : Integrable (fun z => dx v z ^ 2) := int_sq_cs (contDiff_dx hv) (hasCompactSupport_dx hsv)
  have hI_vy : Integrable (fun z => dy v z ^ 2) := int_sq_cs (contDiff_dy hv) (hasCompactSupport_dy hsv)
  have hI_c1 : Integrable (fun z => dx u z * dy v z) := int_mul_cs (contDiff_dx hu) (contDiff_dy hv) (hasCompactSupport_dx hsu)
  have hI_c2 : Integrable (fun z => dy u z * dx v z) := int_mul_cs (contDiff_dy hu) (contDiff_dx hv) (hasCompactSupport_dy hsu)
  have he : (fun z => (dx v z - dy u z) ^ 2 + (dx u z + dy v z) ^ 2) =
      fun z => (dx u z ^ 2 + dy u z ^ 2 + dx v z ^ 2 + dy v z ^ 2) + (2 * (dx u z * dy v z) - 2 * (dy u z * dx v z)) :=
    funext fun z => by ring
  rw [he]
  have h1 := integral_add (μ := volume) (((hI_ux.add hI_uy).add hI_vx).add hI_vy)
    ((hI_c1.const_mul 2).sub (hI_c2.const_mul 2))
  have h2 := integral_sub (μ := volume) (hI_c1.const_mul 2) (hI_c2.const_mul 2)
  have h3 := integral_const_mul (μ := volume) (2 : ℝ) (fun z => dx u z * dy v z)
  have h4 := integral_const_mul (μ := volume) (2 : ℝ) (fun z => dy u z * dx v z)
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1
  linarith only [h1, h2, h3, h4, hcross]

end GeoMovingDisc