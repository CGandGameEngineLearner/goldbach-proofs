import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.AnalyticExt

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Dirichlet Green's function kernel on the unit disk:
  G(z, w) = log ‖z - w‖ - log ‖1 - conj w * z‖. -/
noncomputable def greenKernel (z w : ℂ) : ℝ :=
  Real.log ‖z - w‖ - Real.log ‖1 - starRingEnd ℂ w * z‖

/-- ∂_x G(z, w) for z ≠ w and conj w * z ≠ 1. -/
noncomputable def greenGradX (z w : ℂ) : ℝ :=
  (z - w).re / ‖z - w‖ ^ 2 + ((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2

/-- ∂_y G(z, w) for z ≠ w and conj w * z ≠ 1. -/
noncomputable def greenGradY (z w : ℂ) : ℝ :=
  (z - w).im / ‖z - w‖ ^ 2 - ((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2

/-- Dirichlet Green potential ψ(z) = (1 / (2π)) ∫_{unitDisk} G(z, w) f(w) dw. -/
noncomputable def greenPsi (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ w in unitDisk, greenKernel z w * f w

/-- Divergence-free vector field a_x = -∂_y ψ. -/
noncomputable def greenAx (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ w in unitDisk, greenGradY z w * f w

/-- Divergence-free vector field a_y = +∂_x ψ. -/
noncomputable def greenAy (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ w in unitDisk, greenGradX z w * f w

/-- Exact Möbius norm-squared identity: ‖1 - conj w * z‖^2 - ‖z - w‖^2 = (1 - ‖z‖^2) * (1 - ‖w‖^2). -/
lemma mobius_norm_sq_sub (z w : ℂ) :
    ‖1 - starRingEnd ℂ w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma norm_sub_le_norm_mobius {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z - w‖ ≤ ‖1 - starRingEnd ℂ w * z‖ := by
  have hdiff := mobius_norm_sq_sub z w
  have hnn : 0 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  nlinarith [norm_nonneg (z - w), norm_nonneg (1 - starRingEnd ℂ w * z)]

lemma norm_sub_le_norm_mobius_ext {z w : ℂ} (hz : 1 ≤ ‖z‖) (_hw : ‖w‖ ≤ 1) :
    ‖1 - starRingEnd ℂ w * z‖ ≤ ‖z - w‖ := by
  have hdiff := mobius_norm_sq_sub z w
  have hnp : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  nlinarith [norm_nonneg (z - w), norm_nonneg (1 - starRingEnd ℂ w * z)]

lemma norm_mobius_ge_one_sub {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ w * z‖ := by
  have h1 : ‖(1 : ℂ)‖ - ‖starRingEnd ℂ w * z‖ ≤ ‖(1 : ℂ) - starRingEnd ℂ w * z‖ := norm_sub_norm_le _ _
  simp only [norm_one, norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg w, norm_nonneg z]

lemma norm_mobius_pos {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    0 < ‖1 - starRingEnd ℂ w * z‖ := by
  linarith [norm_mobius_ge_one_sub hz hw.le]

lemma greenKernel_eq_zero_of_norm_eq_one {z w : ℂ} (hz : ‖z‖ = 1) (_hw : ‖w‖ < 1) :
    greenKernel z w = 0 := by
  unfold greenKernel
  have hsq : ‖1 - starRingEnd ℂ w * z‖ ^ 2 = ‖z - w‖ ^ 2 := by
    have := mobius_norm_sq_sub z w; rw [hz] at this; linarith
  have heq : ‖1 - starRingEnd ℂ w * z‖ = ‖z - w‖ := by
    nlinarith [norm_nonneg (1 - starRingEnd ℂ w * z), norm_nonneg (z - w)]
  rw [heq, sub_self]

lemma greenKernel_kelvin {z w : ℂ} (hz : z ≠ 0) (hzw : z ≠ w) (hm : 1 - starRingEnd ℂ w * z ≠ 0) :
    greenKernel (1 / starRingEnd ℂ z) w = -greenKernel z w := by
  unfold greenKernel
  have hcz : starRingEnd ℂ z ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hz
  have h1 : ‖1 / starRingEnd ℂ z - w‖ = ‖1 - starRingEnd ℂ w * z‖ / ‖z‖ := by
    rw [show 1 / starRingEnd ℂ z - w = (1 - w * starRingEnd ℂ z) / starRingEnd ℂ z by field_simp [hcz],
        norm_div, Complex.norm_conj]
    congr 1
    rw [show 1 - w * starRingEnd ℂ z = starRingEnd ℂ (1 - starRingEnd ℂ w * z) by simp, Complex.norm_conj]
  have h2 : ‖1 - starRingEnd ℂ w * (1 / starRingEnd ℂ z)‖ = ‖z - w‖ / ‖z‖ := by
    rw [show 1 - starRingEnd ℂ w * (1 / starRingEnd ℂ z) = (starRingEnd ℂ z - starRingEnd ℂ w) / starRingEnd ℂ z by field_simp [hcz],
        norm_div, Complex.norm_conj, ← map_sub, Complex.norm_conj]
  rw [h1, h2, Real.log_div (norm_pos_iff.2 hm).ne' (norm_pos_iff.2 hz).ne',
      Real.log_div (norm_pos_iff.2 (sub_ne_zero.2 hzw)).ne' (norm_pos_iff.2 hz).ne']
  ring

lemma greenGrad_norm_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) (hzw : z ≠ w) :
    greenGradX z w ^ 2 + greenGradY z w ^ 2 ≤ (2 / ‖z - w‖) ^ 2 := by
  have hd_pos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have hm_pos : 0 < ‖1 - starRingEnd ℂ w * z‖ := norm_mobius_pos hz hw
  have hle := norm_sub_le_norm_mobius hz hw.le
  set u := (z - w) / ((‖z - w‖ ^ 2 : ℝ) : ℂ)
  set v := ((1 - starRingEnd ℂ w * z) * w) / ((‖1 - starRingEnd ℂ w * z‖ ^ 2 : ℝ) : ℂ)
  have hx : greenGradX z w = u.re + v.re := by
    unfold greenGradX u v
    rw [Complex.div_ofReal_re, Complex.div_ofReal_re]
  have hy : greenGradY z w = u.im + v.im := by
    unfold greenGradY u v
    rw [Complex.div_ofReal_im, Complex.div_ofReal_im]
    have hre : ((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re = -((1 - starRingEnd ℂ w * z) * w).im := by
      rw [show (1 - starRingEnd ℂ w * z) * (Complex.I * w) = Complex.I * ((1 - starRingEnd ℂ w * z) * w) by ring]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    rw [hre]; ring
  have hsq : greenGradX z w ^ 2 + greenGradY z w ^ 2 = ‖u + v‖ ^ 2 := by
    rw [norm_sq_eq_re_im, Complex.add_re, Complex.add_im, hx, hy]
  rw [hsq]
  have hu : ‖u‖ = 1 / ‖z - w‖ := by
    unfold u; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    field_simp [hd_pos.ne']
  have hv : ‖v‖ ≤ 1 / ‖z - w‖ := by
    unfold v; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖1 - starRingEnd ℂ w * z‖ * ‖w‖ / ‖1 - starRingEnd ℂ w * z‖ ^ 2
        = ‖w‖ / ‖1 - starRingEnd ℂ w * z‖ := by field_simp [hm_pos.ne']
      _ ≤ 1 / ‖1 - starRingEnd ℂ w * z‖ := by gcongr
      _ ≤ 1 / ‖z - w‖ := one_div_le_one_div_of_le hd_pos hle
  have htr : ‖u + v‖ ≤ 2 / ‖z - w‖ := by
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 1 / ‖z - w‖ + 1 / ‖z - w‖ := by linarith
      _ = 2 / ‖z - w‖ := by ring
  exact pow_le_pow_left₀ (norm_nonneg _) htr 2

lemma greenGradX_abs_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) (hzw : z ≠ w) :
    |greenGradX z w| ≤ 2 / ‖z - w‖ := by
  have := greenGrad_norm_le hz hw hzw
  have hd_pos : 0 < 2 / ‖z - w‖ := by have := norm_pos_iff.2 (sub_ne_zero.2 hzw); positivity
  nlinarith [sq_abs (greenGradX z w), sq_nonneg (greenGradY z w)]

lemma greenGradY_abs_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) (hzw : z ≠ w) :
    |greenGradY z w| ≤ 2 / ‖z - w‖ := by
  have := greenGrad_norm_le hz hw hzw
  have hd_pos : 0 < 2 / ‖z - w‖ := by have := norm_pos_iff.2 (sub_ne_zero.2 hzw); positivity
  nlinarith [sq_abs (greenGradY z w), sq_nonneg (greenGradX z w)]

lemma greenKernel_hasDerivAt_x {z w : ℂ} (hzw : z ≠ w) (hm : 1 - starRingEnd ℂ w * z ≠ 0) :
    HasDerivAt (fun t : ℝ => greenKernel (z + (t : ℂ)) w) (greenGradX z w) 0 := by
  unfold greenKernel greenGradX
  have h1 : HasDerivAt (fun t : ℝ => ‖z + (t : ℂ) - w‖ ^ 2) (2 * (z - w).re) 0 := by
    rw [show (fun t : ℝ => ‖z + (t : ℂ) - w‖ ^ 2) = fun t : ℝ => ((z - w).re + t) ^ 2 + (z - w).im ^ 2 from
      funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (z - w).re).pow 2).add_const _).congr_deriv (by simp only [id_eq]; ring)
  have h1p : 0 < ‖z - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hzw))
  have hl1 : HasDerivAt (fun t : ℝ => Real.log ‖z + (t : ℂ) - w‖) ((z - w).re / ‖z - w‖ ^ 2) 0 := by
    have heq : (fun t : ℝ => Real.log ‖z + (t : ℂ) - w‖) = fun t : ℝ => (1 / 2 : ℝ) * Real.log (‖z + (t : ℂ) - w‖ ^ 2) := by
      funext t; rw [Real.log_pow]; push_cast; ring
    rw [heq]
    have hlog := (h1.log (by simpa using h1p.ne')).const_mul (1 / 2 : ℝ)
    exact hlog.congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun t : ℝ => ‖1 - starRingEnd ℂ w * (z + (t : ℂ))‖ ^ 2)
      (-2 * ((1 - starRingEnd ℂ w * z) * w).re) 0 := by
    have hc : HasDerivAt (fun t : ℝ => 1 - starRingEnd ℂ w * (z + (t : ℂ))) (-starRingEnd ℂ w) 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have : (fun s : ℝ => (1 - starRingEnd ℂ w * (z + ((0 + s : ℝ) : ℂ))) -
          (1 - starRingEnd ℂ w * (z + ((0 : ℝ) : ℂ))) - s • (-starRingEnd ℂ w)) = fun _ => 0 := by
        funext s; rw [Complex.real_smul]; push_cast; ring
      rw [this]; exact Asymptotics.isLittleO_zero _ _
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc
    change HasDerivAt (fun t : ℝ => (1 - starRingEnd ℂ w * (z + (t : ℂ))).re) (-starRingEnd ℂ w).re 0 at hr
    change HasDerivAt (fun t : ℝ => (1 - starRingEnd ℂ w * (z + (t : ℂ))).im) (-starRingEnd ℂ w).im 0 at hi
    rw [show (fun t : ℝ => ‖1 - starRingEnd ℂ w * (z + (t : ℂ))‖ ^ 2) =
      fun t : ℝ => (1 - starRingEnd ℂ w * (z + (t : ℂ))).re ^ 2 + (1 - starRingEnd ℂ w * (z + (t : ℂ))).im ^ 2 from
      funext fun t => norm_sq_eq_re_im _]
    refine ((hr.pow 2).add (hi.pow 2)).congr_deriv ?_
    simp [Complex.mul_re]; ring
  have h2p : 0 < ‖1 - starRingEnd ℂ w * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hm)
  have hl2 : HasDerivAt (fun t : ℝ => Real.log ‖1 - starRingEnd ℂ w * (z + (t : ℂ))‖)
      (-((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) 0 := by
    have heq : (fun t : ℝ => Real.log ‖1 - starRingEnd ℂ w * (z + (t : ℂ))‖) =
        fun t : ℝ => (1 / 2 : ℝ) * Real.log (‖1 - starRingEnd ℂ w * (z + (t : ℂ))‖ ^ 2) := by
      funext t; rw [Real.log_pow]; push_cast; ring
    rw [heq]
    have hlog := (h2.log (by simpa using h2p.ne')).const_mul (1 / 2 : ℝ)
    exact hlog.congr_deriv (by simp; ring)
  exact (hl1.sub hl2).congr_deriv (by ring)

lemma greenKernel_hasDerivAt_y {z w : ℂ} (hzw : z ≠ w) (hm : 1 - starRingEnd ℂ w * z ≠ 0) :
    HasDerivAt (fun t : ℝ => greenKernel (z + Complex.I * (t : ℂ)) w) (greenGradY z w) 0 := by
  unfold greenKernel greenGradY
  have h1 : HasDerivAt (fun t : ℝ => ‖z + Complex.I * (t : ℂ) - w‖ ^ 2) (2 * (z - w).im) 0 := by
    rw [show (fun t : ℝ => ‖z + Complex.I * (t : ℂ) - w‖ ^ 2) = fun t : ℝ => (z - w).re ^ 2 + ((z - w).im + t) ^ 2 from
      funext fun t => by rw [norm_sq_eq_re_im]; simp; ring]
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (z - w).im).pow 2).const_add _).congr_deriv (by simp only [id_eq]; ring)
  have h1p : 0 < ‖z - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hzw))
  have hl1 : HasDerivAt (fun t : ℝ => Real.log ‖z + Complex.I * (t : ℂ) - w‖) ((z - w).im / ‖z - w‖ ^ 2) 0 := by
    have heq : (fun t : ℝ => Real.log ‖z + Complex.I * (t : ℂ) - w‖) =
        fun t : ℝ => (1 / 2 : ℝ) * Real.log (‖z + Complex.I * (t : ℂ) - w‖ ^ 2) := by
      funext t; rw [Real.log_pow]; push_cast; ring
    rw [heq]
    have hlog := (h1.log (by simpa using h1p.ne')).const_mul (1 / 2 : ℝ)
    exact hlog.congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun t : ℝ => ‖1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))‖ ^ 2)
      (2 * ((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re) 0 := by
    have hc : HasDerivAt (fun t : ℝ => 1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ)))
        (-(starRingEnd ℂ w * Complex.I)) 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have : (fun s : ℝ => (1 - starRingEnd ℂ w * (z + Complex.I * ((0 + s : ℝ) : ℂ))) -
          (1 - starRingEnd ℂ w * (z + Complex.I * ((0 : ℝ) : ℂ))) - s • (-(starRingEnd ℂ w * Complex.I))) = fun _ => 0 := by
        funext s; rw [Complex.real_smul]; push_cast; ring
      rw [this]; exact Asymptotics.isLittleO_zero _ _
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc
    change HasDerivAt (fun t : ℝ => (1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))).re) (-(starRingEnd ℂ w * Complex.I)).re 0 at hr
    change HasDerivAt (fun t : ℝ => (1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))).im) (-(starRingEnd ℂ w * Complex.I)).im 0 at hi
    rw [show (fun t : ℝ => ‖1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))‖ ^ 2) =
      fun t : ℝ => (1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))).re ^ 2 +
        (1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))).im ^ 2 from
      funext fun t => norm_sq_eq_re_im _]
    refine ((hr.pow 2).add (hi.pow 2)).congr_deriv ?_
    simp [Complex.mul_re, Complex.mul_im]; ring
  have h2p : 0 < ‖1 - starRingEnd ℂ w * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hm)
  have hl2 : HasDerivAt (fun t : ℝ => Real.log ‖1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))‖)
      (((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) 0 := by
    have heq : (fun t : ℝ => Real.log ‖1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))‖) =
        fun t : ℝ => (1 / 2 : ℝ) * Real.log (‖1 - starRingEnd ℂ w * (z + Complex.I * (t : ℂ))‖ ^ 2) := by
      funext t; rw [Real.log_pow]; push_cast; ring
    rw [heq]
    have hlog := (h2.log (by simpa using h2p.ne')).const_mul (1 / 2 : ℝ)
    exact hlog.congr_deriv (by simp; ring)
  exact (hl1.sub hl2).congr_deriv (by ring)

/-- Polar-coordinate lintegral for radial nonnegative measurable functions on ball z₀ R. -/
lemma lintegral_ball_radial (z₀ : ℂ) {R : ℝ} (_hR : 0 ≤ R) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ w in ball z₀ R, g ‖w - z₀‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r * g r := by
  have hshift : MeasurePreserving (fun w : ℂ => w + z₀) volume volume := measurePreserving_add_right volume z₀
  have hpre : (fun w : ℂ => w + z₀) ⁻¹' ball z₀ R = ball (0 : ℂ) R := by
    ext w; simp [mem_ball, dist_eq_norm]
  have h0 : ∫⁻ w in ball z₀ R, g ‖w - z₀‖ = ∫⁻ w in ball (0 : ℂ) R, g ‖w‖ := by
    have := hshift.setLIntegral_comp_preimage_emb (Homeomorph.addRight z₀).measurableEmbedding
      (fun w : ℂ => g ‖w - z₀‖) (ball z₀ R)
    rw [hpre] at this
    simpa using this.symm
  rw [h0, ← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hrew : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator (fun w => g ‖w‖) (Complex.polarCoord.symm p) =
        (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1) p := fun p hp => by
    have hr_pos : 0 < p.1 := hp.1
    have hθ : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
    rw [smul_eq_mul]
    by_cases hr : p.1 < R
    · have hmemB : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, hnorm]; exact hr
      have hmemP : p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hr_pos, hr⟩, hθ⟩
      rw [indicator_of_mem hmemB, indicator_of_mem hmemP, hnorm]
    · have hmemB : Complex.polarCoord.symm p ∉ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, hnorm]; exact hr
      have hmemP : p ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := fun h => hr h.1.2
      rw [indicator_of_notMem hmemB, indicator_of_notMem hmemP, mul_zero]
  refine (setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hrew).trans ?_
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]; exact prod_mono (fun _ h => h.1) subset_rfl
  rw [← lintegral_indicator Complex.polarCoord.open_target.measurableSet,
      show Complex.polarCoord.target.indicator
          ((Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1)) =
        (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1) from
        funext fun p => by
          by_cases hp : p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
          · rw [indicator_of_mem (hsub hp), indicator_of_mem hp]
          · rw [indicator_of_notMem hp]
            by_cases ht : p ∈ Complex.polarCoord.target
            · rw [indicator_of_mem ht, indicator_of_notMem hp]
            · rw [indicator_of_notMem ht],
      lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) =
      (volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hprod, MeasureTheory.lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1)
    (((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  rw [MeasureTheory.lintegral_mul_const (ENNReal.ofReal (2 * Real.pi)) (f := fun r => ENNReal.ofReal r * g r) (ENNReal.measurable_ofReal.mul hg), mul_comm]

/-- Polar-coordinate lintegral for radial nonnegative measurable functions on annulus r₁ ≤ ‖w - z₀‖ < r₂. -/
lemma lintegral_annulus_radial (z₀ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (_h12 : r₁ ≤ r₂)
    {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ w in ball z₀ r₂ \ ball z₀ r₁, g ‖w - z₀‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal r * g r := by
  have hshift : MeasurePreserving (fun w : ℂ => w + z₀) volume volume := measurePreserving_add_right volume z₀
  have hpre : (fun w : ℂ => w + z₀) ⁻¹' (ball z₀ r₂ \ ball z₀ r₁) = ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁ := by
    ext w; simp [mem_ball, dist_eq_norm]
  have h0 : ∫⁻ w in ball z₀ r₂ \ ball z₀ r₁, g ‖w - z₀‖ =
      ∫⁻ w in ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁, g ‖w‖ := by
    have := hshift.setLIntegral_comp_preimage_emb (Homeomorph.addRight z₀).measurableEmbedding
      (fun w : ℂ => g ‖w - z₀‖) (ball z₀ r₂ \ ball z₀ r₁)
    rw [hpre] at this; simpa using this.symm
  rw [h0, ← lintegral_indicator (measurableSet_ball.diff measurableSet_ball),
      ← Complex.lintegral_comp_polarCoord_symm]
  have hrew : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁).indicator (fun w => g ‖w‖)
        (Complex.polarCoord.symm p) =
      (Ico r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1) p := fun p hp => by
    have hr_pos : 0 < p.1 := hp.1
    have hθ : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
    rw [smul_eq_mul]
    by_cases hmem : r₁ ≤ p.1 ∧ p.1 < r₂
    · have hB : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁ :=
        ⟨by rw [mem_ball_zero_iff, hnorm]; exact hmem.2, by rw [mem_ball_zero_iff, hnorm]; exact not_lt.2 hmem.1⟩
      rw [indicator_of_mem hB, indicator_of_mem (show p ∈ Ico r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi from ⟨hmem, hθ⟩), hnorm]
    · have hB : Complex.polarCoord.symm p ∉ ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁ := by
        intro h; simp only [Set.mem_sdiff, mem_ball_zero_iff, hnorm, not_lt] at h; exact hmem ⟨h.2, h.1⟩
      have hP : p ∉ Ico r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi := fun h => hmem h.1
      rw [indicator_of_notMem hB, indicator_of_notMem hP, mul_zero]
  refine (setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hrew).trans ?_
  have hprod_ico : (volume : Measure (ℝ × ℝ)).restrict (Ico r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi) =
      (volume.restrict (Ico r₁ r₂)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hsub_ico : Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]; exact prod_mono (fun _ h => lt_of_le_of_lt hr₁ h.1) subset_rfl
  have hstep_eq : ∫⁻ p in Complex.polarCoord.target,
      (Ico r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1) p =
      ∫⁻ p in Ico r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * g p.1 := by
    rw [lintegral_indicator (measurableSet_Ico.prod measurableSet_Ioo),
        Measure.restrict_restrict (measurableSet_Ico.prod measurableSet_Ioo)]
    refine le_antisymm (lintegral_mono_set inter_subset_left) ?_
    have hstep : ∫⁻ p in Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * g p.1 ≤
        ∫⁻ p in Ico r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi ∩ Complex.polarCoord.target, ENNReal.ofReal p.1 * g p.1 :=
      lintegral_mono_set fun p hp => ⟨⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩, hsub_ico hp⟩
    have heq_ico : ∫⁻ p in Ico r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * g p.1 =
        ∫⁻ p in Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * g p.1 := by
      have hprod_ioo : (volume : Measure (ℝ × ℝ)).restrict (Ioo r₁ r₂ ×ˢ Ioo (-Real.pi) Real.pi) =
          (volume.restrict (Ioo r₁ r₂)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [hprod_ico, hprod_ioo,
          MeasureTheory.lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1)
            (((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable),
          MeasureTheory.lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1)
            (((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable)]
      exact setLIntegral_congr Ioo_ae_eq_Ico.symm
    exact heq_ico.le.trans hstep
  rw [hstep_eq, hprod_ico, MeasureTheory.lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1)
    (((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring,
      MeasureTheory.lintegral_mul_const (ENNReal.ofReal (2 * Real.pi)) (f := fun r => ENNReal.ofReal r * g r) (ENNReal.measurable_ofReal.mul hg), mul_comm]
  congr 1
  exact setLIntegral_congr Ioo_ae_eq_Ico.symm

/-- Exact lintegral of ‖w - z₀‖⁻¹ on ball z₀ R: equals 2 * π * R. -/
lemma lintegral_inv_norm_ball (z₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ w in ball z₀ R, ENNReal.ofReal ‖w - z₀‖⁻¹ = ENNReal.ofReal (2 * Real.pi * R) := by
  rw [lintegral_ball_radial z₀ hR (g := fun r => ENNReal.ofReal r⁻¹) (ENNReal.measurable_ofReal.comp measurable_inv)]
  have hcongr : ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r * ENNReal.ofReal r⁻¹ =
      ∫⁻ _ in Ioo (0 : ℝ) R, (1 : ENNReal) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [← ENNReal.ofReal_mul hr.1.le, mul_inv_cancel₀ hr.1.ne', ENNReal.ofReal_one]
  rw [hcongr, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]

/-- Exact polar-coordinate integral of ‖w - z₀‖⁻¹ on ball z₀ R: equals 2 * π * R. -/
lemma integral_inv_norm_ball (z₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun w : ℂ => ‖w - z₀‖⁻¹) (ball z₀ R) volume ∧
    ∫ w in ball z₀ R, ‖w - z₀‖⁻¹ = 2 * Real.pi * R := by
  have hm : AEStronglyMeasurable (fun w : ℂ => ‖w - z₀‖⁻¹) (volume.restrict (ball z₀ R)) :=
    ((continuous_id.sub continuous_const).norm.measurable.inv).aestronglyMeasurable
  have hfin : ∫⁻ w in ball z₀ R, ‖‖w - z₀‖⁻¹‖ₑ = ENNReal.ofReal (2 * Real.pi * R) := by
    have heq : (fun w : ℂ => ‖‖w - z₀‖⁻¹‖ₑ) = fun w => ENNReal.ofReal ‖w - z₀‖⁻¹ :=
      funext fun w => by rw [Real.eNorm_eq_ofReal (by positivity)]
    rw [heq, lintegral_inv_norm_ball z₀ hR]
  refine ⟨⟨hm, by rw [hasFiniteIntegral_iff_eNorm, hfin]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  have hnn : ∀ w : ℂ, 0 ≤ ‖w - z₀‖⁻¹ := fun w => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm,
      lintegral_inv_norm_ball z₀ hR, ENNReal.toReal_ofReal (by positivity)]

/-- Bound on ∫⁻_{ball z₀ R} ‖w - z₀‖⁻¹ * log (1 / ‖w - z₀‖) ≤ 2 * π * R * (1 - log R) for 0 < R ≤ 1. -/
lemma lintegral_inv_norm_mul_log_ball (z₀ : ℂ) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∫⁻ w in ball z₀ R, ENNReal.ofReal (‖w - z₀‖⁻¹ * Real.log (1 / ‖w - z₀‖)) ≤
      ENNReal.ofReal (2 * Real.pi * R * (1 - Real.log R)) := by
  have hg_m : Measurable (fun r : ℝ => ENNReal.ofReal (r⁻¹ * Real.log (1 / r))) :=
    ENNReal.measurable_ofReal.comp (measurable_inv.mul (Real.measurable_log.comp (measurable_const.div measurable_id)))
  rw [lintegral_ball_radial z₀ hR0.le hg_m]
  have hcongr : ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r * ENNReal.ofReal (r⁻¹ * Real.log (1 / r)) =
      ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (Real.log (1 / r)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [← ENNReal.ofReal_mul hr.1.le, ← mul_assoc, mul_inv_cancel₀ hr.1.ne', one_mul]
  rw [hcongr]
  have hle_eps : ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (Real.log (1 / r)) ≤
      ENNReal.ofReal (R * (1 - Real.log R)) := by
    have hlog_nn : ∀ r ∈ Ioo (0 : ℝ) R, 0 ≤ Real.log (1 / r) := fun r hr =>
      Real.log_nonneg ((one_le_div hr.1).2 (hr.2.le.trans hR1))
    -- Express via monotone limit of ∫_{ε}^{R} log (1 / r) dr = R (1 - log R) - ε (1 - log ε) ≤ R (1 - log R)!
    have hIoo_lim : ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (Real.log (1 / r)) =
        ⨆ n : ℕ, ∫⁻ r in Ioo (R / ((n : ℝ) + 2)) R, ENNReal.ofReal (Real.log (1 / r)) := by
      set g : ℝ → ENNReal := fun r => ENNReal.ofReal (Real.log (1 / r))
      have hgm : Measurable g :=
        ENNReal.measurable_ofReal.comp (Real.measurable_log.comp (measurable_const.div measurable_id))
      have hmono : Monotone (fun n : ℕ => (Ioo (R / ((n : ℝ) + 2)) R).indicator g) := fun m n hmn r => by
        by_cases hm : r ∈ Ioo (R / ((m : ℝ) + 2)) R
        · have hdiv : R / ((n : ℝ) + 2) ≤ R / ((m : ℝ) + 2) :=
            div_le_div_of_nonneg_left hR0.le (by positivity) (by gcongr)
          dsimp only
          have hm' : r ∈ Ioo (R / ((n : ℝ) + 2)) R := ⟨lt_of_le_of_lt hdiv hm.1, hm.2⟩
          rw [indicator_of_mem hm, indicator_of_mem hm']
        · dsimp only
          rw [indicator_of_notMem hm]; exact bot_le
      have hsup : ∀ r : ℝ, (Ioo (0 : ℝ) R).indicator g r =
          ⨆ n : ℕ, (Ioo (R / ((n : ℝ) + 2)) R).indicator g r := fun r => by
        by_cases hr : r ∈ Ioo (0 : ℝ) R
        · rw [indicator_of_mem hr]
          obtain ⟨n, hn⟩ := exists_nat_gt (R / r)
          have hdiv : R / ((n : ℝ) + 2) < r := by
            rw [div_lt_iff₀ (by positivity)]
            have : R < (n : ℝ) * r := (div_lt_iff₀ hr.1).1 hn
            nlinarith [hr.1]
          refine le_antisymm ?_ (iSup_le fun k => by
            by_cases hk : r ∈ Ioo (R / ((k : ℝ) + 2)) R
            · rw [indicator_of_mem hk]
            · rw [indicator_of_notMem hk]; exact bot_le)
          have hmem_n : r ∈ Ioo (R / ((n : ℝ) + 2)) R := ⟨hdiv, hr.2⟩
          exact le_iSup_of_le n (by rw [indicator_of_mem hmem_n])
        · rw [indicator_of_notMem hr]
          refine le_antisymm bot_le (iSup_le fun n => ?_)
          have hnm : r ∉ Ioo (R / ((n : ℝ) + 2)) R := fun h => hr ⟨lt_trans (by positivity) h.1, h.2⟩
          rw [indicator_of_notMem hnm]
      rw [← lintegral_indicator measurableSet_Ioo,
          show (Ioo (0 : ℝ) R).indicator g = fun r => ⨆ n : ℕ, (Ioo (R / ((n : ℝ) + 2)) R).indicator g r from funext hsup,
          lintegral_iSup (fun n => hgm.indicator measurableSet_Ioo) hmono]
      congr 1; funext n; exact lintegral_indicator measurableSet_Ioo _
    rw [hIoo_lim]
    refine iSup_le fun n => ?_
    set ε := R / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hεR : ε < R := div_lt_self hR0 (by linarith)
    have hcont : ContinuousOn (fun r : ℝ => Real.log (1 / r)) (Icc ε R) := fun r hr =>
      ((continuousAt_const.div continuousAt_id (by linarith [hr.1] : r ≠ 0)).log
        (div_ne_zero one_ne_zero (by linarith [hr.1]))).continuousWithinAt
    have hint : IntegrableOn (fun r : ℝ => Real.log (1 / r)) (Ioo ε R) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have heq : ∫⁻ r in Ioo ε R, ENNReal.ofReal (Real.log (1 / r)) =
        ENNReal.ofReal (∫ r in Ioo ε R, Real.log (1 / r)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
          hlog_nn r ⟨lt_trans hε0 hr.1, hr.2⟩)]
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεR.le]
    have hhd : ∀ r ∈ uIcc ε R, HasDerivAt (fun t : ℝ => t * (1 - Real.log t)) (Real.log (1 / r)) r := fun r hr => by
      have hge : ε ≤ r := (by simpa [uIcc_of_le hεR.le] using hr : ε ≤ r ∧ r ≤ R).1
      have hrp : 0 < r := lt_of_lt_of_le hε0 hge
      have h1 := (hasDerivAt_id r).mul ((hasDerivAt_const r 1).sub (Real.hasDerivAt_log hrp.ne'))
      refine h1.congr_deriv ?_
      rw [one_div, Real.log_inv]; simp only [Pi.sub_apply, id_eq]; field_simp [hrp.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
      (hcont.intervalIntegrable_of_Icc hεR.le)]
    have hε_log : 0 ≤ ε * (1 - Real.log ε) := by
      have : Real.log ε ≤ 0 := Real.log_nonpos hε0.le (hεR.le.trans hR1)
      nlinarith
    linarith
  calc ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (Real.log (1 / r))
      ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (R * (1 - Real.log R)) := by gcongr
    _ = ENNReal.ofReal (2 * Real.pi * R * (1 - Real.log R)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- Elementary inequality: |log r| ≤ 2 * r⁻¹ for all r ∈ (0, 1]. -/
lemma abs_log_le_two_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |Real.log r| ≤ 2 * r⁻¹ := by
  rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1), ← Real.log_inv]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hr0)
  linarith [inv_pos.2 hr0]

/-- Elementary inequality: log t ≤ 2 * √t for all t > 0. -/
lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [show (2 : ℝ) * Real.log (Real.sqrt t) = Real.log (Real.sqrt t ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.sq_sqrt ht.le]
  linarith

/-- Uniform log-kernel bound: ∫⁻_{ball 0 1} log(1/‖w‖) * ‖w - y‖⁻¹ ≤ 4 * π for ALL y ∈ ℂ! -/
lemma lintegral_log_mul_inv_norm_le (y : ℂ) :
    ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (Real.log (1 / ‖w‖) * ‖w - y‖⁻¹) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  have hpt : ∀ w ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (Real.log (1 / ‖w‖) * ‖w - y‖⁻¹) ≤
        ENNReal.ofReal (‖w‖⁻¹ * Real.log (1 / ‖w‖)) +
        ENNReal.ofReal (‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖)) := fun w hw => by
    by_cases hw0 : w = 0
    · subst hw0; simp
    by_cases hwy : w = y
    · subst hwy; simp
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hw_lt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
    have hwy_pos : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hwy)
    by_cases hle : ‖w‖ ≤ ‖w - y‖
    · refine le_trans ?_ le_self_add
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_nn : 0 ≤ Real.log (1 / ‖w‖) := Real.log_nonneg ((one_le_div hw_pos).2 hw_lt.le)
      calc Real.log (1 / ‖w‖) * ‖w - y‖⁻¹
          ≤ Real.log (1 / ‖w‖) * ‖w‖⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hw_pos hle) hlog_nn
        _ = ‖w‖⁻¹ * Real.log (1 / ‖w‖) := mul_comm _ _
    · push Not at hle
      refine le_trans ?_ le_add_self
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_le : Real.log (1 / ‖w‖) ≤ Real.log (1 / ‖w - y‖) :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le hwy_pos hle.le)
      calc Real.log (1 / ‖w‖) * ‖w - y‖⁻¹
          ≤ Real.log (1 / ‖w - y‖) * ‖w - y‖⁻¹ := mul_le_mul_of_nonneg_right hlog_le (by positivity)
        _ = ‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖) := mul_comm _ _
  have h1 : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w‖⁻¹ * Real.log (1 / ‖w‖)) ≤
      ENNReal.ofReal (2 * Real.pi) := by
    have := lintegral_inv_norm_mul_log_ball (0 : ℂ) (R := 1) (by norm_num) (le_refl 1)
    simpa using this
  have h2 : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖)) ≤
      ENNReal.ofReal (2 * Real.pi) := by
    have hsplit : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖)) =
        ∫⁻ w in ball (0 : ℂ) 1 ∩ ball y 1, ENNReal.ofReal (‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖)) := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator (measurableSet_ball.inter measurableSet_ball)]
      congr 1; funext w
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · by_cases hwy : w ∈ ball y 1
        · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ ball (0 : ℂ) 1 ∩ ball y 1 from ⟨hw, hwy⟩)]
        · rw [indicator_of_mem hw, indicator_of_notMem (fun (h : w ∈ ball (0 : ℂ) 1 ∩ ball y 1) => hwy h.2)]
          have hge : 1 ≤ ‖w - y‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hwy
          have hlog_np : Real.log (1 / ‖w - y‖) ≤ 0 :=
            Real.log_nonpos (by positivity) ((div_le_one (by linarith)).2 hge)
          exact ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_np)
      · rw [indicator_of_notMem hw, indicator_of_notMem (fun (h : w ∈ ball (0 : ℂ) 1 ∩ ball y 1) => hw h.1)]
    rw [hsplit]
    calc ∫⁻ w in ball (0 : ℂ) 1 ∩ ball y 1, ENNReal.ofReal (‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖))
        ≤ ∫⁻ w in ball y 1, ENNReal.ofReal (‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖)) :=
            lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (2 * Real.pi) := by
            have := lintegral_inv_norm_mul_log_ball y (R := 1) (by norm_num) (le_refl 1)
            simpa using this
  have hm1 : Measurable (fun w : ℂ => ENNReal.ofReal (‖w‖⁻¹ * Real.log (1 / ‖w‖))) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.inv.mul (Real.measurable_log.comp (measurable_const.div measurable_norm)))
  calc ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (Real.log (1 / ‖w‖) * ‖w - y‖⁻¹)
      ≤ ∫⁻ w in ball (0 : ℂ) 1, (ENNReal.ofReal (‖w‖⁻¹ * Real.log (1 / ‖w‖)) +
          ENNReal.ofReal (‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖))) := setLIntegral_mono' measurableSet_ball hpt
    _ = (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w‖⁻¹ * Real.log (1 / ‖w‖))) +
        (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w - y‖⁻¹ * Real.log (1 / ‖w - y‖))) := lintegral_add_left hm1 _
    _ ≤ ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) := add_le_add h1 h2
    _ = ENNReal.ofReal (4 * Real.pi) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- Bound on ∫⁻_{ball 0 1} ‖w‖⁻¹ * ‖w - y‖⁻¹ for 0 < ‖y‖ ≤ 4: ≤ 2π * (2 + 4 * max 0 (log (2 / ‖y‖))). -/
lemma lintegral_inv_norm_prod_le {y : ℂ} (hy0 : y ≠ 0) :
    ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹) ≤
      ENNReal.ofReal (4 * Real.pi + 8 * Real.pi * max 0 (Real.log (2 / ‖y‖))) := by
  set s := ‖y‖ / 2
  have hs_pos : 0 < s := by have := norm_pos_iff.2 hy0; positivity
  set A₁ := ball (0 : ℂ) s
  set A₂ := ball y s
  set A₃ := ball (0 : ℂ) 1 \ (A₁ ∪ A₂)
  have hcov : ball (0 : ℂ) 1 ⊆ A₁ ∪ A₂ ∪ A₃ := fun w hw => by
    by_cases h1 : w ∈ A₁; · exact Or.inl (Or.inl h1)
    by_cases h2 : w ∈ A₂; · exact Or.inl (Or.inr h2)
    exact Or.inr ⟨hw, fun h => h.elim h1 h2⟩
  have hI1 : ∫⁻ w in A₁, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹) ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc ∫⁻ w in A₁, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)
        ≤ ∫⁻ w in A₁, ENNReal.ofReal (s⁻¹ * ‖w‖⁻¹) := setLIntegral_mono' measurableSet_ball fun w hw => by
            refine ENNReal.ofReal_le_ofReal ?_
            have hlt : ‖w‖ < s := by simpa [A₁, mem_ball_zero_iff] using hw
            have hge : s ≤ ‖w - y‖ := by
              have := norm_sub_norm_le y w; rw [norm_sub_rev] at this; unfold s at *; linarith
            rw [mul_comm s⁻¹]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hs_pos hge) (by positivity)
      _ = ENNReal.ofReal s⁻¹ * ∫⁻ w in A₁, ENNReal.ofReal ‖w - 0‖⁻¹ := by
            simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 hs_pos.le), sub_zero]
            exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp measurable_norm.inv)
      _ = ENNReal.ofReal (2 * Real.pi) := by
            rw [lintegral_inv_norm_ball 0 hs_pos.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hs_pos.le)]
            congr 1; field_simp [hs_pos.ne']
  have hI2 : ∫⁻ w in A₂, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹) ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc ∫⁻ w in A₂, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)
        ≤ ∫⁻ w in A₂, ENNReal.ofReal (s⁻¹ * ‖w - y‖⁻¹) := setLIntegral_mono' measurableSet_ball fun w hw => by
            refine ENNReal.ofReal_le_ofReal ?_
            have hlt : ‖w - y‖ < s := by simpa [A₂, mem_ball, dist_eq_norm] using hw
            have hge : s ≤ ‖w‖ := by
              have := norm_sub_norm_le y w; rw [norm_sub_rev] at this
              have h2 := norm_sub_le y (y - w)
              simp only [sub_sub_cancel] at h2; rw [norm_sub_rev] at h2
              unfold s at *; linarith
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hs_pos hge) (by positivity)
      _ = ENNReal.ofReal s⁻¹ * ∫⁻ w in A₂, ENNReal.ofReal ‖w - y‖⁻¹ := by
            simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 hs_pos.le)]
            exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).norm.inv))
      _ = ENNReal.ofReal (2 * Real.pi) := by
            rw [lintegral_inv_norm_ball y hs_pos.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hs_pos.le)]
            congr 1; field_simp [hs_pos.ne']
  have hI3 : ∫⁻ w in A₃, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹) ≤
      ENNReal.ofReal (8 * Real.pi * max 0 (Real.log (2 / ‖y‖))) := by
    by_cases hs1 : s < 1
    · have hpt : ∀ w ∈ A₃, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹) ≤ ENNReal.ofReal (4 * (‖w‖ ^ 2)⁻¹) := fun w hw => by
        have hw1 : s ≤ ‖w‖ := by
          have := hw.2; simp only [mem_union, A₁, mem_ball_zero_iff, not_or, not_lt] at this; exact this.1
        have hw2 : s ≤ ‖w - y‖ := by
          have := hw.2; simp only [mem_union, A₂, mem_ball, dist_eq_norm, not_or, not_lt] at this; exact this.2
        have hlb : ‖w‖ / 4 ≤ ‖w - y‖ := by
          by_cases hbig : 2 * ‖y‖ < ‖w‖
          · have := norm_sub_norm_le w y; linarith
          · push Not at hbig; unfold s at hw2; linarith
        refine ENNReal.ofReal_le_ofReal ?_
        have hwp : 0 < ‖w‖ := lt_of_lt_of_le hs_pos hw1
        calc ‖w‖⁻¹ * ‖w - y‖⁻¹
            ≤ ‖w‖⁻¹ * (‖w‖ / 4)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlb) (by positivity)
          _ = 4 * (‖w‖ ^ 2)⁻¹ := by field_simp [hwp.ne']
      have hsub3 : A₃ ⊆ ball (0 : ℂ) 1 \ ball (0 : ℂ) s := fun w hw => ⟨hw.1, fun h => hw.2 (Or.inl h)⟩
      calc ∫⁻ w in A₃, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)
          ≤ ∫⁻ w in A₃, ENNReal.ofReal (4 * (‖w‖ ^ 2)⁻¹) :=
              setLIntegral_mono' (measurableSet_ball.diff (measurableSet_ball.union measurableSet_ball)) hpt
        _ ≤ ∫⁻ w in ball (0 : ℂ) 1 \ ball (0 : ℂ) s, ENNReal.ofReal (4 * (‖w - 0‖ ^ 2)⁻¹) := by
              have heq_f : (fun w : ℂ => ENNReal.ofReal (4 * (‖w‖ ^ 2)⁻¹)) =
                  fun w : ℂ => ENNReal.ofReal (4 * (‖w - 0‖ ^ 2)⁻¹) :=
                funext fun w => by rw [sub_zero]
              rw [heq_f]; exact lintegral_mono_set hsub3
        _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo s 1, ENNReal.ofReal r * ENNReal.ofReal (4 * (r ^ 2)⁻¹) :=
              lintegral_annulus_radial 0 hs_pos.le hs1.le
                (g := fun r => ENNReal.ofReal (4 * (r ^ 2)⁻¹))
                (ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_id.pow_const 2).inv)))
        _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo s 1, ENNReal.ofReal (4 * r⁻¹) := by
              congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
              have hrp : 0 < r := lt_trans hs_pos hr.1
              rw [← ENNReal.ofReal_mul hrp.le]; congr 1
              field_simp [hrp.ne']
        _ = ENNReal.ofReal (8 * Real.pi * Real.log (2 / ‖y‖)) := by
              have hcont : ContinuousOn (fun r : ℝ => 4 * r⁻¹) (Icc s 1) := fun r hr =>
                (continuousAt_const.mul (continuousAt_id.inv₀ (by linarith [hr.1] : r ≠ 0))).continuousWithinAt
              have hint : IntegrableOn (fun r : ℝ => 4 * r⁻¹) (Ioo s 1) volume :=
                (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
              rw [← ofReal_integral_eq_lintegral_ofReal hint
                    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => by have := lt_trans hs_pos hr.1; positivity),
                  ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs1.le]
              have hhd : ∀ r ∈ uIcc s 1, HasDerivAt (fun t : ℝ => 4 * Real.log t) (4 * r⁻¹) r := fun r hr => by
                have hge : s ≤ r := (by simpa [uIcc_of_le hs1.le] using hr : s ≤ r ∧ r ≤ 1).1
                have hrp : 0 < r := lt_of_lt_of_le hs_pos hge
                exact (Real.hasDerivAt_log hrp.ne').const_mul 4
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hcont.intervalIntegrable_of_Icc hs1.le),
                  Real.log_one, mul_zero, zero_sub, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have : -Real.log s = Real.log (2 / ‖y‖) := by
                rw [← Real.log_inv]; congr 1; unfold s; field_simp
              rw [← this]; ring
        _ ≤ ENNReal.ofReal (8 * Real.pi * max 0 (Real.log (2 / ‖y‖))) := by
              refine ENNReal.ofReal_le_ofReal ?_; gcongr; exact le_max_right _ _
    · push Not at hs1
      have hempty : A₃ = ∅ := by
        ext w; simp only [A₃, A₁, Set.mem_sdiff, mem_ball_zero_iff, mem_union, not_or, not_lt, mem_empty_iff_false, iff_false]
        intro h; linarith [h.1, h.2.1]
      rw [hempty]; simp
  calc ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)
      ≤ ∫⁻ w in A₁ ∪ A₂ ∪ A₃, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹) := lintegral_mono_set hcov
    _ ≤ (∫⁻ w in A₁ ∪ A₂, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)) +
        (∫⁻ w in A₃, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ w in A₁, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)) +
        (∫⁻ w in A₂, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)) +
        (∫⁻ w in A₃, ENNReal.ofReal (‖w‖⁻¹ * ‖w - y‖⁻¹)) := by gcongr; exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) +
        ENNReal.ofReal (8 * Real.pi * max 0 (Real.log (2 / ‖y‖))) := by gcongr
    _ = ENNReal.ofReal (4 * Real.pi + 8 * Real.pi * max 0 (Real.log (2 / ‖y‖))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- Green's potential vanishes on frontier unitDisk for bounded measurable f. -/
lemma greenPsi_eq_zero_of_norm_eq_one (f : ℂ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    greenPsi f z = 0 := by
  unfold greenPsi
  have h0 : ∫ w in unitDisk, greenKernel z w * f w = 0 := by
    have heq := setIntegral_congr_fun (μ := volume) unitDisk_isOpen.measurableSet (f := fun w => greenKernel z w * f w) (g := fun _ => 0) fun w hw => by
      dsimp only
      have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      rw [greenKernel_eq_zero_of_norm_eq_one hz hw1, zero_mul]
    rw [heq]; simp
  rw [h0, mul_zero]

/-- Integrability of greenKernel z · on unitDisk for any z ∈ closure unitDisk. -/
lemma greenKernel_integrableOn {z : ℂ} (hz : z ∈ closure unitDisk) :
    IntegrableOn (fun w : ℂ => greenKernel z w) unitDisk volume := by
  have hz1 : ‖z‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz
  have hsub : unitDisk ⊆ ball z 2 := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
      _ < 1 + 1 := by linarith
      _ = 2 := by norm_num
  have hdom : IntegrableOn (fun w : ℂ => 2 * Real.log 2 + 4 * ‖w - z‖⁻¹) unitDisk volume := by
    have : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by rw [Measure.restrict_apply_univ]; exact unitDisk_isCompact_closure.measure_lt_top.trans_le' (measure_mono subset_closure)⟩
    exact (integrable_const _).add (((integral_inv_norm_ball z (by norm_num : (0 : ℝ) ≤ 2)).1.mono_set hsub).const_mul 4)
  have hmeas : AEStronglyMeasurable (fun w : ℂ => greenKernel z w) (volume.restrict unitDisk) := by
    unfold greenKernel
    exact ((Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).sub
      (Real.measurable_log.comp (continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).norm.measurable)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  have hne : ∀ᵐ w ∂(volume.restrict unitDisk), w ≠ z := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp [measure_singleton]
  filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet, hne] with w hw hne'
  rw [Real.norm_eq_abs]
  have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
  have hd_pos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne'))
  have hd_le2 : ‖z - w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hm_ge : ‖z - w‖ ≤ ‖1 - starRingEnd ℂ w * z‖ := norm_sub_le_norm_mobius hz1 hw1.le
  have hm_le2 : ‖1 - starRingEnd ℂ w * z‖ ≤ 2 := by
    calc ‖1 - starRingEnd ℂ w * z‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w * z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 * 1 := by simp only [norm_one, norm_mul, Complex.norm_conj]; gcongr
      _ = 2 := by norm_num
  have hlog_bd : ∀ r : ℝ, 0 < r → r ≤ 2 → |Real.log r| ≤ Real.log 2 + 2 * r⁻¹ := fun r hr0 hr2 => by
    by_cases h1 : r ≤ 1
    · linarith [abs_log_le_two_inv hr0 h1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · push Not at h1; rw [abs_of_nonneg (Real.log_nonneg h1.le)]
      linarith [Real.log_le_log hr0 hr2, inv_nonneg.2 hr0.le]
  have h1 := hlog_bd ‖z - w‖ hd_pos hd_le2
  have h2 := hlog_bd ‖1 - starRingEnd ℂ w * z‖ (lt_of_lt_of_le hd_pos hm_ge) hm_le2
  have hinv := inv_anti₀ hd_pos hm_ge
  unfold greenKernel
  calc |Real.log ‖z - w‖ - Real.log ‖1 - starRingEnd ℂ w * z‖|
      ≤ |Real.log ‖z - w‖| + |Real.log ‖1 - starRingEnd ℂ w * z‖| := abs_sub _ _
    _ ≤ (Real.log 2 + 2 * ‖z - w‖⁻¹) + (Real.log 2 + 2 * ‖1 - starRingEnd ℂ w * z‖⁻¹) := by linarith
    _ ≤ 2 * Real.log 2 + 4 * ‖w - z‖⁻¹ := by
          rw [norm_sub_rev z w] at h1 hinv; rw [norm_sub_rev z w]; linarith

/-- Integrability of greenGradX/Y z · * f · on unitDisk for z ∈ closure unitDisk and continuous f. -/
lemma greenGrad_integrableOn {f : ℂ → ℝ} (hf : ContinuousOn f (closure unitDisk))
    {z : ℂ} (hz : z ∈ closure unitDisk) :
    IntegrableOn (fun w : ℂ => greenGradX z w * f w) unitDisk volume ∧
    IntegrableOn (fun w : ℂ => greenGradY z w * f w) unitDisk volume := by
  have hz1 : ‖z‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz
  obtain ⟨M, hM⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (subset_closure (by simp [unitDisk])))
  have hsub : unitDisk ⊆ ball z 2 := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
      _ < 1 + 1 := by linarith
      _ = 2 := by norm_num
  have hdom : IntegrableOn (fun w : ℂ => 2 * M * ‖w - z‖⁻¹) unitDisk volume :=
    ((integral_inv_norm_ball z (by norm_num : (0 : ℝ) ≤ 2)).1.mono_set hsub).const_mul (2 * M)
  have hne : ∀ᵐ w ∂(volume.restrict unitDisk), w ≠ z := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
  have hmf : AEStronglyMeasurable f (volume.restrict unitDisk) :=
    (hf.mono subset_closure).aestronglyMeasurable unitDisk_isOpen.measurableSet
  have hmx : AEStronglyMeasurable (fun w : ℂ => greenGradX z w * f w) (volume.restrict unitDisk) := by
    refine AEStronglyMeasurable.mul ?_ hmf
    have hm1 : Measurable (fun w : ℂ => (z - w).re / ‖z - w‖ ^ 2) :=
      (Complex.continuous_re.comp (continuous_const.sub continuous_id)).measurable.div
        ((continuous_const.sub continuous_id).norm.pow 2).measurable
    have hm2 : Measurable (fun w : ℂ => ((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) :=
      (Complex.continuous_re.comp ((continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).mul continuous_id)).measurable.div
        ((continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).norm.pow 2).measurable
    exact (hm1.add hm2).aestronglyMeasurable
  have hmy : AEStronglyMeasurable (fun w : ℂ => greenGradY z w * f w) (volume.restrict unitDisk) := by
    refine AEStronglyMeasurable.mul ?_ hmf
    have hm1 : Measurable (fun w : ℂ => (z - w).im / ‖z - w‖ ^ 2) :=
      (Complex.continuous_im.comp (continuous_const.sub continuous_id)).measurable.div
        ((continuous_const.sub continuous_id).norm.pow 2).measurable
    have hm2 : Measurable (fun w : ℂ => ((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) :=
      (Complex.continuous_re.comp ((continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).mul (continuous_const.mul continuous_id))).measurable.div
        ((continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).norm.pow 2).measurable
    exact (hm1.sub hm2).aestronglyMeasurable
  refine ⟨hdom.mono' hmx ?_, hdom.mono' hmy ?_⟩
  · filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet, hne] with w hw hne'
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := greenGradX_abs_le hz1 hw1 (Ne.symm hne')
    have h2 : |f w| ≤ M := by simpa [Real.norm_eq_abs] using hM w (subset_closure hw)
    rw [norm_sub_rev] at h1
    calc |greenGradX z w| * |f w| ≤ (2 / ‖w - z‖) * M := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * M * ‖w - z‖⁻¹ := by ring
  · filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet, hne] with w hw hne'
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := greenGradY_abs_le hz1 hw1 (Ne.symm hne')
    have h2 : |f w| ≤ M := by simpa [Real.norm_eq_abs] using hM w (subset_closure hw)
    rw [norm_sub_rev] at h1
    calc |greenGradY z w| * |f w| ≤ (2 / ‖w - z‖) * M := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * M * ‖w - z‖⁻¹ := by ring

/-- Pointwise Biot-Savart bound on closure unitDisk: √(a_x^2 + a_y^2) ≤ (1/π) ∫_{unitDisk} ‖z - w‖⁻¹ |f w|. -/
lemma greenA_norm_le {f : ℂ → ℝ} (hf : ContinuousOn f (closure unitDisk))
    {z : ℂ} (hz : z ∈ closure unitDisk) :
    Real.sqrt (greenAx f z ^ 2 + greenAy f z ^ 2) ≤
      (1 / Real.pi) * ∫ w in unitDisk, ‖z - w‖⁻¹ * |f w| := by
  have hz1 : ‖z‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz
  have ⟨hix, hiy⟩ := greenGrad_integrableOn hf hz
  set v : ℂ := ((∫ w in unitDisk, greenGradX z w * f w : ℝ) : ℂ) +
    Complex.I * ((∫ w in unitDisk, greenGradY z w * f w : ℝ) : ℂ)
  have hnorm_lhs : Real.sqrt (greenAx f z ^ 2 + greenAy f z ^ 2) = (1 / (2 * Real.pi)) * ‖v‖ := by
    have hv_sq : ‖v‖ ^ 2 = (∫ w in unitDisk, greenGradX z w * f w) ^ 2 +
        (∫ w in unitDisk, greenGradY z w * f w) ^ 2 := by
      rw [norm_sq_eq_re_im v]; simp [v]
    have ha_sq : greenAx f z ^ 2 + greenAy f z ^ 2 = ((1 / (2 * Real.pi)) * ‖v‖) ^ 2 := by
      unfold greenAx greenAy; rw [mul_pow, mul_pow, mul_pow, hv_sq]; ring
    rw [ha_sq, Real.sqrt_sq (by positivity)]
  rw [hnorm_lhs]
  have hv_int : v = ∫ w in unitDisk, ((greenGradX z w * f w : ℝ) : ℂ) +
      Complex.I * ((greenGradY z w * f w : ℝ) : ℂ) := by
    have hcx : IntegrableOn (fun w : ℂ => ((greenGradX z w * f w : ℝ) : ℂ)) unitDisk volume :=
      Complex.ofRealCLM.integrable_comp hix
    have hcy : IntegrableOn (fun w : ℂ => Complex.I * ((greenGradY z w * f w : ℝ) : ℂ)) unitDisk volume :=
      (Complex.ofRealCLM.integrable_comp hiy).const_mul Complex.I
    rw [integral_add hcx hcy, integral_const_mul]
    have hrx : ∫ w in unitDisk, ((greenGradX z w * f w : ℝ) : ℂ) = ((∫ w in unitDisk, greenGradX z w * f w : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hix
    have hry : ∫ w in unitDisk, ((greenGradY z w * f w : ℝ) : ℂ) = ((∫ w in unitDisk, greenGradY z w * f w : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hiy
    rw [hrx, hry]
  have hne : ∀ᵐ w ∂(volume.restrict unitDisk), w ≠ z := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
  have hpt_le : ∀ᵐ w ∂(volume.restrict unitDisk),
      ‖((greenGradX z w * f w : ℝ) : ℂ) + Complex.I * ((greenGradY z w * f w : ℝ) : ℂ)‖ ≤
        2 * (‖z - w‖⁻¹ * |f w|) := by
    filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet, hne] with w hw hne'
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    have hgn := greenGrad_norm_le hz1 hw1 (Ne.symm hne')
    have hsq : ‖((greenGradX z w * f w : ℝ) : ℂ) + Complex.I * ((greenGradY z w * f w : ℝ) : ℂ)‖ ^ 2 =
        (greenGradX z w ^ 2 + greenGradY z w ^ 2) * f w ^ 2 := by
      rw [norm_sq_eq_re_im]; simp; ring
    have hle_sq : ‖((greenGradX z w * f w : ℝ) : ℂ) + Complex.I * ((greenGradY z w * f w : ℝ) : ℂ)‖ ^ 2 ≤
        (2 * (‖z - w‖⁻¹ * |f w|)) ^ 2 := by
      rw [hsq]
      calc (greenGradX z w ^ 2 + greenGradY z w ^ 2) * f w ^ 2
          ≤ (2 / ‖z - w‖) ^ 2 * f w ^ 2 := mul_le_mul_of_nonneg_right hgn (sq_nonneg _)
        _ = (2 * (‖z - w‖⁻¹ * |f w|)) ^ 2 := by rw [div_eq_mul_inv]; simp [mul_pow, sq_abs]; ring
    nlinarith [norm_nonneg (((greenGradX z w * f w : ℝ) : ℂ) + Complex.I * ((greenGradY z w * f w : ℝ) : ℂ)),
      show 0 ≤ 2 * (‖z - w‖⁻¹ * |f w|) by positivity]
  have hint_rhs : IntegrableOn (fun w : ℂ => 2 * (‖z - w‖⁻¹ * |f w|)) unitDisk volume := by
    obtain ⟨M, hM⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hf
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (subset_closure (by simp [unitDisk])))
    have hsub : unitDisk ⊆ ball z 2 := fun w hw => by
      rw [mem_ball, dist_eq_norm]
      have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
        _ < 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hdom : IntegrableOn (fun w : ℂ => 2 * M * ‖w - z‖⁻¹) unitDisk volume :=
      ((integral_inv_norm_ball z (by norm_num : (0 : ℝ) ≤ 2)).1.mono_set hsub).const_mul (2 * M)
    have hmf : AEStronglyMeasurable (fun w : ℂ => 2 * (‖z - w‖⁻¹ * |f w|)) (volume.restrict unitDisk) :=
      (((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable.mul
        ((hf.mono subset_closure).norm.aestronglyMeasurable unitDisk_isOpen.measurableSet)).const_mul 2
    refine hdom.mono' hmf ?_
    filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with w hw
    rw [Real.norm_of_nonneg (by positivity), norm_sub_rev]
    have hfw : |f w| ≤ M := by simpa [Real.norm_eq_abs] using hM w (subset_closure hw)
    calc 2 * (‖w - z‖⁻¹ * |f w|) ≤ 2 * (‖w - z‖⁻¹ * M) := by gcongr
      _ = 2 * M * ‖w - z‖⁻¹ := by ring
  have hcx_int : IntegrableOn (fun w : ℂ => ((greenGradX z w * f w : ℝ) : ℂ) +
      Complex.I * ((greenGradY z w * f w : ℝ) : ℂ)) unitDisk volume :=
    (Complex.ofRealCLM.integrable_comp hix).add ((Complex.ofRealCLM.integrable_comp hiy).const_mul Complex.I)
  calc (1 / (2 * Real.pi)) * ‖v‖
      = (1 / (2 * Real.pi)) * ‖∫ w in unitDisk, ((greenGradX z w * f w : ℝ) : ℂ) +
          Complex.I * ((greenGradY z w * f w : ℝ) : ℂ)‖ := by rw [hv_int]
    _ ≤ (1 / (2 * Real.pi)) * ∫ w in unitDisk, ‖((greenGradX z w * f w : ℝ) : ℂ) +
          Complex.I * ((greenGradY z w * f w : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ w in unitDisk, 2 * (‖z - w‖⁻¹ * |f w|) :=
            mul_le_mul_of_nonneg_left (integral_mono_ae hcx_int.norm hint_rhs hpt_le) (by positivity)
    _ = (1 / Real.pi) * ∫ w in unitDisk, ‖z - w‖⁻¹ * |f w| := by
            rw [integral_const_mul, show (1 / (2 * Real.pi)) * (2 * ∫ w in unitDisk, ‖z - w‖⁻¹ * |f w|) =
                (2 / (2 * Real.pi)) * ∫ w in unitDisk, ‖z - w‖⁻¹ * |f w| by ring,
              show (2 : ℝ) / (2 * Real.pi) = 1 / Real.pi by field_simp [Real.pi_ne_zero]]

/-- Pointwise tangential derivative of greenKernel vanishes on frontier unitDisk (pure algebra!). -/
private lemma greenKernel_tangential_eq_zero {z w : ℂ} (hz : ‖z‖ = 1) (hw : w ∈ unitDisk) :
    -z.re * greenGradY z w + z.im * greenGradX z w = 0 := by
  have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
  have hsq : ‖1 - starRingEnd ℂ w * z‖ ^ 2 = ‖z - w‖ ^ 2 := by
    have := mobius_norm_sq_sub z w; rw [hz] at this; linarith
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← norm_sq_eq_re_im, hz]; norm_num
  have hre_y : ((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re = -((1 - starRingEnd ℂ w * z) * w).im := by
    rw [show (1 - starRingEnd ℂ w * z) * (Complex.I * w) = Complex.I * ((1 - starRingEnd ℂ w * z) * w) by ring]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  unfold greenGradX greenGradY
  rw [hsq, hre_y]
  have hnum : -z.re * ((z - w).im + ((1 - starRingEnd ℂ w * z) * w).im) +
      z.im * ((z - w).re + ((1 - starRingEnd ℂ w * z) * w).re) = 0 := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    ring
  calc -z.re * ((z - w).im / ‖z - w‖ ^ 2 - -((1 - starRingEnd ℂ w * z) * w).im / ‖z - w‖ ^ 2) +
        z.im * ((z - w).re / ‖z - w‖ ^ 2 + ((1 - starRingEnd ℂ w * z) * w).re / ‖z - w‖ ^ 2)
      = (-z.re * ((z - w).im + ((1 - starRingEnd ℂ w * z) * w).im) +
          z.im * ((z - w).re + ((1 - starRingEnd ℂ w * z) * w).re)) / ‖z - w‖ ^ 2 := by ring
    _ = 0 := by rw [hnum, zero_div]

/-- Tangential boundary condition: a · ν = 0 on frontier unitDisk (exact pointwise identity). -/
lemma greenA_dot_normal_eq_zero (f : ℂ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    z.re * greenAx f z + z.im * greenAy f z = 0 := by
  have hpt : ∀ w ∈ unitDisk, -z.re * greenGradY z w + z.im * greenGradX z w = 0 := fun w hw =>
    greenKernel_tangential_eq_zero hz hw
  unfold greenAx greenAy
  have hcomb : z.re * (-(1 / (2 * Real.pi)) * ∫ w in unitDisk, greenGradY z w * f w) +
      z.im * ((1 / (2 * Real.pi)) * ∫ w in unitDisk, greenGradX z w * f w) =
      (1 / (2 * Real.pi)) * ((∫ w in unitDisk, (-z.re) * (greenGradY z w * f w)) +
        (∫ w in unitDisk, z.im * (greenGradX z w * f w))) := by
    rw [integral_const_mul, integral_const_mul]; ring
  have hz_nz : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h; push Not at h
    have : ‖z‖ ^ 2 = 0 := by rw [norm_sq_eq_re_im, h.1, h.2]; norm_num
    rw [hz] at this; norm_num at this
  by_cases hix : IntegrableOn (fun w : ℂ => greenGradX z w * f w) unitDisk volume
  · by_cases hiy : IntegrableOn (fun w : ℂ => greenGradY z w * f w) unitDisk volume
    · rw [hcomb, ← integral_add (hiy.const_mul (-z.re)) (hix.const_mul z.im)]
      have hzint : ∫ w in unitDisk, ((-z.re) * (greenGradY z w * f w) + z.im * (greenGradX z w * f w)) = 0 := by
        rw [setIntegral_congr_fun (μ := volume) unitDisk_isOpen.measurableSet
          (f := fun w => (-z.re) * (greenGradY z w * f w) + z.im * (greenGradX z w * f w)) (g := fun _ => 0) fun w hw => by
            dsimp only
            have h0 := hpt w hw
            calc (-z.re) * (greenGradY z w * f w) + z.im * (greenGradX z w * f w)
                = (-z.re * greenGradY z w + z.im * greenGradX z w) * f w := by ring
              _ = 0 := by rw [h0, zero_mul]]
        simp
      rw [hzint, mul_zero]
    · by_cases hre : z.re = 0
      · have him : z.im ≠ 0 := hz_nz.resolve_left (not_not.2 hre)
        have hgx0 : ∀ w ∈ unitDisk, greenGradX z w * f w = 0 := fun w hw => by
          have h0 := hpt w hw; rw [hre, neg_zero, zero_mul, zero_add] at h0
          rw [(mul_eq_zero.1 h0).resolve_left him, zero_mul]
        have : ∫ w in unitDisk, greenGradX z w * f w = 0 := by
          rw [setIntegral_congr_fun (μ := volume) unitDisk_isOpen.measurableSet hgx0]; simp
        simp [hre, this]
      · have hgy_eq : (fun w : ℂ => greenGradY z w * f w) =ᵐ[volume.restrict unitDisk]
            fun w => (z.im / z.re) * (greenGradX z w * f w) := by
          filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with w hw
          have h0 := hpt w hw
          have hgy : greenGradY z w = (z.im / z.re) * greenGradX z w := by field_simp [hre]; linarith
          rw [hgy, mul_assoc]
        exact absurd ((hix.const_mul (z.im / z.re)).congr hgy_eq.symm) hiy
  · by_cases hiy : IntegrableOn (fun w : ℂ => greenGradY z w * f w) unitDisk volume
    · by_cases him : z.im = 0
      · have hre : z.re ≠ 0 := hz_nz.resolve_right (not_not.2 him)
        have hgy0 : ∀ w ∈ unitDisk, greenGradY z w * f w = 0 := fun w hw => by
          have h0 := hpt w hw; rw [him, zero_mul, add_zero] at h0
          rw [(mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 hre), zero_mul]
        have : ∫ w in unitDisk, greenGradY z w * f w = 0 := by
          rw [setIntegral_congr_fun (μ := volume) unitDisk_isOpen.measurableSet hgy0]; simp
        simp [him, this]
      · have hgx_eq : (fun w : ℂ => greenGradX z w * f w) =ᵐ[volume.restrict unitDisk]
            fun w => (z.re / z.im) * (greenGradY z w * f w) := by
          filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with w hw
          have h0 := hpt w hw
          have hgx : greenGradX z w = (z.re / z.im) * greenGradY z w := by field_simp [him]; linarith
          rw [hgx, mul_assoc]
        exact absurd ((hiy.const_mul (z.re / z.im)).congr hgx_eq.symm) hix
    · rw [integral_undef hix, integral_undef hiy]; simp

/-- Generic continuity lemma on closure unitDisk for weakly singular kernels |K ζ w| ≤ C₁ + C₂ * ‖w - ζ‖⁻¹. -/
lemma continuousOn_integral_singKernel {K : ℂ → ℂ → ℝ} {f : ℂ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ContinuousOn f (closure unitDisk))
    (hbd : ∀ ζ ∈ closure unitDisk, ∀ w ∈ unitDisk, w ≠ ζ → |K ζ w| ≤ C₁ + C₂ * ‖w - ζ‖⁻¹)
    (hmeas : ∀ ζ ∈ closure unitDisk, AEStronglyMeasurable (fun w => K ζ w) (volume.restrict unitDisk))
    (hcont : ∀ δ : ℝ, 0 < δ → ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2)
      {p ∈ closure unitDisk ×ˢ closure unitDisk | δ ≤ ‖p.1 - p.2‖}) :
    ContinuousOn (fun ζ => ∫ w in unitDisk, K ζ w * f w) (closure unitDisk) := by
  obtain ⟨M, hM⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (subset_closure (by simp [unitDisk])))
  have hbd_f : ∀ w ∈ unitDisk, |f w| ≤ M := fun w hw => by
    simpa [Real.norm_eq_abs] using hM w (subset_closure hw)
  have hfinD : volume unitDisk < ⊤ :=
    unitDisk_isCompact_closure.measure_lt_top.trans_le' (measure_mono subset_closure)
  have hfin_inst : IsFiniteMeasure (volume.restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfinD⟩
  have hint_K : ∀ ζ ∈ closure unitDisk, IntegrableOn (fun w => K ζ w * f w) unitDisk volume := fun ζ hζ => by
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hζ
    have hsub : unitDisk ⊆ ball ζ 2 := fun w hw => by
      rw [mem_ball, dist_eq_norm]
      have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      calc ‖w - ζ‖ ≤ ‖w‖ + ‖ζ‖ := norm_sub_le _ _
        _ < 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hdom : IntegrableOn (fun w : ℂ => M * (C₁ + C₂ * ‖w - ζ‖⁻¹)) unitDisk volume :=
      ((integrable_const C₁).add (((integral_inv_norm_ball ζ (by norm_num : (0 : ℝ) ≤ 2)).1.mono_set hsub).const_mul C₂)).const_mul M
    have hne : ∀ᵐ w ∂(volume.restrict unitDisk), w ≠ ζ := by
      refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
    refine hdom.mono' ((hmeas ζ hζ).mul ((hf.mono subset_closure).aestronglyMeasurable unitDisk_isOpen.measurableSet)) ?_
    filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet, hne] with w hw hne'
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul (hbd ζ hζ w hw hne') (hbd_f w hw) (abs_nonneg _) (by positivity)
  have hvol_ball : ∀ (ζ : ℂ) {r : ℝ}, 0 ≤ r → volume.real (ball ζ r) ≤ 4 * r ^ 2 := fun ζ {r} hr => by
    have hsub : ball ζ r ⊆ Complex.measurableEquivRealProd.symm '' (Icc (ζ.re - r) (ζ.re + r) ×ˢ Icc (ζ.im - r) (ζ.im + r)) := fun w hw => by
      refine ⟨(w.re, w.im), ?_, by apply Complex.ext <;> simp⟩
      have hd : ‖w - ζ‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
      have hre : |w.re - ζ.re| ≤ ‖w - ζ‖ := Complex.abs_re_le_norm (w - ζ)
      have him : |w.im - ζ.im| ≤ ‖w - ζ‖ := Complex.abs_im_le_norm (w - ζ)
      exact ⟨⟨by linarith [(abs_le.1 (hre.trans hd.le)).1], by linarith [(abs_le.1 (hre.trans hd.le)).2]⟩,
             ⟨by linarith [(abs_le.1 (him.trans hd.le)).1], by linarith [(abs_le.1 (him.trans hd.le)).2]⟩⟩
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hm_box : volume (Complex.measurableEquivRealProd.symm '' (Icc (ζ.re - r) (ζ.re + r) ×ˢ Icc (ζ.im - r) (ζ.im + r))) =
        ENNReal.ofReal (4 * r ^ 2) := by
      have := hmp.measure_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
        (Complex.measurableEquivRealProd.symm '' (Icc (ζ.re - r) (ζ.re + r) ×ˢ Icc (ζ.im - r) (ζ.im + r)))
      rw [← this, preimage_image_eq _ Complex.measurableEquivRealProd.symm.injective,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    rw [measureReal_def]
    calc (volume (ball ζ r)).toReal
        ≤ (volume (Complex.measurableEquivRealProd.symm '' (Icc (ζ.re - r) (ζ.re + r) ×ˢ Icc (ζ.im - r) (ζ.im + r)))).toReal :=
            ENNReal.toReal_mono (by rw [hm_box]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
      _ = 4 * r ^ 2 := by rw [hm_box, ENNReal.toReal_ofReal (by positivity)]
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  -- Pick δ ∈ (0, 1] small so near-ball integral ≤ ε / 3
  set K0 := 1 + M * (16 * C₁ + 4 * Real.pi * C₂)
  have hK0 : 0 < K0 := by positivity
  set δ := min (1 : ℝ) (ε / (4 * K0))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hnear : ∀ ζ ∈ closure unitDisk, ζ ∈ ball z (δ / 2) →
      ∫ w in unitDisk ∩ ball z δ, |K ζ w * f w| ≤ ε / 4 := fun ζ hζ hζd => by
    have hsub : unitDisk ∩ ball z δ ⊆ ball ζ (2 * δ) := fun w hw => by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw.2
      have h2 : ‖ζ - z‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hζd
      calc ‖w - ζ‖ = ‖(w - z) - (ζ - z)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖ζ - z‖ := norm_sub_le _ _
        _ < δ + δ / 2 := by linarith
        _ < 2 * δ := by linarith
    have hdom_ball : IntegrableOn (fun w : ℂ => M * (C₁ + C₂ * ‖w - ζ‖⁻¹)) (ball ζ (2 * δ)) volume := by
      have hfb : IsFiniteMeasure (volume.restrict (ball ζ (2 * δ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall ζ (2 * δ)).measure_lt_top.trans_le' (measure_mono ball_subset_closedBall)⟩
      exact ((integrable_const C₁).add ((integral_inv_norm_ball ζ (by positivity : 0 ≤ 2 * δ)).1.const_mul C₂)).const_mul M
    have hne : ∀ᵐ w ∂(volume.restrict (unitDisk ∩ ball z δ)), w ≠ ζ := by
      refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
    calc ∫ w in unitDisk ∩ ball z δ, |K ζ w * f w|
        ≤ ∫ w in unitDisk ∩ ball z δ, M * (C₁ + C₂ * ‖w - ζ‖⁻¹) := by
            refine integral_mono_ae ((hint_K ζ hζ).mono_set inter_subset_left).norm (hdom_ball.mono_set hsub) ?_
            filter_upwards [ae_restrict_mem (unitDisk_isOpen.measurableSet.inter measurableSet_ball), hne] with w hw hne'
            rw [abs_mul, mul_comm M]
            exact mul_le_mul (hbd ζ hζ w hw.1 hne') (hbd_f w hw.1) (abs_nonneg _) (by positivity)
      _ ≤ ∫ w in ball ζ (2 * δ), M * (C₁ + C₂ * ‖w - ζ‖⁻¹) :=
            setIntegral_mono_set hdom_ball (ae_restrict_of_forall_mem measurableSet_ball fun w _ => by positivity)
              (Eventually.of_forall fun _ h => hsub h)
      _ = M * (C₁ * volume.real (ball ζ (2 * δ)) + C₂ * (2 * Real.pi * (2 * δ))) := by
            rw [integral_const_mul, integral_add (by
              have hfb : IsFiniteMeasure (volume.restrict (ball ζ (2 * δ))) :=
                ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall ζ (2 * δ)).measure_lt_top⟩
              exact integrable_const C₁) ((integral_inv_norm_ball ζ (by positivity : 0 ≤ 2 * δ)).1.const_mul C₂),
              setIntegral_const, smul_eq_mul, mul_comm _ C₁, integral_const_mul,
              (integral_inv_norm_ball ζ (by positivity : 0 ≤ 2 * δ)).2]
      _ ≤ M * (C₁ * (4 * (2 * δ) ^ 2) + C₂ * (4 * Real.pi * δ)) := by
            have hv := hvol_ball ζ (by positivity : 0 ≤ 2 * δ)
            have h1 : C₁ * volume.real (ball ζ (2 * δ)) ≤ C₁ * (4 * (2 * δ) ^ 2) := mul_le_mul_of_nonneg_left hv hC₁
            have h2 : C₂ * (2 * Real.pi * (2 * δ)) = C₂ * (4 * Real.pi * δ) := by ring
            exact mul_le_mul_of_nonneg_left (by linarith) hM0
      _ ≤ M * (16 * C₁ + 4 * Real.pi * C₂) * δ := by
            have hsq : δ ^ 2 ≤ δ := by nlinarith
            have h1 : C₁ * (4 * (2 * δ) ^ 2) ≤ C₁ * (16 * δ) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hC₁
            calc M * (C₁ * (4 * (2 * δ) ^ 2) + C₂ * (4 * Real.pi * δ))
                ≤ M * (C₁ * (16 * δ) + C₂ * (4 * Real.pi * δ)) := mul_le_mul_of_nonneg_left (by linarith) hM0
              _ = M * (16 * C₁ + 4 * Real.pi * C₂) * δ := by ring
      _ ≤ K0 * δ := by nlinarith [show M * (16 * C₁ + 4 * Real.pi * C₂) ≤ K0 by unfold K0; linarith]
      _ ≤ ε / 4 := by
            have : δ ≤ ε / (4 * K0) := min_le_right _ _
            have hmul : K0 * (ε / (4 * K0)) = ε / 4 := by field_simp [hK0.ne']
            nlinarith
  -- Uniform continuity on compact far set S_far
  set S₁ : Set (ℂ × ℂ) := {p ∈ closure unitDisk ×ˢ closure unitDisk | δ / 2 ≤ ‖p.1 - p.2‖}
  have hS₁_comp : IsCompact S₁ :=
    (unitDisk_isCompact_closure.prod unitDisk_isCompact_closure).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have huc : UniformContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) S₁ :=
    hS₁_comp.uniformContinuousOn_of_continuous (hcont (δ / 2) (by positivity))
  set η₀ := ε / (3 * ((M + 1) * (volume.real unitDisk + 1)))
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.uniformContinuousOn_iff.1 huc η₀ hη₀
  refine ⟨min (δ / 2) ρ, by positivity, fun ζ hζ hζd => ?_⟩
  have hζ_ball : ζ ∈ ball z (δ / 2) := by
    rw [mem_ball]; exact lt_of_lt_of_le hζd (min_le_left _ _)
  have hζ_ρ : dist ζ z < ρ := lt_of_lt_of_le hζd (min_le_right _ _)
  have hsplit : ∀ ξ ∈ closure unitDisk, ∫ w in unitDisk, K ξ w * f w =
      (∫ w in unitDisk ∩ ball z δ, K ξ w * f w) + (∫ w in unitDisk \ ball z δ, K ξ w * f w) := fun ξ hξ => by
    have hdisj : Disjoint (unitDisk ∩ ball z δ) (unitDisk \ ball z δ) :=
      disjoint_iff_inter_eq_empty.2 (by ext w; simp)
    have hunion : (unitDisk ∩ ball z δ) ∪ (unitDisk \ ball z δ) = unitDisk := by
      ext w; simp
    rw [← setIntegral_union hdisj (unitDisk_isOpen.measurableSet.diff measurableSet_ball)
      ((hint_K ξ hξ).mono_set inter_subset_left) ((hint_K ξ hξ).mono_set sdiff_subset), hunion]
  rw [Real.dist_eq, hsplit ζ hζ, hsplit z hz]
  have hfar : |(∫ w in unitDisk \ ball z δ, K ζ w * f w) - (∫ w in unitDisk \ ball z δ, K z w * f w)| ≤ ε / 3 := by
    have : IsFiniteMeasure (volume.restrict (unitDisk \ ball z δ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono sdiff_subset) hfinD⟩
    rw [← MeasureTheory.integral_sub (f := fun w => K ζ w * f w) (g := fun w => K z w * f w)
      ((hint_K ζ hζ).mono_set sdiff_subset) ((hint_K z hz).mono_set sdiff_subset)]
    have hpt : ∀ w ∈ unitDisk \ ball z δ, |K ζ w * f w - K z w * f w| ≤ η₀ * M := fun w hw => by
      have hw_far : δ ≤ ‖w - z‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hw.2
      have h1 : (ζ, w) ∈ S₁ := by
        refine ⟨⟨hζ, subset_closure hw.1⟩, ?_⟩
        have hζz : ‖ζ - z‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hζ_ball
        have ht := norm_sub_norm_le (w - z) (ζ - z)
        rw [show (w - z) - (ζ - z) = w - ζ by ring, norm_sub_rev w ζ] at ht; linarith
      have h2 : (z, w) ∈ S₁ := ⟨⟨hz, subset_closure hw.1⟩, by rw [norm_sub_rev]; linarith⟩
      have hdp : dist (ζ, w) (z, w) < ρ := by simpa [Prod.dist_eq] using hζ_ρ
      have hk := hρ (ζ, w) h1 (z, w) h2 hdp
      rw [Real.dist_eq] at hk
      rw [← sub_mul, abs_mul]
      exact mul_le_mul hk.le (hbd_f w hw.1) (abs_nonneg _) hη₀.le
    calc |∫ w in unitDisk \ ball z δ, (K ζ w * f w - K z w * f w)|
        ≤ ∫ w in unitDisk \ ball z δ, |K ζ w * f w - K z w * f w| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w => K ζ w * f w - K z w * f w)
      _ ≤ ∫ _ in unitDisk \ ball z δ, η₀ * M :=
            setIntegral_mono_on (((hint_K ζ hζ).mono_set sdiff_subset).sub ((hint_K z hz).mono_set sdiff_subset)).norm
              (integrable_const _) (unitDisk_isOpen.measurableSet.diff measurableSet_ball) hpt
      _ = η₀ * M * volume.real (unitDisk \ ball z δ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ η₀ * ((M + 1) * (volume.real unitDisk + 1)) := by
            have hv : volume.real (unitDisk \ ball z δ) ≤ volume.real unitDisk :=
              measureReal_mono sdiff_subset hfinD.ne
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) (by linarith) measureReal_nonneg (by linarith)) hη₀.le
      _ = ε / 3 := by unfold η₀; field_simp
  have h1 : |∫ w in unitDisk ∩ ball z δ, K ζ w * f w| ≤ ε / 4 :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans (hnear ζ hζ hζ_ball)
  have h2 : |∫ w in unitDisk ∩ ball z δ, K z w * f w| ≤ ε / 4 :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (hnear z hz (mem_ball_self (by positivity)))
  have hdiff : ((∫ w in unitDisk ∩ ball z δ, K ζ w * f w) + (∫ w in unitDisk \ ball z δ, K ζ w * f w)) -
      ((∫ w in unitDisk ∩ ball z δ, K z w * f w) + (∫ w in unitDisk \ ball z δ, K z w * f w)) =
      ((∫ w in unitDisk ∩ ball z δ, K ζ w * f w) - (∫ w in unitDisk ∩ ball z δ, K z w * f w)) +
      ((∫ w in unitDisk \ ball z δ, K ζ w * f w) - (∫ w in unitDisk \ ball z δ, K z w * f w)) := by ring
  rw [hdiff]
  calc |((∫ w in unitDisk ∩ ball z δ, K ζ w * f w) - (∫ w in unitDisk ∩ ball z δ, K z w * f w)) +
        ((∫ w in unitDisk \ ball z δ, K ζ w * f w) - (∫ w in unitDisk \ ball z δ, K z w * f w))|
      ≤ |(∫ w in unitDisk ∩ ball z δ, K ζ w * f w) - (∫ w in unitDisk ∩ ball z δ, K z w * f w)| +
        |(∫ w in unitDisk \ ball z δ, K ζ w * f w) - (∫ w in unitDisk \ ball z δ, K z w * f w)| :=
          abs_add_le _ _
    _ ≤ (|∫ w in unitDisk ∩ ball z δ, K ζ w * f w| + |∫ w in unitDisk ∩ ball z δ, K z w * f w|) +
        |(∫ w in unitDisk \ ball z δ, K ζ w * f w) - (∫ w in unitDisk \ ball z δ, K z w * f w)| := by
          exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ ε / 4 + ε / 4 + ε / 3 := by linarith
    _ < ε := by linarith

/-- Continuity of greenPsi f on closure unitDisk when f is continuous on closure unitDisk. -/
lemma greenPsi_continuousOn_closure {f : ℂ → ℝ} (hf : ContinuousOn f (closure unitDisk)) :
    ContinuousOn (greenPsi f) (closure unitDisk) := by
  refine continuousOn_const.mul (continuousOn_integral_singKernel (C₁ := 2 * Real.log 2) (C₂ := 4)
    (by positivity) (by norm_num) hf ?_ ?_ ?_)
  · intro ζ hζ w hw hne
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hζ
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    have hd_pos : 0 < ‖ζ - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have hd_le2 : ‖ζ - w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have hm_ge : ‖ζ - w‖ ≤ ‖1 - starRingEnd ℂ w * ζ‖ := norm_sub_le_norm_mobius hζ1 hw1.le
    have hm_le2 : ‖1 - starRingEnd ℂ w * ζ‖ ≤ 2 := by
      calc ‖1 - starRingEnd ℂ w * ζ‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w * ζ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 * 1 := by simp only [norm_one, norm_mul, Complex.norm_conj]; gcongr
        _ = 2 := by norm_num
    have hlog_bd : ∀ r : ℝ, 0 < r → r ≤ 2 → |Real.log r| ≤ Real.log 2 + 2 * r⁻¹ := fun r hr0 hr2 => by
      by_cases h1 : r ≤ 1
      · linarith [abs_log_le_two_inv hr0 h1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      · push Not at h1; rw [abs_of_nonneg (Real.log_nonneg h1.le)]
        linarith [Real.log_le_log hr0 hr2, inv_nonneg.2 hr0.le]
    have h1 := hlog_bd ‖ζ - w‖ hd_pos hd_le2
    have h2 := hlog_bd ‖1 - starRingEnd ℂ w * ζ‖ (lt_of_lt_of_le hd_pos hm_ge) hm_le2
    have hinv := inv_anti₀ hd_pos hm_ge
    unfold greenKernel
    calc |Real.log ‖ζ - w‖ - Real.log ‖1 - starRingEnd ℂ w * ζ‖|
        ≤ |Real.log ‖ζ - w‖| + |Real.log ‖1 - starRingEnd ℂ w * ζ‖| := abs_sub _ _
      _ ≤ (Real.log 2 + 2 * ‖ζ - w‖⁻¹) + (Real.log 2 + 2 * ‖1 - starRingEnd ℂ w * ζ‖⁻¹) := by linarith
      _ ≤ 2 * Real.log 2 + 4 * ‖w - ζ‖⁻¹ := by
          rw [norm_sub_rev ζ w] at h1 hinv; rw [norm_sub_rev ζ w]; linarith
  · intro ζ _
    unfold greenKernel
    exact ((Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).sub
      (Real.measurable_log.comp (continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).norm.measurable)).aestronglyMeasurable
  · intro δ hδ p hp
    have h1 : ‖p.1‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hp.1.1
    have h2 : ‖p.2‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hp.1.2
    have hd : δ ≤ ‖p.1 - p.2‖ := hp.2
    have hm : δ ≤ ‖1 - starRingEnd ℂ p.2 * p.1‖ := hd.trans (norm_sub_le_norm_mobius h1 h2)
    unfold greenKernel
    have hc1 : ContinuousAt (fun q : ℂ × ℂ => Real.log ‖q.1 - q.2‖) p :=
      ((continuous_fst.sub continuous_snd).norm.continuousAt).log (by linarith : ‖p.1 - p.2‖ ≠ 0)
    have hc2 : ContinuousAt (fun q : ℂ × ℂ => Real.log ‖1 - starRingEnd ℂ q.2 * q.1‖) p :=
      ((continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)).norm.continuousAt).log
        (by linarith : ‖1 - starRingEnd ℂ p.2 * p.1‖ ≠ 0)
    exact (hc1.sub hc2).continuousWithinAt

/-- Continuity of greenAx f on closure unitDisk when f is continuous on closure unitDisk. -/
lemma greenAx_continuousOn_closure {f : ℂ → ℝ} (hf : ContinuousOn f (closure unitDisk)) :
    ContinuousOn (greenAx f) (closure unitDisk) := by
  refine continuousOn_const.mul (continuousOn_integral_singKernel (C₁ := 0) (C₂ := 2)
    (le_refl 0) (by norm_num) hf ?_ ?_ ?_)
  · intro ζ hζ w hw hne
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hζ
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    simpa [div_eq_mul_inv, norm_sub_rev] using greenGradY_abs_le hζ1 hw1 (Ne.symm hne)
  · intro ζ _
    unfold greenGradY
    exact (((Complex.continuous_im.comp (continuous_const.sub continuous_id)).measurable.div
        ((continuous_const.sub continuous_id).norm.pow 2).measurable).sub
      ((Complex.continuous_re.comp ((continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).mul (continuous_const.mul continuous_id))).measurable.div
        ((continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).norm.pow 2).measurable)).aestronglyMeasurable
  · intro δ hδ p hp
    have h1 : ‖p.1‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hp.1.1
    have h2 : ‖p.2‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hp.1.2
    have hd : δ ≤ ‖p.1 - p.2‖ := hp.2
    have hm : δ ≤ ‖1 - starRingEnd ℂ p.2 * p.1‖ := hd.trans (norm_sub_le_norm_mobius h1 h2)
    unfold greenGradY
    have hc1 : ContinuousAt (fun q : ℂ × ℂ => (q.1 - q.2).im / ‖q.1 - q.2‖ ^ 2) p :=
      (Complex.continuous_im.comp (continuous_fst.sub continuous_snd)).continuousAt.div
        ((continuous_fst.sub continuous_snd).norm.pow 2).continuousAt (sq_pos_of_pos (lt_of_lt_of_le hδ hd)).ne'
    have hc2 : ContinuousAt (fun q : ℂ × ℂ => ((1 - starRingEnd ℂ q.2 * q.1) * (Complex.I * q.2)).re /
        ‖1 - starRingEnd ℂ q.2 * q.1‖ ^ 2) p :=
      (Complex.continuous_re.comp ((continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)).mul
        (continuous_const.mul continuous_snd))).continuousAt.div
        ((continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)).norm.pow 2).continuousAt
        (sq_pos_of_pos (lt_of_lt_of_le hδ hm)).ne'
    exact (hc1.sub hc2).continuousWithinAt

/-- Continuity of greenAy f on closure unitDisk when f is continuous on closure unitDisk. -/
lemma greenAy_continuousOn_closure {f : ℂ → ℝ} (hf : ContinuousOn f (closure unitDisk)) :
    ContinuousOn (greenAy f) (closure unitDisk) := by
  refine continuousOn_const.mul (continuousOn_integral_singKernel (C₁ := 0) (C₂ := 2)
    (le_refl 0) (by norm_num) hf ?_ ?_ ?_)
  · intro ζ hζ w hw hne
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hζ
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    simpa [div_eq_mul_inv, norm_sub_rev] using greenGradX_abs_le hζ1 hw1 (Ne.symm hne)
  · intro ζ _
    unfold greenGradX
    exact (((Complex.continuous_re.comp (continuous_const.sub continuous_id)).measurable.div
        ((continuous_const.sub continuous_id).norm.pow 2).measurable).add
      ((Complex.continuous_re.comp ((continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).mul continuous_id)).measurable.div
        ((continuous_const.sub ((Complex.continuous_conj.comp continuous_id).mul continuous_const)).norm.pow 2).measurable)).aestronglyMeasurable
  · intro δ hδ p hp
    have h1 : ‖p.1‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hp.1.1
    have h2 : ‖p.2‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hp.1.2
    have hd : δ ≤ ‖p.1 - p.2‖ := hp.2
    have hm : δ ≤ ‖1 - starRingEnd ℂ p.2 * p.1‖ := hd.trans (norm_sub_le_norm_mobius h1 h2)
    unfold greenGradX
    have hc1 : ContinuousAt (fun q : ℂ × ℂ => (q.1 - q.2).re / ‖q.1 - q.2‖ ^ 2) p :=
      (Complex.continuous_re.comp (continuous_fst.sub continuous_snd)).continuousAt.div
        ((continuous_fst.sub continuous_snd).norm.pow 2).continuousAt (sq_pos_of_pos (lt_of_lt_of_le hδ hd)).ne'
    have hc2 : ContinuousAt (fun q : ℂ × ℂ => ((1 - starRingEnd ℂ q.2 * q.1) * q.2).re /
        ‖1 - starRingEnd ℂ q.2 * q.1‖ ^ 2) p :=
      (Complex.continuous_re.comp ((continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)).mul
        continuous_snd)).continuousAt.div
        ((continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)).norm.pow 2).continuousAt
        (sq_pos_of_pos (lt_of_lt_of_le hδ hm)).ne'
    exact (hc1.add hc2).continuousWithinAt

/-- Scaling invariance of 2D Lebesgue integral on ℂ: ∫ f (r * z) = (r^2)⁻¹ * ∫ f z for r > 0. -/
lemma integral_comp_mul_real_complex {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) :
    ∫ z : ℂ, f ((r : ℂ) * z) = (r ^ 2)⁻¹ * ∫ z : ℂ, f z := by
  have heq : (fun z : ℂ => f ((r : ℂ) * z)) = fun z : ℂ => f (r • z) :=
    funext fun z => by rw [Complex.real_smul]
  rw [heq, Measure.integral_comp_smul volume f r, Complex.finrank_real_complex,
      smul_eq_mul, abs_of_pos (inv_pos.2 (sq_pos_of_pos hr))]

/-- Set-integral scaling on ℂ: ∫_{z ∈ r * S} f z = r^2 * ∫_{w ∈ S} f (r * w) for r > 0. -/
lemma setIntegral_comp_mul_real_complex {r : ℝ} (hr : 0 < r) {S : Set ℂ} (hS : MeasurableSet S)
    (f : ℂ → ℝ) :
    ∫ z in ((r : ℂ) * ·) '' S, f z = r ^ 2 * ∫ w in S, f ((r : ℂ) * w) := by
  have hm : MeasurableSet (((r : ℂ) * ·) '' S) := by
    have : ((r : ℂ) * ·) '' S = ((r⁻¹ : ℂ) * ·) ⁻¹' S := by
      ext z; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; rwa [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hr.ne'), one_mul]
      · intro hz; exact ⟨(r⁻¹ : ℂ) * z, hz, by rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul]⟩
    rw [this]; exact (measurable_const.mul measurable_id) hS
  rw [← integral_indicator hm, ← integral_indicator hS]
  have hcomp : (fun w : ℂ => (((r : ℂ) * ·) '' S).indicator f ((r : ℂ) * w)) = S.indicator (fun w => f ((r : ℂ) * w)) := by
    funext w
    have hiff : (r : ℂ) * w ∈ ((r : ℂ) * ·) '' S ↔ w ∈ S := by
      constructor
      · rintro ⟨u, hu, heq⟩; have := mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne') heq; rwa [← this]
      · intro hw; exact ⟨w, hw, rfl⟩
    by_cases hw : w ∈ S
    · rw [indicator_of_mem (hiff.2 hw), indicator_of_mem hw]
    · rw [indicator_of_notMem (mt hiff.1 hw), indicator_of_notMem hw]
  rw [← hcomp, integral_comp_mul_real_complex hr]
  field_simp [hr.ne']

/-- Scaling on ball z₀ r: ∫_{ball z₀ r} f z = r^2 * ∫_{unitDisk} f (z₀ + r * w). -/
lemma setIntegral_ball_affine (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) :
    ∫ z in ball z₀ r, f z = r ^ 2 * ∫ w in unitDisk, f (z₀ + (r : ℂ) * w) := by
  have hshift : MeasurePreserving (fun z : ℂ => z + z₀) volume volume := measurePreserving_add_right volume z₀
  have hpre : (fun z : ℂ => z + z₀) ⁻¹' ball z₀ r = ball (0 : ℂ) r := by
    ext z; simp [mem_ball, dist_eq_norm]
  have h1 : ∫ z in ball z₀ r, f z = ∫ z in ball (0 : ℂ) r, f (z + z₀) := by
    have := hshift.setIntegral_preimage_emb (Homeomorph.addRight z₀).measurableEmbedding f (ball z₀ r)
    rw [hpre] at this; exact this.symm
  have himg : ((r : ℂ) * ·) '' unitDisk = ball (0 : ℂ) r := by
    ext z; simp only [mem_image, unitDisk, mem_ball_zero_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; nlinarith
    · intro hz; refine ⟨(r⁻¹ : ℂ) * z, ?_, by rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul]⟩
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      calc r⁻¹ * ‖z‖ < r⁻¹ * r := by gcongr
        _ = 1 := inv_mul_cancel₀ hr.ne'
  rw [h1, ← himg, setIntegral_comp_mul_real_complex hr unitDisk_isOpen.measurableSet]
  congr 1; refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun w _ => by rw [add_comm]

/-- Rescaled IBP lemma on ball 0 r for dx (0 < r). -/
lemma ibp_dx_ball {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ z in ball (0 : ℂ) r, (f z * dx g z + dx f z * g z) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ := by
  set fr : ℂ → ℝ := fun w => f ((r : ℂ) * w)
  set gr : ℂ → ℝ := fun w => g ((r : ℂ) * w)
  have hfr : ContDiff ℝ 1 fr := hf.comp (contDiff_const.mul contDiff_id)
  have hgr : ContDiff ℝ 1 gr := hg.comp (contDiff_const.mul contDiff_id)
  have hdx_r : ∀ (q : ℂ → ℝ), ContDiff ℝ 1 q → ∀ w : ℂ, dx (fun u => q ((r : ℂ) * u)) w = r * dx q ((r : ℂ) * w) :=
    fun q hq w => by
      have hmul_fd : HasFDerivAt (fun u : ℂ => (r : ℂ) * u) (r • ContinuousLinearMap.id ℝ ℂ) w := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have : (fun h : ℂ => (r : ℂ) * (w + h) - (r : ℂ) * w - (r • ContinuousLinearMap.id ℝ ℂ) h) = fun _ => 0 := by
          funext h; simp [Complex.real_smul]; ring
        rw [this]; exact Asymptotics.isLittleO_zero _ _
      have hq' := (hq.differentiable (by norm_num)).differentiableAt (x := (r : ℂ) * w)
      have hcomp := hq'.hasFDerivAt.comp w hmul_fd
      change HasFDerivAt (fun u : ℂ => q ((r : ℂ) * u)) _ w at hcomp
      rw [dx_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
      simp [dx_eq_fderiv hq']
  have hibp := ibp_dx_unitDisk hfr hgr
  rw [setIntegral_ball_affine 0 hr]
  simp_rw [zero_add]
  have hrew : ∫ w in unitDisk, (fr w * dx gr w + dx fr w * gr w) =
      r * ∫ w in unitDisk, (f ((r : ℂ) * w) * dx g ((r : ℂ) * w) + dx f ((r : ℂ) * w) * g ((r : ℂ) * w)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun w _ => ?_
    change f ((r : ℂ) * w) * dx (fun u => g ((r : ℂ) * u)) w +
        dx (fun u => f ((r : ℂ) * u)) w * g ((r : ℂ) * w) = _
    rw [hdx_r f hf w, hdx_r g hg w]; ring
  rw [hrew] at hibp
  calc r ^ 2 * ∫ w in unitDisk, (f ((r : ℂ) * w) * dx g ((r : ℂ) * w) + dx f ((r : ℂ) * w) * g ((r : ℂ) * w))
      = r * (r * ∫ w in unitDisk, (f ((r : ℂ) * w) * dx g ((r : ℂ) * w) + dx f ((r : ℂ) * w) * g ((r : ℂ) * w))) := by ring
    _ = r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ := by rw [hibp]

/-- Rescaled IBP lemma on ball 0 r for dy (0 < r). -/
lemma ibp_dy_ball {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ z in ball (0 : ℂ) r, (f z * dy g z + dy f z * g z) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ := by
  set fr : ℂ → ℝ := fun w => f ((r : ℂ) * w)
  set gr : ℂ → ℝ := fun w => g ((r : ℂ) * w)
  have hfr : ContDiff ℝ 1 fr := hf.comp (contDiff_const.mul contDiff_id)
  have hgr : ContDiff ℝ 1 gr := hg.comp (contDiff_const.mul contDiff_id)
  have hdy_r : ∀ (q : ℂ → ℝ), ContDiff ℝ 1 q → ∀ w : ℂ, dy (fun u => q ((r : ℂ) * u)) w = r * dy q ((r : ℂ) * w) :=
    fun q hq w => by
      have hmul_fd : HasFDerivAt (fun u : ℂ => (r : ℂ) * u) (r • ContinuousLinearMap.id ℝ ℂ) w := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have : (fun h : ℂ => (r : ℂ) * (w + h) - (r : ℂ) * w - (r • ContinuousLinearMap.id ℝ ℂ) h) = fun _ => 0 := by
          funext h; simp [Complex.real_smul]; ring
        rw [this]; exact Asymptotics.isLittleO_zero _ _
      have hq' := (hq.differentiable (by norm_num)).differentiableAt (x := (r : ℂ) * w)
      have hcomp := hq'.hasFDerivAt.comp w hmul_fd
      change HasFDerivAt (fun u : ℂ => q ((r : ℂ) * u)) _ w at hcomp
      rw [dy_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
      simp [dy_eq_fderiv hq']
  have hibp := ibp_dy_unitDisk hfr hgr
  rw [setIntegral_ball_affine 0 hr]
  simp_rw [zero_add]
  have hrew : ∫ w in unitDisk, (fr w * dy gr w + dy fr w * gr w) =
      r * ∫ w in unitDisk, (f ((r : ℂ) * w) * dy g ((r : ℂ) * w) + dy f ((r : ℂ) * w) * g ((r : ℂ) * w)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun w _ => ?_
    change f ((r : ℂ) * w) * dy (fun u => g ((r : ℂ) * u)) w +
        dy (fun u => f ((r : ℂ) * u)) w * g ((r : ℂ) * w) = _
    rw [hdy_r f hf w, hdy_r g hg w]; ring
  rw [hrew] at hibp
  calc r ^ 2 * ∫ w in unitDisk, (f ((r : ℂ) * w) * dy g ((r : ℂ) * w) + dy f ((r : ℂ) * w) * g ((r : ℂ) * w))
      = r * (r * ∫ w in unitDisk, (f ((r : ℂ) * w) * dy g ((r : ℂ) * w) + dy f ((r : ℂ) * w) * g ((r : ℂ) * w))) := by ring
    _ = r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ := by rw [hibp]

end SingleWellRefute
