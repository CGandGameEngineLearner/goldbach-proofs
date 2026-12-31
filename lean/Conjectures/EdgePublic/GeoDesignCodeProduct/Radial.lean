import Conjectures.EdgePublic.GeoDesignCodeProduct.Duality

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff SchwartzMap Convolution

/-! ### Part 3b: Radial Schwartz bump, circle averages, and 2D Hankel inversion -/

noncomputable def rotLIE (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := star u * z
  left_inv z := by
    have h : star u * u = 1 := by
      have hsq : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_comm, hsq, hu]; norm_num
    dsimp only; rw [← mul_assoc, h, one_mul]
  right_inv z := by
    have h : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    dsimp only; rw [← mul_assoc, h, one_mul]
  map_add' := mul_add u
  map_smul' r z := by simp [Complex.real_smul]; ring
  norm_map' z := by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul]

lemma integral_comp_rot_eq (u : ℂ) (hu : ‖u‖ = 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) : ∫ z : ℂ, g (u * z) = ∫ z : ℂ, g z :=
  ((rotLIE u hu).measurePreserving).integral_comp (rotLIE u hu).toHomeomorph.measurableEmbedding g

lemma integral_radial_eq_polar {g : ℝ → ℝ} (hg : Integrable (fun z : ℂ => g ‖z‖)) :
    ∫ z : ℂ, g ‖z‖ = 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r * g r := by
  rw [← Complex.integral_comp_polarCoord_symm (fun z => g ‖z‖)]
  have hrw : ∀ p ∈ polarCoord.target,
      p.1 • g ‖Complex.polarCoord.symm p‖ = (p.1 * g p.1) * (1 : ℝ) := by
    intro p hp
    have hp1 : 0 < p.1 := (Set.mem_prod.1 hp).1
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul, mul_one]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hrw]
  change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, (p.1 * g p.1) * (1 : ℝ) ∂(volume.prod volume) = _
  rw [setIntegral_prod_mul (f := fun r : ℝ => r * g r) (g := fun _ : ℝ => (1 : ℝ))]
  have hθ : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo]
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.toReal_ofReal (by positivity)]
  rw [hθ]; ring

lemma complex_inner_eq (x y : ℂ) : ⟪x, y⟫ = x.re * y.re + x.im * y.im := by
  simp [Complex.inner, mul_comm]

lemma besselJ0_eq_circleAvg_exp (x : ℂ) :
    (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((⟪x, Complex.exp (Complex.I * (φ : ℂ))⟫ : ℝ) : ℂ)) =
    (besselJ0 ‖x‖ : ℂ) := by
  have hφ : ∀ φ : ℝ, ⟪x, Complex.exp (Complex.I * (φ : ℂ))⟫ =
      x.re * Real.cos φ + x.im * Real.sin φ := fun φ => by
    rw [complex_inner_eq, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  simp_rw [hφ]
  by_cases hx : x = 0
  · subst hx
    simp only [Complex.zero_re, Complex.zero_im, zero_mul, add_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      mul_one, norm_zero, besselJ0, Real.cos_zero]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp; simp
  · let α := Complex.arg x
    have hre : x.re = ‖x‖ * Real.cos α := by
      have := Complex.cos_arg hx; have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      field_simp at this; linarith
    have him : x.im = ‖x‖ * Real.sin α := by
      have := Complex.sin_arg x; have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      field_simp at this; linarith
    have hcomb : ∀ φ : ℝ, x.re * Real.cos φ + x.im * Real.sin φ = ‖x‖ * Real.cos (φ - α) := fun φ => by
      rw [hre, him, Real.cos_sub]; ring
    simp_rw [hcomb]
    let g : ℝ → ℂ := fun ψ => Complex.exp (Complex.I * ((‖x‖ * Real.cos ψ : ℝ) : ℂ))
    have hper : Function.Periodic g (2 * Real.pi) := fun ψ => by
      dsimp [g]; rw [Real.cos_add_two_pi]
    have hsh : ∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ - α) = ∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ := by
      rw [intervalIntegral.integral_comp_sub_right g α, zero_sub,
        show 2 * Real.pi - α = -α + 2 * Real.pi by ring]
      simpa using hper.intervalIntegral_add_eq (-α) 0
    change (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ - α) = _
    rw [hsh]
    have hgc : Continuous g := by dsimp [g]; fun_prop
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) 0 Real.pi)
      (hgc.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
    have hsym : ∫ ψ in Real.pi..(2 * Real.pi), g ψ = ∫ ψ in (0 : ℝ)..Real.pi, g ψ := by
      have h1 := intervalIntegral.integral_comp_sub_left g (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
      have heq : (fun ψ => g (2 * Real.pi - ψ)) = g := by ext ψ; dsimp [g]; rw [Real.cos_two_pi_sub]
      rw [heq, show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at h1
      exact h1.symm
    have htot : ∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ = 2 * ∫ ψ in (0 : ℝ)..Real.pi, g ψ := by
      rw [← hsp, hsym]; ring
    rw [htot]
    have hre_g : ∀ ψ : ℝ, g ψ = (Real.cos (‖x‖ * Real.cos ψ) : ℂ) +
        (Real.sin (‖x‖ * Real.cos ψ) : ℂ) * Complex.I := fun ψ => by
      dsimp [g]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp_rw [hre_g]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
    have hsin_zero : ∫ ψ in (0 : ℝ)..Real.pi, (Real.sin (‖x‖ * Real.cos ψ) : ℂ) * Complex.I = 0 := by
      rw [intervalIntegral.integral_mul_const]
      suffices ∫ ψ in (0 : ℝ)..Real.pi, Real.sin (‖x‖ * Real.cos ψ) = 0 by
        have hc : ∫ ψ in (0 : ℝ)..Real.pi, (Real.sin (‖x‖ * Real.cos ψ) : ℂ) =
            ((∫ ψ in (0 : ℝ)..Real.pi, Real.sin (‖x‖ * Real.cos ψ) : ℝ) : ℂ) :=
          Complex.ofRealCLM.intervalIntegral_comp_comm
            ((Real.continuous_sin.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable (μ := volume) 0 Real.pi)
        rw [hc, this, Complex.ofReal_zero, zero_mul]
      have h1 := intervalIntegral.integral_comp_sub_left (fun ψ => Real.sin (‖x‖ * Real.cos ψ)) Real.pi
        (a := (0 : ℝ)) (b := Real.pi)
      have heq : (fun ψ => Real.sin (‖x‖ * Real.cos (Real.pi - ψ))) =
          fun ψ => -Real.sin (‖x‖ * Real.cos ψ) := by
        ext ψ; rw [Real.cos_pi_sub, mul_neg, Real.sin_neg]
      rw [heq, intervalIntegral.integral_neg, sub_self, sub_zero] at h1
      linarith
    rw [hsin_zero, add_zero]
    have hc_re : ∫ ψ in (0 : ℝ)..Real.pi, (Real.cos (‖x‖ * Real.cos ψ) : ℂ) =
        ((∫ ψ in (0 : ℝ)..Real.pi, Real.cos (‖x‖ * Real.cos ψ) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm
        ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable (μ := volume) 0 Real.pi)
    rw [hc_re]; dsimp [besselJ0]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp

lemma besselJ0_neg (x : ℝ) : besselJ0 (-x) = besselJ0 x := by
  exact congrArg ((1 / Real.pi) * ·) <| intervalIntegral.integral_congr fun φ _ => by
    rw [neg_mul, Real.cos_neg]

lemma besselJ0_eq_circleAvg_neg (r : ℝ) (ξ : ℂ) :
    (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (↑(-2 * Real.pi * ⟪(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)), ξ⟫) * Complex.I) =
    (besselJ0 (2 * Real.pi * r * ‖ξ‖) : ℂ) := by
  have h := besselJ0_eq_circleAvg_exp (-(2 * Real.pi * r) • ξ)
  have heq : ∀ φ : ℝ,
      Complex.exp (↑(-2 * Real.pi * ⟪(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)), ξ⟫) * Complex.I) =
      Complex.exp (Complex.I * ((⟪-(2 * Real.pi * r) • ξ, Complex.exp (Complex.I * (φ : ℂ))⟫ : ℝ) : ℂ)) := by
    intro φ; congr 1
    rw [real_inner_smul_left, real_inner_comm ξ,
      show (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) = r • Complex.exp (Complex.I * (φ : ℂ)) from (Complex.real_smul ..).symm,
      real_inner_smul_right]
    push_cast; ring
  simp_rw [heq]; rw [h]
  refine congrArg Complex.ofReal ?_
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
  · push Not at hr
    rw [abs_of_neg hr, show 2 * Real.pi * -r * ‖ξ‖ = -(2 * Real.pi * r * ‖ξ‖) by ring, besselJ0_neg]

/-- Construction of a smooth, compactly supported, radial, nonnegative, unit-mass Schwartz bump `u_ε`
    and its self-convolution `ψ_ε = u_ε ⋆ u_ε`! -/
noncomputable def rawBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) where
  rIn := (ε / 4) ^ 2
  rOut := (ε / 2) ^ 2
  rIn_pos := by positivity
  rIn_lt_rOut := by nlinarith

noncomputable def bumpU0 (ε : ℝ) (hε : 0 < ε) (z : ℂ) : ℝ :=
  rawBump ε hε (z.re ^ 2 + z.im ^ 2)

lemma bumpU0_norm_sq (ε : ℝ) (hε : 0 < ε) (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma bumpU0_nonneg (ε : ℝ) (hε : 0 < ε) (z : ℂ) : 0 ≤ bumpU0 ε hε z :=
  (rawBump ε hε).nonneg

lemma bumpU0_zero_of_le (ε : ℝ) (hε : 0 < ε) {z : ℂ} (hz : ε / 2 ≤ ‖z‖) : bumpU0 ε hε z = 0 := by
  dsimp [bumpU0]
  refine (rawBump ε hε).zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, bumpU0_norm_sq ε hε z, abs_of_nonneg (sq_nonneg _)]
  change (ε / 2) ^ 2 ≤ ‖z‖ ^ 2
  nlinarith

lemma bumpU0_contDiff (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (bumpU0 ε hε) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (rawBump ε hε : ℝ → ℝ) := (rawBump ε hε).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.re ^ 2 + z.im ^ 2) :=
    (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact h1.comp h2

lemma bumpU0_hasCompactSupport (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (bumpU0 ε hε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (ε / 2)) fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    exact hz (bumpU0_zero_of_le ε hε hlt.le)

lemma bumpU0_integral_pos (ε : ℝ) (hε : 0 < ε) : 0 < ∫ z : ℂ, bumpU0 ε hε z := by
  have hc : Continuous (bumpU0 ε hε) := (bumpU0_contDiff ε hε).continuous
  have hi : Integrable (bumpU0 ε hε) := hc.integrable_of_hasCompactSupport (bumpU0_hasCompactSupport ε hε)
  refine (integral_pos_iff_support_of_nonneg (bumpU0_nonneg ε hε) hi).2 ?_
  have hsub : Metric.ball (0 : ℂ) (ε / 4) ⊆ Function.support (bumpU0 ε hε) := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h1 : bumpU0 ε hε z = 1 := (rawBump ε hε).one_of_mem_closedBall <| by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, bumpU0_norm_sq ε hε z, abs_of_nonneg (sq_nonneg _)]
      change ‖z‖ ^ 2 ≤ (ε / 4) ^ 2; have hnn : 0 ≤ ‖z‖ := norm_nonneg z; nlinarith
    simp [h1]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℂ) (by positivity)) (measure_mono hsub)

noncomputable def bumpU (ε : ℝ) (hε : 0 < ε) : 𝓢(ℂ, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun z : ℂ => ((bumpU0 ε hε z / ∫ w : ℂ, bumpU0 ε hε w : ℝ) : ℂ))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (ε / 2)) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push_neg at hlt
      exact hz (by simp [bumpU0_zero_of_le ε hε hlt.le]))
    (Complex.ofRealCLM.contDiff.comp ((bumpU0_contDiff ε hε).div_const _))

/-- `bumpPsi ε := bumpU ε ⋆ bumpU ε` in `𝓢(ℂ, ℂ)`: real, `≥ 0`, radial, `supp ⊆ B(0, ε)`, `∫ = 1`, `𝓕 ≥ 0`! -/
noncomputable def bumpPsi (ε : ℝ) (hε : 0 < ε) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (bumpU ε hε) (bumpU ε hε)

lemma bumpU_eq_real (ε : ℝ) (hε : 0 < ε) (z : ℂ) :
    bumpU ε hε z = ((bumpU0 ε hε z / ∫ w : ℂ, bumpU0 ε hε w : ℝ) : ℂ) := rfl

lemma bumpU_radial (ε : ℝ) (hε : 0 < ε) {z w : ℂ} (h : ‖z‖ = ‖w‖) : bumpU ε hε z = bumpU ε hε w := by
  simp only [bumpU_eq_real, bumpU0, bumpU0_norm_sq ε hε, h]

lemma bumpU_nonneg (ε : ℝ) (hε : 0 < ε) (z : ℂ) : 0 ≤ (bumpU ε hε z).re := by
  rw [bumpU_eq_real, Complex.ofReal_re]
  exact div_nonneg (bumpU0_nonneg ε hε z) (bumpU0_integral_pos ε hε).le

lemma bumpU_im_zero (ε : ℝ) (hε : 0 < ε) (z : ℂ) : (bumpU ε hε z).im = 0 := by
  rw [bumpU_eq_real, Complex.ofReal_im]

lemma bumpU_zero_of_le (ε : ℝ) (hε : 0 < ε) {z : ℂ} (hz : ε / 2 ≤ ‖z‖) : bumpU ε hε z = 0 := by
  simp [bumpU_eq_real, bumpU0_zero_of_le ε hε hz]

lemma bumpU_integral_eq_one (ε : ℝ) (hε : 0 < ε) : ∫ z : ℂ, bumpU ε hε z = 1 := by
  have hc : (fun z : ℂ => bumpU ε hε z) =
      fun z => ((bumpU0 ε hε z / ∫ w : ℂ, bumpU0 ε hε w : ℝ) : ℂ) := rfl
  rw [hc, integral_complex_ofReal]
  have hr : ∫ z : ℂ, bumpU0 ε hε z / ∫ w : ℂ, bumpU0 ε hε w = 1 := by
    rw [integral_div, div_self (bumpU0_integral_pos ε hε).ne']
  rw [hr, Complex.ofReal_one]

lemma bumpPsi_eq_conv (ε : ℝ) (hε : 0 < ε) (x : ℂ) :
    bumpPsi ε hε x = ∫ y : ℂ, bumpU ε hε y * bumpU ε hε (x - y) :=
  SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (bumpU ε hε) (bumpU ε hε) x

lemma fourier_bumpPsi_eq (ε : ℝ) (hε : 0 < ε) (ξ : ℂ) :
    𝓕 (bumpPsi ε hε) ξ = (𝓕 (bumpU ε hε) ξ) ^ 2 := by
  dsimp [bumpPsi]
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply', sq]

lemma fourier_bumpU_real (ε : ℝ) (hε : 0 < ε) (ξ : ℂ) : (𝓕 (bumpU ε hε) ξ).im = 0 := by
  have heq : 𝓕 (bumpU ε hε) ξ = ∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * ⟪z, ξ⟫) * Complex.I) * bumpU ε hε z := by
    change 𝓕 (bumpU ε hε : ℂ → ℂ) ξ = _; rw [Real.fourier_eq']; rfl
  rw [heq]
  have hconj : (starRingEnd ℂ) (∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * ⟪z, ξ⟫) * Complex.I) * bumpU ε hε z) =
      ∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * ⟪z, ξ⟫) * Complex.I) * bumpU ε hε z := by
    rw [← integral_conj]
    have hrw : ∀ z : ℂ,
        (starRingEnd ℂ) (Complex.exp (↑(-2 * Real.pi * ⟪z, ξ⟫) * Complex.I) * bumpU ε hε z) =
        Complex.exp (↑(-2 * Real.pi * ⟪-z, ξ⟫) * Complex.I) * bumpU ε hε (-z) := fun z => by
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        inner_neg_left, bumpU_radial ε hε (norm_neg z),
        show (bumpU ε hε z) = ((bumpU ε hε z).re : ℂ) from Complex.ext rfl (bumpU_im_zero ε hε z)]
      simp only [Complex.conj_ofReal]; congr 2; push_cast; ring
    simp_rw [hrw]
    exact integral_neg_eq_self (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * ⟪z, ξ⟫) * Complex.I) * bumpU ε hε z) volume
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

lemma fourier_bumpPsi_real_nonneg (ε : ℝ) (hε : 0 < ε) (ξ : ℂ) :
    (𝓕 (bumpPsi ε hε) ξ).im = 0 ∧ 0 ≤ (𝓕 (bumpPsi ε hε) ξ).re := by
  rw [fourier_bumpPsi_eq, sq]
  have hi := fourier_bumpU_real ε hε ξ
  simp only [Complex.mul_im, Complex.mul_re, hi, mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨trivial, mul_self_nonneg _⟩

lemma fourier_bumpPsi_zero (ε : ℝ) (hε : 0 < ε) : 𝓕 (bumpPsi ε hε) 0 = 1 := by
  rw [fourier_bumpPsi_eq]
  have h0 : 𝓕 (bumpU ε hε) 0 = 1 := by
    change 𝓕 (bumpU ε hε : ℂ → ℂ) 0 = 1
    rw [Real.fourier_eq']
    simp [bumpU_integral_eq_one ε hε]
  rw [h0, one_pow]

lemma bumpPsi_real_nonneg (ε : ℝ) (hε : 0 < ε) (x : ℂ) :
    (bumpPsi ε hε x).im = 0 ∧ 0 ≤ (bumpPsi ε hε x).re := by
  rw [bumpPsi_eq_conv]
  have hrew : (fun y : ℂ => bumpU ε hε y * bumpU ε hε (x - y)) =
      fun y => (((bumpU ε hε y).re * (bumpU ε hε (x - y)).re : ℝ) : ℂ) := by
    ext y
    apply Complex.ext <;> simp [bumpU_im_zero ε hε y, bumpU_im_zero ε hε (x - y)]
  rw [hrew, integral_complex_ofReal]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact integral_nonneg fun y => mul_nonneg (bumpU_nonneg ε hε y) (bumpU_nonneg ε hε (x - y))⟩

lemma bumpPsi_zero_of_le (ε : ℝ) (hε : 0 < ε) {x : ℂ} (hx : ε ≤ ‖x‖) : bumpPsi ε hε x = 0 := by
  rw [bumpPsi_eq_conv]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  change bumpU ε hε y * bumpU ε hε (x - y) = 0
  by_cases hy : ε / 2 ≤ ‖y‖
  · rw [bumpU_zero_of_le ε hε hy, zero_mul]
  · push Not at hy
    have hxy : ε / 2 ≤ ‖x - y‖ := by
      have := norm_sub_norm_le x y; linarith
    rw [bumpU_zero_of_le ε hε hxy, mul_zero]

lemma bumpPsi_radial (ε : ℝ) (hε : 0 < ε) {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    bumpPsi ε hε x = bumpPsi ε hε y := by
  by_cases hx : x = 0
  · subst hx; have hy : y = 0 := norm_eq_zero.1 (by rw [← h, norm_zero]); subst hy; rfl
  · let u : ℂ := y / x
    have hu : ‖u‖ = 1 := by dsimp [u]; rw [norm_div, h, div_self (by rw [← h]; exact norm_ne_zero_iff.2 hx)]
    have hux : u * x = y := div_mul_cancel₀ y hx
    rw [bumpPsi_eq_conv, bumpPsi_eq_conv, ← hux,
      ← integral_comp_rot_eq u hu (fun w => bumpU ε hε w * bumpU ε hε (u * x - w))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [bumpU_radial ε hε (by rw [norm_mul, hu, one_mul] : ‖z‖ = ‖u * z‖),
      show u * x - u * z = u * (x - z) by ring,
      bumpU_radial ε hε (by rw [norm_mul, hu, one_mul] : ‖x - z‖ = ‖u * (x - z)‖)]

lemma fourier_bumpPsi_radial (ε : ℝ) (hε : 0 < ε) {ξ η : ℂ} (h : ‖ξ‖ = ‖η‖) :
    𝓕 (bumpPsi ε hε) ξ = 𝓕 (bumpPsi ε hε) η := by
  by_cases hξ : ξ = 0
  · subst hξ; have hη : η = 0 := norm_eq_zero.1 (by rw [← h, norm_zero]); subst hη; rfl
  · let u : ℂ := η / ξ
    have hu : ‖u‖ = 1 := by dsimp [u]; rw [norm_div, h, div_self (by rw [← h]; exact norm_ne_zero_iff.2 hξ)]
    have huξ : u * ξ = η := div_mul_cancel₀ η hξ
    change 𝓕 (bumpPsi ε hε : ℂ → ℂ) ξ = 𝓕 (bumpPsi ε hε : ℂ → ℂ) η
    rw [Real.fourier_eq', Real.fourier_eq', ← huξ,
      ← integral_comp_rot_eq u hu (fun v => Complex.exp (↑(-2 * Real.pi * ⟪v, u * ξ⟫) * Complex.I) • bumpPsi ε hε v)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have hinner : ⟪u * z, u * ξ⟫ = ⟪z, ξ⟫ := (rotLIE u hu).inner_map_map z ξ
    rw [hinner, bumpPsi_radial ε hε (by rw [norm_mul, hu, one_mul] : ‖z‖ = ‖u * z‖)]

lemma integral_bumpPsi_re_eq_one (ε : ℝ) (hε : 0 < ε) : ∫ z : ℂ, (bumpPsi ε hε z).re = 1 := by
  have h0 : 𝓕 (bumpPsi ε hε) 0 = ∫ z : ℂ, bumpPsi ε hε z := by
    change 𝓕 (bumpPsi ε hε : ℂ → ℂ) 0 = _
    rw [Real.fourier_eq']; simp
  rw [fourier_bumpPsi_zero] at h0
  have hrew : (fun z : ℂ => bumpPsi ε hε z) = fun z => ((bumpPsi ε hε z).re : ℂ) :=
    funext fun z => Complex.ext rfl (bumpPsi_real_nonneg ε hε z).1
  rw [hrew, integral_complex_ofReal] at h0
  exact_mod_cast h0.symm

lemma fourier_bumpPsi_deriv_bound (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |iteratedDeriv j (fun r : ℝ => (𝓕 (bumpPsi ε hε) (r : ℂ)).re) t| ≤ C := by
  let F : 𝓢(ℂ, ℂ) := 𝓕 (bumpPsi ε hε)
  obtain ⟨C, hCpos, hC⟩ := F.decay 0 j
  refine ⟨C, hCpos, fun t => ?_⟩
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (F : ℂ → ℂ) := F.smooth ⊤
  have hsm : ∀ k : ℕ, iteratedDeriv k (fun r : ℝ => (F (r : ℂ)).re) t =
      (iteratedFDeriv ℝ k (F : ℂ → ℂ) (t : ℂ) (fun _ => (1 : ℂ))).re := by
    intro k; induction k generalizing t with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv m (fun r : ℝ => (F (r : ℂ)).re) =
          fun s : ℝ => (iteratedFDeriv ℝ m (F : ℂ → ℂ) (s : ℂ) (fun _ => (1 : ℂ))).re :=
        funext ih
      rw [heq]
      have hfd := (h1.differentiable_iteratedFDeriv (by exact_mod_cast (ENat.natCast_lt_top m) : (m : WithTop ℕ∞) < (⊤ : ℕ∞)) (t : ℂ)).hasFDerivAt
      have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℂ) ℂ (fun _ => (1 : ℂ))).hasFDerivAt.comp (t : ℂ) hfd
      have hlin := Complex.reCLM.hasFDerivAt.comp (t : ℂ) hev
      have hcomp := (hlin.comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t))).deriv
      have htail_eq : Fin.tail (fun _ : Fin (m + 1) => (1 : ℂ)) = fun _ => (1 : ℂ) := rfl
      rw [iteratedFDeriv_succ_apply_left]
      exact hcomp.trans (by simp only [Complex.reCLM_apply,
        ContinuousMultilinearMap.apply_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, Complex.ofReal_one, htail_eq])
  rw [hsm j]
  have h1n : ‖iteratedFDeriv ℝ j (F : ℂ → ℂ) (t : ℂ) (fun _ => (1 : ℂ))‖ ≤
      ‖iteratedFDeriv ℝ j (F : ℂ → ℂ) (t : ℂ)‖ := by
    have := (iteratedFDeriv ℝ j (F : ℂ → ℂ) (t : ℂ)).le_opNorm (fun _ => (1 : ℂ))
    simpa using this
  have hbd := hC (t : ℂ)
  simp only [pow_zero, one_mul] at hbd
  exact (Complex.abs_re_le_norm _).trans (h1n.trans hbd)

lemma fourier_bumpPsi_decay (ε : ℝ) (hε : 0 < ε) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℂ, ‖ξ‖ ^ p * |(𝓕 (bumpPsi ε hε) ξ).re| ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := (𝓕 (bumpPsi ε hε)).decay p 0
  refine ⟨C, hCpos, fun ξ => ?_⟩
  have := hC ξ
  rw [norm_iteratedFDeriv_zero] at this
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans this

/-- 2D Fourier transform of a circle average of `ψ_ε`: `𝓕(circleAvg ψ_ε r)(ξ) = 𝓕(ψ_ε)(ξ) * J₀(2π r ‖ξ‖)`. -/
noncomputable def circleAvgPsi (ε : ℝ) (hε : 0 < ε) (r : ℝ) (x : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    (bumpPsi ε hε (x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re

lemma circleAvgPsi_nonneg (ε : ℝ) (hε : 0 < ε) (r : ℝ) (x : ℂ) : 0 ≤ circleAvgPsi ε hε r x := by
  dsimp [circleAvgPsi]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by positivity) fun φ _ => (bumpPsi_real_nonneg ε hε _).2

lemma circleAvgPsi_zero_at_origin (ε : ℝ) (hε : 0 < ε) (r : ℝ) :
    circleAvgPsi ε hε r 0 = (bumpPsi ε hε (r : ℂ)).re := by
  dsimp [circleAvgPsi]
  have hrw : ∀ φ : ℝ,
      (bumpPsi ε hε (0 - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re =
      (bumpPsi ε hε (r : ℂ)).re := fun φ =>
    congrArg Complex.re <| bumpPsi_radial ε hε <| by
      calc ‖(0 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖
          = ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ := by rw [zero_sub, norm_neg]
        _ = ‖(r : ℂ)‖ * ‖Complex.exp (Complex.I * (φ : ℂ))‖ := norm_mul _ _
        _ = ‖(r : ℂ)‖ := by rw [Complex.norm_exp_I_mul_ofReal, mul_one]
  simp_rw [hrw]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

lemma circleAvgPsi_zero_of_le (ε : ℝ) (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) {x : ℂ}
    (hx : r + ε ≤ ‖x‖) : circleAvgPsi ε hε r x = 0 := by
  dsimp [circleAvgPsi]
  have hzero : ∀ φ : ℝ, (bumpPsi ε hε (x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re = 0 := by
    intro φ
    have hbd : ε ≤ ‖x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ := by
      have h1 := norm_sub_norm_le x ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h1
      linarith
    simp [bumpPsi_zero_of_le ε hε hbd]
  simp [hzero]

lemma circleAvgPsi_radial (ε : ℝ) (hε : 0 < ε) (r : ℝ) {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    circleAvgPsi ε hε r x = circleAvgPsi ε hε r y := by
  by_cases hx : x = 0
  · subst hx; have hy : y = 0 := norm_eq_zero.1 (by rw [← h, norm_zero]); subst hy; rfl
  · let α := Complex.arg (y / x)
    have hnm : ‖y / x‖ = 1 := by rw [norm_div, h, div_self (by rw [← h]; exact norm_ne_zero_iff.2 hx)]
    have heα : Complex.exp (Complex.I * (α : ℂ)) = y / x := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (y / x)
      rw [hnm, Complex.ofReal_one, one_mul] at h1
      rw [mul_comm, show (α : ℂ) = (Complex.arg (y / x) : ℂ) from rfl, h1]
    have hyx : Complex.exp (Complex.I * (α : ℂ)) * x = y := by
      rw [heα, div_mul_cancel₀ y hx]
    refine congrArg ((1 / (2 * Real.pi)) * ·) ?_
    let g : ℝ → ℝ := fun ψ => (bumpPsi ε hε (x - (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))).re
    have hper : Function.Periodic g (2 * Real.pi) := fun ψ => by
      dsimp [g]
      have : Complex.exp (Complex.I * ((ψ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (ψ : ℂ)) := by
        rw [show Complex.I * ((ψ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (ψ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [this]
    have hsh : ∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ - α) = ∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ := by
      rw [intervalIntegral.integral_comp_sub_right g α, zero_sub,
        show 2 * Real.pi - α = -α + 2 * Real.pi by ring]
      simpa using hper.intervalIntegral_add_eq (-α) 0
    rw [← hsh]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    exact congrArg Complex.re <| bumpPsi_radial ε hε <| by
      rw [← hyx]
      have hfac : Complex.exp (Complex.I * (α : ℂ)) * x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
          Complex.exp (Complex.I * (α : ℂ)) * (x - (r : ℂ) * Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ))) := by
        have : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (φ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_sub, ← mul_assoc, mul_comm (Complex.exp (Complex.I * (α : ℂ))) (r : ℂ), mul_assoc, this]
      rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Exact Hankel inversion formula for `circleAvgPsi`:
    `2 ∫_0^(⊤ : ℕ∞) t * 𝓕 ψ_ε(t/(2πk)) * J₀((r/k) t) * J₀(t θ) dt = 4 π k^2 * circleAvgPsi ε r (θ k)`! -/
lemma hankel_circleAvgPsi (ε : ℝ) (hε : 0 < ε) (r k θ : ℝ) (hk : 0 < k) :
    2 * ∫ t in Set.Ioi (0 : ℝ),
      t * (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re *
        besselJ0 (r / k * t) * besselJ0 (t * θ) =
    4 * Real.pi * k ^ 2 * circleAvgPsi ε hε r ((θ * k : ℝ) : ℂ) := by
  have hf_int : Integrable (fun ξ : ℂ =>
      Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ)⟫) * Complex.I) *
        (𝓕 (bumpPsi ε hε) ξ * (besselJ0 (2 * Real.pi * r * ‖ξ‖) : ℂ))) := by
    refine (𝓕 (bumpPsi ε hε)).integrable.norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact (by
        have h1 := (𝓕 (bumpPsi ε hε)).continuous
        have h2 := besselJ0_contDiff.continuous
        fun_prop : Continuous _).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (besselJ0_abs_le_one _) (norm_nonneg _)).trans_eq (mul_one _)
  -- First evaluate the 2D inverse Fourier integral via Fubini to equal `circleAvgPsi ε r (θ k)`!
  have hinv_eq : ∫ ξ : ℂ,
      Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ)⟫) * Complex.I) *
        (𝓕 (bumpPsi ε hε) ξ * (besselJ0 (2 * Real.pi * r * ‖ξ‖) : ℂ)) =
      (circleAvgPsi ε hε r ((θ * k : ℝ) : ℂ) : ℂ) := by
    have hsub : ∀ ξ : ℂ,
        Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ)⟫) * Complex.I) *
          (𝓕 (bumpPsi ε hε) ξ * (besselJ0 (2 * Real.pi * r * ‖ξ‖) : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))⟫) * Complex.I) *
            𝓕 (bumpPsi ε hε) ξ := by
      intro ξ
      rw [← besselJ0_eq_circleAvg_neg r ξ]
      rw [show Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ)⟫) * Complex.I) *
            (𝓕 (bumpPsi ε hε) ξ * ((1 / (2 * (Real.pi : ℂ))) * ∫ φ in (0 : ℝ)..(2 * Real.pi), _)) =
          (1 / (2 * (Real.pi : ℂ))) * ((Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ)⟫) * Complex.I) *
            𝓕 (bumpPsi ε hε) ξ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), _) by ring,
        ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [inner_sub_right]
      have hex : Complex.exp (↑(2 * Real.pi * (⟪ξ, ((θ * k : ℝ) : ℂ)⟫ - ⟪ξ, (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))⟫)) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ)⟫) * Complex.I) *
          Complex.exp (↑(-2 * Real.pi * ⟪(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)), ξ⟫) * Complex.I) := by
        rw [← Complex.exp_add, real_inner_comm ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ξ]
        congr 1; push_cast; ring
      rw [hex]; ring
    simp_rw [hsub]
    rw [integral_const_mul]
    let g : ℝ → ℂ → ℂ := fun φ ξ =>
      Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))⟫) * Complex.I) *
        𝓕 (bumpPsi ε hε) ξ
    have hprod_int : Integrable (Function.uncurry g)
        ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod volume) := by
      have hi1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      refine (hi1.mul_prod (𝓕 (bumpPsi ε hε)).integrable.norm).mono' ?_ ?_
      · exact (by
          have := (𝓕 (bumpPsi ε hε)).continuous
          dsimp [Function.uncurry, g]; fun_prop : Continuous _).aestronglyMeasurable
      · exact ae_of_all _ fun p => by
          dsimp [Function.uncurry, g]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hswap : ∫ ξ : ℂ, ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ξ =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ : ℂ, g φ ξ := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact (MeasureTheory.integral_integral_swap hprod_int).symm
    change (1 / (2 * (Real.pi : ℂ))) * ∫ ξ : ℂ, ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ξ = _
    rw [hswap]
    have heval_φ : ∀ φ : ℝ, ∫ ξ : ℂ, g φ ξ =
        bumpPsi ε hε (((θ * k : ℝ) : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := fun φ => by
      let y0 : ℂ := ((θ * k : ℝ) : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
      have hinv : 𝓕⁻ (((𝓕 (bumpPsi ε hε) : 𝓢(ℂ, ℂ)) : ℂ → ℂ)) y0 = bumpPsi ε hε y0 := by
        rw [← SchwartzMap.fourierInv_coe]
        exact congrArg (fun F : 𝓢(ℂ, ℂ) => F y0) (FourierTransform.fourierInv_fourier_eq (bumpPsi ε hε))
      rw [← hinv, Real.fourierInv_eq']
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [g, y0, smul_eq_mul]
    simp_rw [heval_φ]
    have hrw_re : (fun φ : ℝ => bumpPsi ε hε (((θ * k : ℝ) : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
        fun φ : ℝ => ((bumpPsi ε hε (((θ * k : ℝ) : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re : ℂ) :=
      funext fun φ => Complex.ext rfl (bumpPsi_real_nonneg ε hε _).1
    rw [hrw_re]
    have hof := Complex.ofRealCLM.intervalIntegral_comp_comm
      (f := fun φ : ℝ => (bumpPsi ε hε (((θ * k : ℝ) : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re)
      ((Complex.continuous_re.comp ((bumpPsi ε hε).continuous.comp
        (continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))))).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    simp only [Complex.ofRealCLM_apply] at hof
    rw [hof]; dsimp [circleAvgPsi]; push_cast; rfl
  -- Now evaluate the SAME 2D integral in polar coordinates!
  have hpol : ∫ ξ : ℂ,
      Complex.exp (↑(2 * Real.pi * ⟪ξ, ((θ * k : ℝ) : ℂ)⟫) * Complex.I) *
        (𝓕 (bumpPsi ε hε) ξ * (besselJ0 (2 * Real.pi * r * ‖ξ‖) : ℂ)) =
      ((2 * Real.pi * ∫ ρ in Set.Ioi (0 : ℝ),
        ρ * (𝓕 (bumpPsi ε hε) (ρ : ℂ)).re * besselJ0 (2 * Real.pi * r * ρ) * besselJ0 (2 * Real.pi * ρ * θ * k) : ℝ) : ℂ) := by
    rw [← Complex.integral_comp_polarCoord_symm]
    have hrew : ∀ p ∈ polarCoord.target,
        p.1 • (Complex.exp (↑(2 * Real.pi * ⟪Complex.polarCoord.symm p, ((θ * k : ℝ) : ℂ)⟫) * Complex.I) *
          (𝓕 (bumpPsi ε hε) (Complex.polarCoord.symm p) * (besselJ0 (2 * Real.pi * r * ‖Complex.polarCoord.symm p‖) : ℂ))) =
        ((p.1 * (𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re * besselJ0 (2 * Real.pi * r * p.1) : ℝ) : ℂ) *
          Complex.exp (↑(2 * Real.pi * p.1 * θ * k * Real.cos p.2) * Complex.I) := by
      intro p hp
      have hp1 : 0 < p.1 := (Set.mem_prod.1 hp).1
      have hnm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
      have hrad := fourier_bumpPsi_radial ε hε (ξ := Complex.polarCoord.symm p) (η := (p.1 : ℂ)) (by
        rw [hnm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1])
      have hre_f : 𝓕 (bumpPsi ε hε) (p.1 : ℂ) = ((𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re : ℂ) :=
        Complex.ext rfl (fourier_bumpPsi_real_nonneg ε hε _).1
      have hinn : ⟪Complex.polarCoord.symm p, ((θ * k : ℝ) : ℂ)⟫ = p.1 * θ * k * Real.cos p.2 := by
        rw [complex_inner_eq, Complex.polarCoord_symm_apply]
        simp [Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re]; ring
      rw [hnm, hrad, hre_f, hinn, Complex.real_smul]
      set fv : ℝ := (𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re
      simp only [Complex.ofReal_re]; push_cast; ring
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hrew]
    change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ((p.1 * (𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re * besselJ0 (2 * Real.pi * r * p.1) : ℝ) : ℂ) *
        Complex.exp (↑(2 * Real.pi * p.1 * θ * k * Real.cos p.2) * Complex.I) ∂(volume.prod volume) = _
    have hint_p : IntegrableOn
        (fun p : ℝ × ℝ => ((p.1 * (𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re * besselJ0 (2 * Real.pi * r * p.1) : ℝ) : ℂ) *
          Complex.exp (↑(2 * Real.pi * p.1 * θ * k * Real.cos p.2) * Complex.I))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      obtain ⟨C, hCpos, hC⟩ := fourier_bumpPsi_decay ε hε 3
      obtain ⟨C0, hC0pos, hC0⟩ := fourier_bumpPsi_decay ε hε 0
      let Cm : ℝ := max C C0
      have hdom : IntegrableOn (fun p : ℝ × ℝ =>
          (if p.1 ≤ 1 then Cm else Cm / p.1 ^ 2) * (1 : ℝ))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        have hφi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) volume := by
          rw [integrableOn_const_iff]; right; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
        refine MeasureTheory.Integrable.mul_prod (f := fun ρ : ℝ => if ρ ≤ 1 then Cm else Cm / ρ ^ 2) (g := fun _ : ℝ => (1 : ℝ)) ?_ hφi
        have h1 : IntegrableOn (fun ρ : ℝ => Cm) (Set.Ioc 0 1) := by
          rw [integrableOn_const_iff]; right; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
        have h2 : IntegrableOn (fun ρ : ℝ => Cm / ρ ^ 2) (Set.Ioi 1) := by
          have := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) (by norm_num)
          exact IntegrableOn.congr_fun (this.const_mul Cm) (fun ρ hρ => by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [hρ.out]),
              Real.rpow_natCast, div_eq_mul_inv]) measurableSet_Ioi
        have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
          ext ρ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
          · intro h; by_cases h1' : ρ ≤ 1; exact Or.inl ⟨h, h1'⟩; exact Or.inr (lt_of_not_ge h1')
          · rintro (⟨h, _⟩ | h); exact h; linarith
        rw [hun]
        exact (h1.congr_fun (fun ρ hρ => by simp [hρ.2]) measurableSet_Ioc).union
          (h2.congr_fun (fun ρ hρ => by simp [not_le.2 hρ.out]) measurableSet_Ioi)
      refine hdom.mono' (by
        have := (𝓕 (bumpPsi ε hε)).continuous; have := besselJ0_contDiff.continuous
        fun_prop : Continuous _).aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => by
        have hp1 : 0 < p.1 := hp.1
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_pos hp1, mul_one]
        have hjb := besselJ0_abs_le_one (2 * Real.pi * r * p.1)
        have hfb0 : |(𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re| ≤ C0 := by simpa using hC0 (p.1 : ℂ)
        split_ifs with hle
        · have h1 : p.1 * |(𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re| ≤ Cm := by
            have := hfb0.trans (le_max_right C C0)
            nlinarith [abs_nonneg (𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re]
          exact (mul_le_mul_of_nonneg_left hjb (by positivity)).trans (by linarith)
        · push Not at hle
          have h3 := hC (p.1 : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1] at h3
          have hdiv : p.1 * |(𝓕 (bumpPsi ε hε) (p.1 : ℂ)).re| ≤ Cm / p.1 ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            have := h3.trans (le_max_left C C0); linarith
          exact (mul_le_mul_of_nonneg_left hjb (by positivity)).trans (by linarith)
    rw [setIntegral_prod _ hint_p]
    have hφ_ev : ∀ ρ : ℝ,
        ∫ φ in Set.Ioo (-Real.pi) Real.pi,
          Complex.exp (↑(2 * Real.pi * ρ * θ * k * Real.cos φ) * Complex.I) =
        ((2 * Real.pi * besselJ0 (2 * Real.pi * ρ * θ * k) : ℝ) : ℂ) := by
      intro ρ
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      let g : ℝ → ℂ := fun φ => Complex.exp (↑(2 * Real.pi * ρ * θ * k * Real.cos φ) * Complex.I)
      have hper : Function.Periodic g (2 * Real.pi) := fun φ => by
        dsimp [g]; rw [Real.cos_add_two_pi]
      have hsh : ∫ φ in (-Real.pi)..Real.pi, g φ = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
        simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
          (hper.intervalIntegral_add_eq (-Real.pi) 0)
      change ∫ φ in (-Real.pi)..Real.pi, g φ = _
      rw [hsh]
      have h := besselJ0_eq_circleAvg_exp ((2 * Real.pi * ρ * θ * k : ℝ) : ℂ)
      have hrw2 : ∀ φ : ℝ,
          Complex.exp (Complex.I * ((⟪((2 * Real.pi * ρ * θ * k : ℝ) : ℂ), Complex.exp (Complex.I * (φ : ℂ))⟫ : ℝ) : ℂ)) =
          g φ := fun φ => by
        dsimp [g]; congr 1
        rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
          Complex.exp_ofReal_mul_I]
        simp [Complex.mul_re, Complex.conj_ofReal, mul_comm Complex.I]
        ring
      simp_rw [hrw2] at h
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      have hbj : besselJ0 |2 * Real.pi * ρ * θ * k| = besselJ0 (2 * Real.pi * ρ * θ * k) := by
        rcases le_or_gt 0 (2 * Real.pi * ρ * θ * k) with hp | hn
        · rw [abs_of_nonneg hp]
        · rw [abs_of_neg hn, besselJ0_neg]
      rw [hbj] at h
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
      have hres := congrArg (fun z : ℂ => (2 * (Real.pi : ℂ)) * z) h
      rw [← mul_assoc, one_div, mul_inv_cancel₀ hpi, one_mul] at hres
      push_cast; exact hres
    have heq_r : ∀ ρ ∈ Set.Ioi (0 : ℝ),
        ∫ φ in Set.Ioo (-Real.pi) Real.pi,
          ((ρ * (𝓕 (bumpPsi ε hε) (ρ : ℂ)).re * besselJ0 (2 * Real.pi * r * ρ) : ℝ) : ℂ) *
            Complex.exp (↑(2 * Real.pi * ρ * θ * k * Real.cos φ) * Complex.I) =
        ((2 * Real.pi * (ρ * (𝓕 (bumpPsi ε hε) (ρ : ℂ)).re * besselJ0 (2 * Real.pi * r * ρ) *
          besselJ0 (2 * Real.pi * ρ * θ * k)) : ℝ) : ℂ) := by
      intro ρ _
      rw [integral_const_mul, hφ_ev ρ]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq_r, integral_complex_ofReal, integral_const_mul]
  rw [hinv_eq] at hpol
  have hreal : 2 * Real.pi * ∫ ρ in Set.Ioi (0 : ℝ),
      ρ * (𝓕 (bumpPsi ε hε) (ρ : ℂ)).re * besselJ0 (2 * Real.pi * r * ρ) *
        besselJ0 (2 * Real.pi * ρ * θ * k) =
      circleAvgPsi ε hε r ((θ * k : ℝ) : ℂ) := by
    exact_mod_cast hpol.symm
  -- Substitute t = 2 * π * k * ρ
  have hscale : 0 < 2 * Real.pi * k := by positivity
  have hsub_t := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => t * (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re *
      besselJ0 (r / k * t) * besselJ0 (t * θ)) 0 hscale
  simp only [mul_zero] at hsub_t
  have heq_t : ∫ ρ in Set.Ioi (0 : ℝ),
      (2 * Real.pi * k * ρ) * (𝓕 (bumpPsi ε hε) (((2 * Real.pi * k * ρ) / (2 * Real.pi * k) : ℝ) : ℂ)).re *
        besselJ0 (r / k * (2 * Real.pi * k * ρ)) * besselJ0 ((2 * Real.pi * k * ρ) * θ) =
      (2 * Real.pi * k) * ∫ ρ in Set.Ioi (0 : ℝ),
        ρ * (𝓕 (bumpPsi ε hε) (ρ : ℂ)).re * besselJ0 (2 * Real.pi * r * ρ) *
          besselJ0 (2 * Real.pi * ρ * θ * k) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
    have h1 : (2 * Real.pi * k * ρ) / (2 * Real.pi * k) = ρ := mul_div_cancel_left₀ ρ hscale.ne'
    have h2 : r / k * (2 * Real.pi * k * ρ) = 2 * Real.pi * r * ρ := by field_simp
    have h3 : (2 * Real.pi * k * ρ) * θ = 2 * Real.pi * ρ * θ * k := by ring
    rw [h1, h2, h3]; ring
  rw [heq_t, smul_eq_mul] at hsub_t
  have hsub2 : ∫ t in Set.Ioi (0 : ℝ),
      t * (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * k) : ℝ) : ℂ)).re *
        besselJ0 (r / k * t) * besselJ0 (t * θ) =
      (2 * Real.pi * k) ^ 2 * ∫ ρ in Set.Ioi (0 : ℝ),
        ρ * (𝓕 (bumpPsi ε hε) (ρ : ℂ)).re * besselJ0 (2 * Real.pi * r * ρ) *
          besselJ0 (2 * Real.pi * ρ * θ * k) := by
    have hne : (2 * Real.pi * k) ≠ 0 := hscale.ne'
    have htmp := congrArg (fun x => (2 * Real.pi * k) * x) hsub_t
    rw [← mul_assoc (2 * Real.pi * k) (2 * Real.pi * k)⁻¹, mul_inv_cancel₀ hne, one_mul] at htmp
    calc _ = (2 * Real.pi * k) * (2 * Real.pi * k * ∫ ρ in Set.Ioi (0 : ℝ),
            ρ * (𝓕 (bumpPsi ε hε) (ρ : ℂ)).re * besselJ0 (2 * Real.pi * r * ρ) *
              besselJ0 (2 * Real.pi * ρ * θ * k)) := htmp.symm
      _ = _ := by ring
  rw [hsub2]
  have := congrArg (fun x => 4 * Real.pi * k ^ 2 * x) hreal
  linarith

/-- Uniform Riemann sum approximation of `∑_{l=0}^{⌈2εk⌉} (2l+1) * circleAvgPsi ε (l/k) x` to `k^2 / π`
    for ALL `x ∈ ℂ` with `‖x‖ ≤ ε`! -/
lemma circleAvgPsi_sum_approx (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ (k : ℕ) in Filter.atTop, ∀ x : ℂ, ‖x‖ ≤ ε →
      |((∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1),
          (2 * (l : ℝ) + 1) * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) x) /
        ((k : ℝ) ^ 2 / Real.pi)) - 1| ≤ δ := by
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (bumpPsi ε hε z).re) :=
    Complex.reCLM.contDiff.comp ((bumpPsi ε hε).smooth ⊤)
  obtain ⟨C0, hC0_pos, hC0⟩ := (bumpPsi ε hε).decay 0 0
  obtain ⟨C1, hC1_pos, hC1⟩ := (bumpPsi ε hε).decay 0 1
  let B : ℝ := max C0 C1 + 1
  have hBpos : 0 < B := by positivity
  have hψ_bd : ∀ z : ℂ, |(bumpPsi ε hε z).re| ≤ B := fun z => by
    have h := hC0 z; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact (Complex.abs_re_le_norm _).trans (h.trans (by linarith [le_max_left C0 C1]))
  have hψ_lip : ∀ z w : ℂ, |(bumpPsi ε hε z).re - (bumpPsi ε hε w).re| ≤ B * ‖z - w‖ := fun z w => by
    have hfd : ∀ y : ℂ, ‖fderiv ℝ (fun t : ℂ => (bumpPsi ε hε t).re) y‖ ≤ B := fun y => by
      have h1 : fderiv ℝ (fun t : ℂ => (bumpPsi ε hε t).re) y =
          Complex.reCLM.comp (fderiv ℝ (bumpPsi ε hε : ℂ → ℂ) y) :=
        (Complex.reCLM.hasFDerivAt.comp y (((bumpPsi ε hε).smooth ⊤).differentiable (by simp) y).hasFDerivAt).fderiv
      rw [h1]
      have h2 := hC1 y; simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at h2
      have hre : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by
        simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm c
      calc ‖Complex.reCLM.comp (fderiv ℝ (bumpPsi ε hε : ℂ → ℂ) y)‖
          ≤ ‖Complex.reCLM‖ * ‖fderiv ℝ (bumpPsi ε hε : ℂ → ℂ) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * C1 := mul_le_mul hre h2 (norm_nonneg _) zero_le_one
        _ ≤ B := by linarith [le_max_right C0 C1]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
      (f := fun t : ℂ => (bumpPsi ε hε t).re) (C := B)
      (fun y _ => hψ_sm.differentiable (by simp) y)
      (fun y _ => hfd y) convex_univ (Set.mem_univ w) (Set.mem_univ z)
    simpa [Real.norm_eq_abs] using hmv
  have hca_bd : ∀ (r : ℝ) (x : ℂ), |circleAvgPsi ε hε r x| ≤ B := fun r x => by
    dsimp [circleAvgPsi]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 2 * Real.pi) (f := fun φ => (bumpPsi ε hε (x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re)
      (C := B) (fun φ _ => by change |_| ≤ B; exact hψ_bd _)
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbd
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 1 / (2 * Real.pi) * |∫ φ in (0 : ℝ)..(2 * Real.pi), (bumpPsi ε hε (x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re|
        ≤ 1 / (2 * Real.pi) * (B * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbd) (by positivity)
      _ = B := by field_simp
  have hca_lip : ∀ (r s : ℝ) (x : ℂ), |circleAvgPsi ε hε r x - circleAvgPsi ε hε s x| ≤ B * |r - s| := fun r s x => by
    dsimp [circleAvgPsi]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hc : ∀ t : ℝ, Continuous (fun φ : ℝ => (bumpPsi ε hε (x - (t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re) :=
      fun t => hψ_sm.continuous.comp (by fun_prop)
    rw [← intervalIntegral.integral_sub ((hc r).intervalIntegrable 0 (2 * Real.pi)) ((hc s).intervalIntegrable 0 (2 * Real.pi))]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun φ => (bumpPsi ε hε (x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re -
        (bumpPsi ε hε (x - (s : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re)
      (C := B * |r - s|) (fun φ _ => by
        change |_| ≤ B * |r - s|
        refine (hψ_lip _ _).trans_eq ?_
        have hsub : x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - (x - (s : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
            ((s - r : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by push_cast; ring
        rw [hsub, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm])
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbd
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 1 / (2 * Real.pi) * |∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((bumpPsi ε hε (x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re -
              (bumpPsi ε hε (x - (s : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re)|
        ≤ 1 / (2 * Real.pi) * (B * |r - s| * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbd) (by positivity)
      _ = B * |r - s| := by field_simp
  have hca_cont : ∀ x : ℂ, Continuous (fun r : ℝ => circleAvgPsi ε hε r x) := fun x =>
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B) fun r s => by
      simpa [Real.dist_eq, Real.coe_toNNReal B hBpos.le] using hca_lip r s x).continuous
  let Ctot : ℝ := 2 * Real.pi * ((2 * ε + 1) * (1 + 2 * ε + 2 + 1) * B)
  filter_upwards [Filter.eventually_ge_atTop (max 2 (Nat.ceil (Ctot / δ) + 1))] with k hk x hx
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_big : Ctot / δ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Ctot / δ) ≤ k))
  let φx : ℝ → ℝ := fun r => circleAvgPsi ε hε r x
  have hφx_zero : ∀ r ≥ 2 * ε, φx r = 0 := fun r hr => by
    dsimp [φx, circleAvgPsi]
    have hz : ∀ φ : ℝ, (bumpPsi ε hε (x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re = 0 := fun φ => by
      have hge : ε ≤ ‖x - (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ := by
        have h1 := norm_sub_norm_le ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) x
        rw [norm_sub_rev, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
        linarith
      simp [bumpPsi_zero_of_le ε hε hge]
    simp [hz]
  have hφx_int : ∫ r in Set.Ioi (0 : ℝ), r * φx r = 1 / (2 * Real.pi) := by
    have hcs : HasCompactSupport (fun z : ℂ => φx ‖z‖) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (2 * ε)) fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra h; push Not at h
        exact hz (hφx_zero ‖z‖ h.le)
    have hi : Integrable (fun z : ℂ => φx ‖z‖) :=
      ((hca_cont x).comp continuous_norm).integrable_of_hasCompactSupport hcs
    have hpol := integral_radial_eq_polar hi
    -- Evaluate ∫_ℂ φx(‖z‖) dz = 1 via Fubini and translation invariance!
    have htot1 : ∫ z : ℂ, φx ‖z‖ = 1 := by
      have hrew : ∀ z : ℂ, φx ‖z‖ = circleAvgPsi ε hε ‖z‖ x := fun _ => rfl
      have heq_f : ∀ z : ℂ, φx ‖z‖ = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (bumpPsi ε hε (x - z * Complex.exp (Complex.I * (θ : ℂ)))).re := fun z => by
        dsimp [φx, circleAvgPsi]
        have heq_arg : ∀ θ : ℝ,
            (bumpPsi ε hε (x - (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re =
            (bumpPsi ε hε (x - z * Complex.exp (Complex.I * ((θ - Complex.arg z : ℝ) : ℂ)))).re := fun θ => by
          by_cases hz : z = 0
          · subst hz; simp
          · refine congrArg (fun w : ℂ => (bumpPsi ε hε (x - w)).re) ?_
            have hz_eq : (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
              have h1 := Complex.norm_mul_exp_arg_mul_I z
              rw [mul_comm Complex.I]; exact h1
            calc (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
                = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ) + Complex.I * ((θ - Complex.arg z : ℝ) : ℂ)) := by
                    congr 2; push_cast; ring
              _ = ((‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ))) * Complex.exp (Complex.I * ((θ - Complex.arg z : ℝ) : ℂ)) := by
                    rw [Complex.exp_add, mul_assoc]
              _ = z * Complex.exp (Complex.I * ((θ - Complex.arg z : ℝ) : ℂ)) := by rw [hz_eq]
        have hper : Function.Periodic
            (fun ψ : ℝ => (bumpPsi ε hε (x - z * Complex.exp (Complex.I * (ψ : ℂ)))).re) (2 * Real.pi) := fun ψ => by
          have : Complex.exp (Complex.I * ((ψ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (ψ : ℂ)) := by
            rw [show Complex.I * ((ψ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (ψ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
              Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          dsimp only; rw [this]
        have hsh : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (bumpPsi ε hε (x - z * Complex.exp (Complex.I * ((θ - Complex.arg z : ℝ) : ℂ)))).re =
            ∫ ψ in (0 : ℝ)..(2 * Real.pi),
              (bumpPsi ε hε (x - z * Complex.exp (Complex.I * (ψ : ℂ)))).re := by
          rw [intervalIntegral.integral_comp_sub_right
            (fun ψ => (bumpPsi ε hε (x - z * Complex.exp (Complex.I * (ψ : ℂ)))).re) (Complex.arg z),
            zero_sub, show 2 * Real.pi - Complex.arg z = -Complex.arg z + 2 * Real.pi by ring]
          simpa using hper.intervalIntegral_add_eq (-Complex.arg z) 0
        rw [intervalIntegral.integral_congr (fun θ _ => heq_arg θ), hsh]
      simp_rw [heq_f]
      rw [integral_const_mul]
      have hprod_i : Integrable (Function.uncurry fun (θ : ℝ) (z : ℂ) =>
          (bumpPsi ε hε (x - z * Complex.exp (Complex.I * (θ : ℂ)))).re)
          ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod volume) := by
        have hdom_f : Integrable (fun p : ℝ × ℂ =>
            (1 : ℝ) * Set.indicator (Metric.closedBall (0 : ℂ) (2 * ε)) (fun _ => B) p.2)
            ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod volume) :=
          (integrable_const (1 : ℝ)).mul_prod
            ((integrableOn_const (C := B) (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall)
        refine hdom_f.mono' (hψ_sm.continuous.comp (by fun_prop : Continuous _)).aestronglyMeasurable ?_
        exact ae_of_all _ fun p => by
          dsimp [Function.uncurry]
          rw [one_mul]
          by_cases hmem : p.2 ∈ Metric.closedBall (0 : ℂ) (2 * ε)
          · rw [Set.indicator_of_mem hmem]; exact hψ_bd _
          · rw [Set.indicator_of_notMem hmem]
            rw [Metric.mem_closedBall, dist_zero_right] at hmem; push Not at hmem
            have hge : ε ≤ ‖x - p.2 * Complex.exp (Complex.I * (p.1 : ℂ))‖ := by
              have := norm_sub_norm_le (p.2 * Complex.exp (Complex.I * (p.1 : ℂ))) x
              rw [norm_sub_rev, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one] at this; linarith
            simp [bumpPsi_zero_of_le ε hε hge]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      rw [← MeasureTheory.integral_integral_swap hprod_i]
      have hinner : ∀ θ : ℝ,
          ∫ z : ℂ, (bumpPsi ε hε (x - z * Complex.exp (Complex.I * (θ : ℂ)))).re = 1 := fun θ => by
        let u := Complex.exp (Complex.I * (θ : ℂ))
        have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
        calc ∫ z : ℂ, (bumpPsi ε hε (x - z * u)).re
            = ∫ z : ℂ, (bumpPsi ε hε (x - u * z)).re := integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [mul_comm z u])
          _ = ∫ w : ℂ, (bumpPsi ε hε (x - w)).re := integral_comp_rot_eq u hu (fun w : ℂ => (bumpPsi ε hε (x - w)).re)
          _ = ∫ w : ℂ, (bumpPsi ε hε w).re := integral_sub_left_eq_self (fun w : ℂ => (bumpPsi ε hε w).re) volume x
          _ = 1 := integral_bumpPsi_re_eq_one ε hε
      simp_rw [hinner]
      have hIoc : ∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
        simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      rw [hIoc, one_div, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    rw [htot1] at hpol
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2pi (by rw [← hpol]; field_simp)
  set L : ℕ := Nat.ceil (2 * ε * (k : ℝ))
  have hL_ge : 2 * ε ≤ (L : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hkpos]; exact Nat.le_ceil _
  have hL_frac : ((L + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 2 * ε + 1 := by
    rw [div_le_iff₀ hkpos]
    have hceil : (L : ℝ) < 2 * ε * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast; nlinarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]
  have hint_L : ∫ s in (0 : ℝ)..(((L + 1 : ℕ) : ℝ) / (k : ℝ)), s * φx s = 1 / (2 * Real.pi) := by
    have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 (((L + 1 : ℕ) : ℝ) / (k : ℝ)) ∪
        Set.Ioi (((L + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
      · intro hs; by_cases h' : s ≤ ((L + 1 : ℕ) : ℝ) / (k : ℝ); exact Or.inl ⟨hs, h'⟩; exact Or.inr (lt_of_not_ge h')
      · rintro (⟨hs, _⟩ | hs); exact hs; linarith [show (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) / (k : ℝ) by positivity]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (((L + 1 : ℕ) : ℝ) / (k : ℝ)))
        (Set.Ioi (((L + 1 : ℕ) : ℝ) / (k : ℝ))) := Set.disjoint_left.2 fun s h1 h2 => not_lt.2 h1.2 h2.out
    have hi1 : IntegrableOn (fun s => s * φx s) (Set.Ioc 0 (((L + 1 : ℕ) : ℝ) / (k : ℝ))) :=
      ((continuous_id.mul (hca_cont x)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s => s * φx s) (Set.Ioi (((L + 1 : ℕ) : ℝ) / (k : ℝ))) :=
      (integrableOn_zero (s := Set.Ioi (((L + 1 : ℕ) : ℝ) / (k : ℝ)))).congr_fun
        (fun s hs => by simp [hφx_zero s (by linarith [hs.out, hL_ge, show (L : ℝ) / (k : ℝ) ≤ ((L + 1 : ℕ) : ℝ) / (k : ℝ) by gcongr; norm_num])])
        measurableSet_Ioi
    rw [hun, setIntegral_union hdisj measurableSet_Ioi hi1 hi2] at hφx_int
    have hzero_tail : ∫ s in Set.Ioi (((L + 1 : ℕ) : ℝ) / (k : ℝ)), s * φx s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        simp [hφx_zero s (by linarith [hs.out, hL_ge, show (L : ℝ) / (k : ℝ) ≤ ((L + 1 : ℕ) : ℝ) / (k : ℝ) by gcongr; norm_num])]
    rw [hzero_tail, add_zero, ← intervalIntegral.integral_of_le (by positivity)] at hφx_int
    exact hφx_int
  have hsum_int : ∫ s in (0 : ℝ)..(((L + 1 : ℕ) : ℝ) / (k : ℝ)), s * φx s =
      ∑ l ∈ Finset.range (L + 1), ∫ s in ((l : ℝ) / (k : ℝ))..(((l + 1 : ℕ) : ℝ) / (k : ℝ)), s * φx s := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun l : ℕ => (l : ℝ) / (k : ℝ)) (f := fun s => s * φx s) (n := L + 1)
      (fun l _ => (continuous_id.mul (hca_cont x)).intervalIntegrable (μ := volume) _ _)
    simpa using this.symm
  have hterm : ∀ l ∈ Finset.range (L + 1),
      |((2 * (l : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) * φx ((l : ℝ) / (k : ℝ)) -
        ∫ s in ((l : ℝ) / (k : ℝ))..(((l + 1 : ℕ) : ℝ) / (k : ℝ)), s * φx s| ≤
      ((1 + 2 * ε + 2) * B + B / 2) / (k : ℝ) ^ 2 := by
    intro l hl
    have hl_le : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hlen : ((l + 1 : ℕ) : ℝ) / (k : ℝ) - (l : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by push_cast; ring
    have hpt1 : |(1 / (k : ℝ)) * (((l : ℝ) / (k : ℝ)) * φx ((l : ℝ) / (k : ℝ))) -
        ∫ s in ((l : ℝ) / (k : ℝ))..(((l + 1 : ℕ) : ℝ) / (k : ℝ)), s * φx s| ≤
        (1 + 2 * ε + 2) * B / (k : ℝ) ^ 2 := by
      have hc : ∫ _ in ((l : ℝ) / (k : ℝ))..(((l + 1 : ℕ) : ℝ) / (k : ℝ)),
          ((l : ℝ) / (k : ℝ)) * φx ((l : ℝ) / (k : ℝ)) =
          (1 / (k : ℝ)) * (((l : ℝ) / (k : ℝ)) * φx ((l : ℝ) / (k : ℝ))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      rw [← hc, ← intervalIntegral.integral_sub (μ := volume)
        (f := fun _ : ℝ => ((l : ℝ) / (k : ℝ)) * φx ((l : ℝ) / (k : ℝ)))
        (g := fun s : ℝ => s * φx s)
        intervalIntegrable_const
        ((continuous_id.mul (hca_cont x)).intervalIntegrable _ _)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (l : ℝ) / (k : ℝ)) (b := ((l + 1 : ℕ) : ℝ) / (k : ℝ))
        (C := (1 + 2 * ε + 2) * B / (k : ℝ)) (fun s hs => by
          rw [Set.uIoc_of_le (by gcongr; norm_num : (l : ℝ) / k ≤ ((l + 1 : ℕ) : ℝ) / k)] at hs
          have hs_ub : s ≤ 2 * ε + 2 := hs.2.trans ((by gcongr :
            ((l + 1 : ℕ) : ℝ) / k ≤ ((L + 1 : ℕ) : ℝ) / k).trans (by linarith [hL_frac]))
          have hdist : |(l : ℝ) / (k : ℝ) - s| ≤ 1 / (k : ℝ) := by
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hlen]
          rw [Real.norm_eq_abs]
          have hsp : |((l : ℝ) / k) * φx ((l : ℝ) / k) - s * φx s| ≤
              |(l : ℝ) / k - s| * |φx ((l : ℝ) / k)| + |s| * |φx ((l : ℝ) / k) - φx s| := by
            rw [show ((l : ℝ) / k) * φx ((l : ℝ) / k) - s * φx s =
              ((l : ℝ) / k - s) * φx ((l : ℝ) / k) + s * (φx ((l : ℝ) / k) - φx s) by ring]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          have hs0 : 0 ≤ s := le_trans (by positivity) hs.1.le
          calc |(l : ℝ) / k * φx ((l : ℝ) / k) - s * φx s|
              ≤ |(l : ℝ) / k - s| * |φx ((l : ℝ) / k)| + |s| * |φx ((l : ℝ) / k) - φx s| := hsp
            _ ≤ (1 / (k : ℝ)) * B + (2 * ε + 2) * (B * (1 / (k : ℝ))) := by
                have h1' : |(l : ℝ) / k - s| * |φx ((l : ℝ) / k)| ≤ (1 / (k : ℝ)) * B :=
                  mul_le_mul hdist (hca_bd _ x) (abs_nonneg _) (by positivity)
                have h2' : |s| * |φx ((l : ℝ) / k) - φx s| ≤ (2 * ε + 2) * (B * (1 / (k : ℝ))) :=
                  mul_le_mul (by rwa [abs_of_nonneg hs0] : |s| ≤ 2 * ε + 2)
                    ((hca_lip _ _ x).trans (mul_le_mul_of_nonneg_left hdist hBpos.le)) (abs_nonneg _) (by positivity)
                linarith
            _ = (1 + 2 * ε + 2) * B / (k : ℝ) := by field_simp; ring)
      rw [hlen, abs_of_pos (by positivity : (0 : ℝ) < 1 / (k : ℝ))] at hbd
      have hbd' : |∫ s in ((l : ℝ) / (k : ℝ))..(((l + 1 : ℕ) : ℝ) / (k : ℝ)),
          (((l : ℝ) / (k : ℝ)) * φx ((l : ℝ) / (k : ℝ)) - s * φx s)| ≤
          (1 + 2 * ε + 2) * B / (k : ℝ) * (1 / (k : ℝ)) := by simpa [Real.norm_eq_abs] using hbd
      linarith [show (1 + 2 * ε + 2) * B / (k : ℝ) * (1 / (k : ℝ)) = (1 + 2 * ε + 2) * B / (k : ℝ) ^ 2 by ring]
    have hpt2 : |((2 * (l : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) * φx ((l : ℝ) / (k : ℝ)) -
        (1 / (k : ℝ)) * (((l : ℝ) / (k : ℝ)) * φx ((l : ℝ) / (k : ℝ)))| ≤ (B / 2) / (k : ℝ) ^ 2 := by
      have heq : ((2 * (l : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) * φx ((l : ℝ) / (k : ℝ)) -
          (1 / (k : ℝ)) * (((l : ℝ) / (k : ℝ)) * φx ((l : ℝ) / (k : ℝ))) =
          φx ((l : ℝ) / (k : ℝ)) / (2 * (k : ℝ) ^ 2) := by field_simp; ring
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) ^ 2)]
      exact (div_le_div_of_nonneg_right (hca_bd _ x) (by positivity)).trans_eq (by ring)
    have htri := abs_sub_le (((2 * (l : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) * φx ((l : ℝ) / (k : ℝ)))
      ((1 / (k : ℝ)) * (((l : ℝ) / (k : ℝ)) * φx ((l : ℝ) / (k : ℝ))))
      (∫ s in ((l : ℝ) / (k : ℝ))..(((l + 1 : ℕ) : ℝ) / (k : ℝ)), s * φx s)
    have hsum_eq : (1 + 2 * ε + 2) * B / (k : ℝ) ^ 2 + B / 2 / (k : ℝ) ^ 2 =
        ((1 + 2 * ε + 2) * B + B / 2) / (k : ℝ) ^ 2 := by ring
    linarith
  have hsum_err : |(∑ l ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) * φx ((l : ℝ) / (k : ℝ))) - 1 / (2 * Real.pi)| ≤
      ((L + 1 : ℕ) : ℝ) * (((1 + 2 * ε + 2) * B + B / 2) / (k : ℝ) ^ 2) := by
    rw [← hint_L, hsum_int, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (by simp))
  have hLHS_eq : ((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * φx ((l : ℝ) / (k : ℝ))) /
        ((k : ℝ) ^ 2 / Real.pi)) - 1 =
      (2 * Real.pi) * ((∑ l ∈ Finset.range (L + 1),
        ((2 * (l : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) * φx ((l : ℝ) / (k : ℝ))) - 1 / (2 * Real.pi)) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hrew : (∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * φx ((l : ℝ) / (k : ℝ))) =
        (2 * (k : ℝ) ^ 2) * ∑ l ∈ Finset.range (L + 1),
          ((2 * (l : ℝ) + 1) / (2 * (k : ℝ) ^ 2)) * φx ((l : ℝ) / (k : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by field_simp
    rw [hrew]; field_simp
  change |((∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) * φx ((l : ℝ) / (k : ℝ))) /
    ((k : ℝ) ^ 2 / Real.pi)) - 1| ≤ δ
  rw [hLHS_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hbound1 : (2 * Real.pi) * (((L + 1 : ℕ) : ℝ) * (((1 + 2 * ε + 2) * B + B / 2) / (k : ℝ) ^ 2)) ≤
      Ctot / (k : ℝ) := by
    have hr : ((L + 1 : ℕ) : ℝ) * (((1 + 2 * ε + 2) * B + B / 2) / (k : ℝ) ^ 2) =
        (((L + 1 : ℕ) : ℝ) / (k : ℝ)) * ((1 + 2 * ε + 2) * B + B / 2) / (k : ℝ) := by field_simp
    rw [hr]
    calc 2 * Real.pi * (((L + 1 : ℕ) : ℝ) / (k : ℝ) * ((1 + 2 * ε + 2) * B + B / 2) / (k : ℝ))
        ≤ 2 * Real.pi * ((2 * ε + 1) * ((1 + 2 * ε + 2 + 1) * B) / (k : ℝ)) := by gcongr; linarith
      _ = Ctot / (k : ℝ) := by dsimp [Ctot]; field_simp
  have hfinal : Ctot / (k : ℝ) ≤ δ := by
    rw [div_le_iff₀ hkpos]; linarith [(div_le_iff₀ hδ).1 hk_big]
  exact (mul_le_mul_of_nonneg_left hsum_err (by positivity)).trans (hbound1.trans hfinal)

/-- Riemann sum approximation of `∑_{l=0}^{⌈εk⌉} (2l+1) * ψ_ε(l/k)` to `k^2 / π`! -/
lemma bumpPsi_radial_sum_approx (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ (k : ℕ) in Filter.atTop,
      |((∑ l ∈ Finset.range (Nat.ceil (ε * (k : ℝ)) + 1),
          (2 * (l : ℝ) + 1) * (bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ)).re) /
        ((k : ℝ) ^ 2 / Real.pi)) - 1| ≤ δ := by
  filter_upwards [circleAvgPsi_sum_approx ε hε δ hδ, Filter.eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have h0 := hk 0 (by simpa using hε.le)
  have heq : ∑ l ∈ Finset.range (Nat.ceil (ε * (k : ℝ)) + 1),
        (2 * (l : ℝ) + 1) * (bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ)).re =
      ∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1),
        (2 * (l : ℝ) + 1) * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) 0 := by
    simp_rw [circleAvgPsi_zero_at_origin]
    refine Finset.sum_subset (Finset.range_mono (by
      have := Nat.ceil_mono (by nlinarith [Nat.cast_nonneg (α := ℝ) k] : ε * (k : ℝ) ≤ 2 * ε * (k : ℝ)); omega)) ?_
    intro l _ hl
    have hgt : Nat.ceil (ε * (k : ℝ)) < l := by simp only [Finset.mem_range, not_lt] at hl; omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hge : ε ≤ (l : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]; exact (Nat.le_ceil _).trans (by exact_mod_cast hgt.le)
    have hnm : ε ≤ ‖(((l : ℝ) / (k : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hge
    rw [bumpPsi_zero_of_le ε hε hnm]; simp
  rw [heq]; exact h0

end GeoDCP
