import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.MI2CollarGauge
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MQ3EnergyMain

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-! # Module 3b: Unified Collar Filling (`regRet` 3-Layer Interpolator) and Lattice Shift

Provides:
1. `exists_good_lattice_shift_collar`: simultaneous shift `v : ℂ` bounding the periodic
   vortex lattice energy on `closedBall 0 r₅`, circle `sphere 0 r₅`, and `1/Q` outer strip
   `{w | r₅ < ‖w‖ ∧ ‖w‖ ≤ r₅ + 1/Q}`.
2. `collarP σ P t Q δ α`: unified smooth 3-layer `regRet` collar interpolator for both
   outer collars (`σ = 1`, matching `P` on `‖w‖ ≥ t` and `1` on `‖w‖ ≤ t - 2/Q - δ`) and
   inner collars (`σ = -1`, matching `P` on `‖w‖ ≤ t` and `1` on `‖w‖ ≥ t + 2/Q + δ`).
3. `collarP_energy_bound`: existence of `α ∈ closedBall 0 (1/4)` giving the sharp collar
   energy bound `C_col * ((log Q / Q + δ * log Q) * M + (t / δ) * log Q + t * log Q)`.
-/

private lemma polar_symm_cont_c : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
  have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
      fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
    funext fun p => Complex.polarCoord_symm_apply p
  rw [heq]; fun_prop

private lemma cont_polar_int_c {h : ℂ → ℝ} (hh : Continuous h) :
    Continuous (fun ρ : ℝ => ∫ θ in (-Real.pi)..Real.pi, h (Complex.polarCoord.symm (ρ, θ))) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ρ θ => h (Complex.polarCoord.symm (ρ, θ)))
    (hh.comp polar_symm_cont_c) (-Real.pi) Real.pi

private lemma mix_norm_le_one_c {s : ℝ} {z₁ z₂ : ℂ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (h1 : ‖z₁‖ ≤ 1) (h2 : ‖z₂‖ ≤ 1) :
    ‖(s : ℂ) * z₁ + ((1 - s : ℝ) : ℂ) * z₂‖ ≤ 1 := by
  calc _ ≤ ‖(s : ℂ) * z₁‖ + ‖((1 - s : ℝ) : ℂ) * z₂‖ := norm_add_le _ _
    _ = s * ‖z₁‖ + (1 - s) * ‖z₂‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1,
            Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    _ ≤ s * 1 + (1 - s) * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 hs.1)
        (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs.2))
    _ = 1 := by ring

private lemma one_sub_norm_sq_diff_c {z₁ z₂ : ℂ} (h1 : ‖z₁‖ ≤ 1) (h2 : ‖z₂‖ ≤ 1) :
    (1 - ‖z₁‖ ^ 2) ^ 2 ≤ 8 * ‖z₁ - z₂‖ ^ 2 + 2 * (1 - ‖z₂‖ ^ 2) ^ 2 := by
  have hd : ‖z₂‖ - ‖z₁‖ ≤ ‖z₁ - z₂‖ := by
    have := norm_sub_norm_le z₂ z₁; rwa [norm_sub_rev] at this
  have hle : 1 - ‖z₁‖ ^ 2 ≤ 2 * ‖z₁ - z₂‖ + (1 - ‖z₂‖ ^ 2) := by
    have hnn : 0 ≤ ‖z₁‖ + ‖z₂‖ := by positivity
    have hsum : ‖z₁‖ + ‖z₂‖ ≤ 2 := by linarith only [h1, h2]
    have : (‖z₂‖ ^ 2 - ‖z₁‖ ^ 2) = (‖z₂‖ - ‖z₁‖) * (‖z₁‖ + ‖z₂‖) := by ring
    nlinarith only [hd, hnn, hsum, this, norm_nonneg (z₁ - z₂)]
  have hnn : 0 ≤ 1 - ‖z₁‖ ^ 2 := by nlinarith only [h1, norm_nonneg z₁]
  have hsq := pow_le_pow_left₀ hnn hle 2
  nlinarith only [hsq, sq_nonneg (2 * ‖z₁ - z₂‖ - (1 - ‖z₂‖ ^ 2))]

private lemma hasDerivAt_cdx_c {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (cdx f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + (t : ℂ)) 0 :=
    (differentiableAt_const z).add Complex.ofRealCLM.differentiableAt
  exact ((by simpa using hf : DifferentiableAt ℝ f (z + ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin).hasDerivAt

private lemma hasDerivAt_cdy_c {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (cdy f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
    (differentiableAt_const z).add
      ((differentiableAt_const Complex.I).mul Complex.ofRealCLM.differentiableAt)
  exact ((by simpa using hf : DifferentiableAt ℝ f (z + Complex.I * ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin).hasDerivAt

private lemma hasDerivAt_dx_c {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + (t : ℂ)) 0 :=
    (differentiableAt_const z).add Complex.ofRealCLM.differentiableAt
  exact ((by simpa using hf : DifferentiableAt ℝ f (z + ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin).hasDerivAt

private lemma hasDerivAt_dy_c {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
    (differentiableAt_const z).add
      ((differentiableAt_const Complex.I).mul Complex.ofRealCLM.differentiableAt)
  exact ((by simpa using hf : DifferentiableAt ℝ f (z + Complex.I * ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin).hasDerivAt

private lemma mix_grad_sq_le_c {s : ℂ → ℝ} {f g : ℂ → ℂ} (hs : ContDiff ℝ smTop s)
    (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) {w : ℂ} (hs_m : s w ∈ Set.Icc (0 : ℝ) 1) :
    let h : ℂ → ℂ := fun z => (s z : ℂ) * f z + ((1 - s z : ℝ) : ℂ) * g z
    ‖cdx h w‖ ^ 2 + ‖cdy h w‖ ^ 2 ≤
      4 * (‖cdx f w‖ ^ 2 + ‖cdy f w‖ ^ 2) + 4 * (‖cdx g w‖ ^ 2 + ‖cdy g w‖ ^ 2) +
      4 * (dx s w ^ 2 + dy s w ^ 2) * ‖f w - g w‖ ^ 2 := by
  intro h
  have hdx_h : cdx h w = (dx s w : ℂ) * (f w - g w) + (s w : ℂ) * cdx f w + ((1 - s w : ℝ) : ℂ) * cdx g w := by
    have hsx := (hasDerivAt_dx_c (hs.differentiable smTop_ne_zero w)).ofReal_comp
    have h1sx := ((hasDerivAt_dx_c (hs.differentiable smTop_ne_zero w)).const_sub (1 : ℝ)).ofReal_comp
    have hfx := hasDerivAt_cdx_c (hf.differentiable smTop_ne_zero w)
    have hgx := hasDerivAt_cdx_c (hg.differentiable smTop_ne_zero w)
    have hd := ((hsx.mul hfx).add (h1sx.mul hgx)).deriv
    change cdx h w = _ at hd
    rw [hd]; simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_neg]; push_cast; ring
  have hdy_h : cdy h w = (dy s w : ℂ) * (f w - g w) + (s w : ℂ) * cdy f w + ((1 - s w : ℝ) : ℂ) * cdy g w := by
    have hsy := (hasDerivAt_dy_c (hs.differentiable smTop_ne_zero w)).ofReal_comp
    have h1sy := ((hasDerivAt_dy_c (hs.differentiable smTop_ne_zero w)).const_sub (1 : ℝ)).ofReal_comp
    have hfy := hasDerivAt_cdy_c (hf.differentiable smTop_ne_zero w)
    have hgy := hasDerivAt_cdy_c (hg.differentiable smTop_ne_zero w)
    have hd := ((hsy.mul hfy).add (h1sy.mul hgy)).deriv
    change cdy h w = _ at hd
    rw [hd]; simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_neg]; push_cast; ring
  have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 := fun a b c => by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hx_bd : ‖cdx h w‖ ^ 2 ≤ 4 * dx s w ^ 2 * ‖f w - g w‖ ^ 2 + 4 * ‖cdx f w‖ ^ 2 + 4 * ‖cdx g w‖ ^ 2 := by
    have hle : ‖cdx h w‖ ≤ |dx s w| * ‖f w - g w‖ + ‖cdx f w‖ + ‖cdx g w‖ := by
      rw [hdx_h]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg hs_m.1, Real.norm_of_nonneg (sub_nonneg.mpr hs_m.2)]
      exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hs_m.2))
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hs_m.1]))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h3 := h3sq (|dx s w| * ‖f w - g w‖) ‖cdx f w‖ ‖cdx g w‖
    rw [mul_pow, sq_abs] at h3
    linarith only [hsq, h3]
  have hy_bd : ‖cdy h w‖ ^ 2 ≤ 4 * dy s w ^ 2 * ‖f w - g w‖ ^ 2 + 4 * ‖cdy f w‖ ^ 2 + 4 * ‖cdy g w‖ ^ 2 := by
    have hle : ‖cdy h w‖ ≤ |dy s w| * ‖f w - g w‖ + ‖cdy f w‖ + ‖cdy g w‖ := by
      rw [hdy_h]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg hs_m.1, Real.norm_of_nonneg (sub_nonneg.mpr hs_m.2)]
      exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hs_m.2))
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hs_m.1]))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h3 := h3sq (|dy s w| * ‖f w - g w‖) ‖cdy f w‖ ‖cdy g w‖
    rw [mul_pow, sq_abs] at h3
    linarith only [hsq, h3]
  linarith only [hx_bd, hy_bd]

private lemma smNorm_ramp_grad_sq_le {C_r c b : ℝ} (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    {w : ℂ} (hw : 3 / 8 < ‖w‖) :
    let g : ℂ → ℝ := fun z => ramp (c * (smNorm' z - b))
    dx g w ^ 2 + dy g w ^ 2 ≤ C_r ^ 2 * c ^ 2 := by
  intro g
  have hwn : 0 < ‖w‖ := by linarith only [hw]
  have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hopen : ∀ᶠ z in 𝓝 w, 3 / 8 < ‖z‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hw
  have hev_sn : smNorm' =ᶠ[𝓝 w] fun z => Real.sqrt (z.re ^ 2 + z.im ^ 2) :=
    hopen.mono fun z hz => by
      dsimp only
      rw [smNorm'_eq_norm hz.le, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  have hdx_sn : dx smNorm' w = w.re / ‖w‖ := by
    have h1 : HasDerivAt (fun t : ℝ => (w.re + t) ^ 2 + w.im ^ 2) (2 * w.re) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add w.re).pow 2).add_const (w.im ^ 2)).congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2)) (w.re / ‖w‖) 0 :=
      (h1.sqrt (by simpa [hns] using (pow_pos hwn 2).ne')).congr_deriv (by simp [hns, Real.sqrt_sq hwn.le]; field_simp [hwn.ne'])
    have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have hevx : (fun t : ℝ => smNorm' (w + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2) :=
      (htx.eventually hev_sn).mono fun t ht => by simpa using ht
    exact hevx.deriv_eq.trans h2.deriv
  have hdy_sn : dy smNorm' w = w.im / ‖w‖ := by
    have h1 : HasDerivAt (fun t : ℝ => w.re ^ 2 + (w.im + t) ^ 2) (2 * w.im) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add w.im).pow 2).const_add (w.re ^ 2)).congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2)) (w.im / ‖w‖) 0 :=
      (h1.sqrt (by simpa [hns] using (pow_pos hwn 2).ne')).congr_deriv (by simp [hns, Real.sqrt_sq hwn.le]; field_simp [hwn.ne'])
    have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    have hevy : (fun t : ℝ => smNorm' (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t => Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2) :=
      (hty.eventually hev_sn).mono fun t ht => by simpa using ht
    exact hevy.deriv_eq.trans h2.deriv
  have hdx_g : dx g w = deriv ramp (c * (smNorm' w - b)) * (c * dx smNorm' w) := by
    have hd1 := hasDerivAt_dx_c (contDiff_smNorm'.differentiable smTop_ne_zero w)
    have hlin := (hd1.sub_const b).const_mul c
    have hd_r : HasDerivAt ramp (deriv ramp (c * (smNorm' w - b))) (c * (smNorm' (w + ((0 : ℝ) : ℂ)) - b)) := by
      simp only [Complex.ofReal_zero, add_zero]; exact (contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt
    exact (hd_r.comp (0 : ℝ) hlin).deriv
  have hdy_g : dy g w = deriv ramp (c * (smNorm' w - b)) * (c * dy smNorm' w) := by
    have hd1 := hasDerivAt_dy_c (contDiff_smNorm'.differentiable smTop_ne_zero w)
    have hlin := (hd1.sub_const b).const_mul c
    have hd_r : HasDerivAt ramp (deriv ramp (c * (smNorm' w - b))) (c * (smNorm' (w + Complex.I * ((0 : ℝ) : ℂ)) - b)) := by
      simp only [Complex.ofReal_zero, mul_zero, add_zero]; exact (contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt
    exact (hd_r.comp (0 : ℝ) hlin).deriv
  have hgrad1 : dx smNorm' w ^ 2 + dy smNorm' w ^ 2 = 1 := by
    rw [hdx_sn, hdy_sn, div_pow, div_pow, ← add_div, hns, div_self (pow_pos hwn 2).ne']
  have hdr : deriv ramp (c * (smNorm' w - b)) ^ 2 ≤ C_r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCr _) 2
  rw [hdx_g, hdy_g]
  calc (deriv ramp (c * (smNorm' w - b)) * (c * dx smNorm' w)) ^ 2 +
       (deriv ramp (c * (smNorm' w - b)) * (c * dy smNorm' w)) ^ 2
      = deriv ramp (c * (smNorm' w - b)) ^ 2 * c ^ 2 * (dx smNorm' w ^ 2 + dy smNorm' w ^ 2) := by ring
    _ = deriv ramp (c * (smNorm' w - b)) ^ 2 * c ^ 2 := by rw [hgrad1, mul_one]
    _ ≤ C_r ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hdr (sq_nonneg c)

private lemma proj_grad_polar_c {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P)
    {t ρ θ : ℝ} (ht : 0 < t) (hρ : 3 / 8 < ρ) :
    let w := Complex.polarCoord.symm (ρ, θ)
    ‖cdx (fun z => P (smProj t z)) w‖ ^ 2 + ‖cdy (fun z => P (smProj t z)) w‖ ^ 2 ≤
      (t / ρ) ^ 2 * (‖cdx P (Complex.polarCoord.symm (t, θ))‖ ^ 2 + ‖cdy P (Complex.polarCoord.symm (t, θ))‖ ^ 2) := by
  intro w
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hcd : ContDiff ℝ smTop (fun z => P (smProj t z)) := hP.comp (contDiff_smProj t)
  rw [show ‖cdx (fun z => P (smProj t z)) w‖ ^ 2 + ‖cdy (fun z => P (smProj t z)) w‖ ^ 2 =
      ‖deriv (fun s : ℝ => P (smProj t (Complex.polarCoord.symm (s, θ)))) ρ‖ ^ 2 +
      ρ⁻¹ ^ 2 * ‖deriv (fun ψ : ℝ => P (smProj t (Complex.polarCoord.symm (ρ, ψ)))) θ‖ ^ 2 from
      grad_sq_polar hcd hρ_pos]
  have hsm_pol : ∀ {s ψ : ℝ}, 3 / 8 < s → smProj t (Complex.polarCoord.symm (s, ψ)) = Complex.polarCoord.symm (t, ψ) :=
    fun {s ψ} hs => by
      have hs_pos : 0 < s := by linarith only [hs]
      have hns : ‖Complex.polarCoord.symm (s, ψ)‖ = s := by simp [Complex.polarCoord_symm_apply, abs_of_pos hs_pos]
      dsimp only [smProj]
      rw [smNorm'_eq_norm (by linarith only [hs, hns]), hns, Complex.real_smul, Complex.polarCoord_symm_apply,
          Complex.polarCoord_symm_apply, ← mul_assoc, Complex.ofReal_div,
          div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
  have hev_s : (fun s : ℝ => P (smProj t (Complex.polarCoord.symm (s, θ)))) =ᶠ[𝓝 ρ]
      fun _ => P (Complex.polarCoord.symm (t, θ)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hρ) fun s hs => congrArg P (hsm_pol hs)
  have hψ_eq : (fun ψ : ℝ => P (smProj t (Complex.polarCoord.symm (ρ, ψ)))) =
      fun ψ => P (Complex.polarCoord.symm (t, ψ)) := funext fun ψ => congrArg P (hsm_pol hρ)
  rw [hev_s.deriv_eq, deriv_const, norm_zero, zero_pow (by norm_num), zero_add, hψ_eq]
  have hgp := grad_sq_polar hP ht (θ := θ)
  dsimp only [cdx, cdy]; rw [hgp]
  have hfac : ρ⁻¹ ^ 2 = (t / ρ) ^ 2 * t⁻¹ ^ 2 := by field_simp [ht.ne', hρ_pos.ne']
  rw [hfac, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg ‖deriv (fun s : ℝ => P (Complex.polarCoord.symm (s, θ))) t‖]) (sq_nonneg _)

/-- Simultaneous good lattice shift `v : ℂ` bounding disk `B(0, r₅)`, boundary circle `S(0, r₅)`,
    and `1/Q` outer strip `{w | r₅ < ‖w‖ ∧ ‖w‖ ≤ r₅ + 1/Q}`! -/
lemma exists_good_lattice_shift_collar :
    ∃ C_lat : ℝ, 0 < C_lat ∧ ∀ {Q b r₅ : ℝ}, 4 ≤ Q → 1 / 2 ≤ b → b ≤ 2 → 1 / 2 ≤ r₅ →
      ∃ v : ℂ,
        (∫ w in Metric.closedBall (0 : ℂ) r₅, latDens Q b (w - v)) ≤ C_lat * Real.log Q * r₅ ^ 2 ∧
        (∫ θ in (-Real.pi)..Real.pi, latDens Q b (Complex.polarCoord.symm (r₅, θ) - v)) * r₅ ≤
          C_lat * Real.log Q * r₅ ∧
        (∫ w in {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ ≤ r₅ + 1 / Q}, latDens Q b (w - v)) ≤
          C_lat * Real.log Q * (r₅ / Q) := by
  obtain ⟨C_cell, hCcell_pos, hcell_bd⟩ := latDens_cell_integral_le
  refine ⟨16 * C_cell, by positivity, fun {Q b r₅} hQ hb1 hb2 hr₅ => ?_⟩
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hb_pos : 0 < b := by linarith only [hb1]
  have hr₅_pos : 0 < r₅ := by linarith only [hr₅]
  let s := Real.sqrt (2 * Real.pi / b)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * Real.pi / b := Real.sq_sqrt (by positivity)
  have hs_sq_ge : Real.pi ≤ s ^ 2 := by rw [hs_sq, le_div_iff₀ hb_pos]; nlinarith only [hb2, Real.pi_pos]
  let cell : Set ℂ := {v : ℂ | v.re ∈ Set.Icc (0 : ℝ) s ∧ v.im ∈ Set.Icc (0 : ℝ) s}
  have hcell_cpct : IsCompact cell := by
    have heq : cell = Complex.equivRealProdCLM.symm '' (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) := by
      ext z; constructor
      · intro hz; exact ⟨(z.re, z.im), hz, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact ⟨⟨hxy.1.1, hxy.1.2⟩, ⟨hxy.2.1, hxy.2.2⟩⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hcell_vol : (volume cell).toReal = s ^ 2 := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) = cell := by ext z; rfl
    have hv : volume cell = volume (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) := by
      rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    rw [hv, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs_pos.le]; ring
  let I_cell : ℝ := ∫ v in cell, latDens Q b v
  have hI_cell_le : I_cell ≤ C_cell * Real.log Q := hcell_bd hQ hb1 hb2
  have hI_cell_nn : 0 ≤ I_cell := setIntegral_nonneg hcell_cpct.measurableSet fun _ _ => latDens_nonneg _ _ _
  have hshift_eq : ∀ w : ℂ, ∫ v in cell, latDens Q b (w - v) = I_cell := fun w =>
    integral_periodic_cell_shift hs_pos (cont_latDens hQ_pos)
      (fun z => (latDens_period hQ_pos hb_pos z).1)
      (fun z => (latDens_period hQ_pos hb_pos z).2) w
  let S_col : Set ℂ := {w : ℂ | r₅ < ‖w‖ ∧ ‖w‖ ≤ r₅ + 1 / Q}
  have hS_meas : MeasurableSet S_col :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hS_sub : S_col ⊆ Metric.closedBall (0 : ℂ) (r₅ + 1 / Q) :=
    fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  have hS_vol : (volume S_col).toReal = Real.pi * ((r₅ + 1 / Q) ^ 2 - r₅ ^ 2) := by
    have hpol := mq3_polar_annulus hr₅_pos.le (by linarith only [show (0 : ℝ) < 1 / Q by positivity] : r₅ ≤ r₅ + 1 / Q) (f := fun _ => (1 : ℝ)) continuous_const
    have hl : ∫ _w in S_col, (1 : ℝ) = (volume S_col).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hr : ∫ ρ in r₅..(r₅ + 1 / Q), ρ * ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) =
        Real.pi * ((r₅ + 1 / Q) ^ 2 - r₅ ^ 2) := by
      simp_rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [show (fun ρ : ℝ => ρ * (Real.pi - -Real.pi)) = fun ρ => (2 * Real.pi) * ρ from funext fun ρ => by ring,
          intervalIntegral.integral_const_mul, integral_id]; ring
    rw [hl, hr] at hpol; exact hpol
  have hS_vol_le : (volume S_col).toReal ≤ 3 * Real.pi * (r₅ / Q) := by
    rw [hS_vol]
    have h1Q : 1 / Q ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
    have hsum : 2 * r₅ + 1 / Q ≤ 3 * r₅ := by linarith only [h1Q, hr₅]
    have hfac : (r₅ + 1 / Q) ^ 2 - r₅ ^ 2 = (1 / Q) * (2 * r₅ + 1 / Q) := by ring
    rw [hfac]
    calc Real.pi * ((1 / Q) * (2 * r₅ + 1 / Q))
        ≤ Real.pi * ((1 / Q) * (3 * r₅)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) Real.pi_pos.le
      _ = 3 * Real.pi * (r₅ / Q) := by ring
  let F1 : ℂ → ℝ := fun v => ∫ w in Metric.closedBall (0 : ℂ) r₅, latDens Q b (w - v)
  let F2 : ℂ → ℝ := fun v => (∫ θ in (-Real.pi)..Real.pi, latDens Q b (Complex.polarCoord.symm (r₅, θ) - v)) * r₅
  let F3 : ℂ → ℝ := fun v => ∫ w in S_col, latDens Q b (w - v)
  have hF1_int : ∫ v in cell, F1 v = Real.pi * r₅ ^ 2 * I_cell := by
    have hprod_i : Integrable (fun p : ℂ × ℂ => latDens Q b (p.2 - p.1))
        ((volume.restrict cell).prod (volume.restrict (Metric.closedBall (0 : ℂ) r₅))) := by
      rw [Measure.prod_restrict]
      exact ((cont_latDens hQ_pos).comp (continuous_snd.sub continuous_fst)).continuousOn.integrableOn_compact
        (hcell_cpct.prod (isCompact_closedBall 0 r₅))
    dsimp [F1]; rw [integral_integral_swap hprod_i]; simp_rw [hshift_eq]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr₅_pos.le, ENNReal.coe_toReal]
    change r₅ ^ 2 * Real.pi * I_cell = Real.pi * r₅ ^ 2 * I_cell; ring
  have hF2_int : ∫ v in cell, F2 v = 2 * Real.pi * r₅ * I_cell := by
    have hpol_c : Continuous (fun θ : ℝ => Complex.polarCoord.symm (r₅, θ)) :=
      polar_symm_cont_c.comp (continuous_const.prodMk continuous_id)
    have hprod_i : Integrable (fun p : ℂ × ℝ => latDens Q b (Complex.polarCoord.symm (r₅, p.2) - p.1))
        ((volume.restrict cell).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (((cont_latDens hQ_pos).comp ((hpol_c.comp continuous_snd).sub continuous_fst)).continuousOn.integrableOn_compact
        (hcell_cpct.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Subset.rfl Set.Ioc_subset_Icc_self)
    dsimp [F2]; rw [integral_mul_const]
    have hrew : (fun v : ℂ => ∫ θ in (-Real.pi)..Real.pi, latDens Q b (Complex.polarCoord.symm (r₅, θ) - v)) =
        fun v => ∫ θ in Set.Ioc (-Real.pi) Real.pi, latDens Q b (Complex.polarCoord.symm (r₅, θ) - v) :=
      funext fun _ => intervalIntegral.integral_of_le (by linarith only [Real.pi_pos])
    rw [hrew, integral_integral_swap hprod_i]; simp_rw [hshift_eq]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]; ring
  have hF3_int : ∫ v in cell, F3 v = (volume S_col).toReal * I_cell := by
    have hprod_i : Integrable (fun p : ℂ × ℂ => latDens Q b (p.2 - p.1))
        ((volume.restrict cell).prod (volume.restrict S_col)) := by
      rw [Measure.prod_restrict]
      exact (((cont_latDens hQ_pos).comp (continuous_snd.sub continuous_fst)).continuousOn.integrableOn_compact
        (hcell_cpct.prod (isCompact_closedBall 0 (r₅ + 1 / Q)))).mono_set (Set.prod_mono Set.Subset.rfl hS_sub)
    dsimp [F3]; rw [integral_integral_swap hprod_i]; simp_rw [hshift_eq]
    rw [setIntegral_const, smul_eq_mul, Measure.real]
  have hF1_c : Continuous F1 :=
    continuous_iff_continuousAt.mpr fun v₀ => by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) r₅).prod (isCompact_closedBall v₀ 1)).exists_bound_of_continuousOn
        ((cont_latDens hQ_pos).comp (continuous_fst.sub continuous_snd)).continuousOn
      exact continuousAt_of_dominated (μ := volume.restrict (Metric.closedBall (0 : ℂ) r₅)) (bound := fun _ => M)
        (Eventually.of_forall fun v => ((cont_latDens hQ_pos).comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds v₀ one_pos) fun v hv =>
          (ae_restrict_mem measurableSet_closedBall).mono fun w hw => hM (w, v) ⟨hw, Metric.ball_subset_closedBall hv⟩)
        (integrableOn_const measure_closedBall_lt_top.ne)
        (Eventually.of_forall fun w => ((cont_latDens hQ_pos).comp (continuous_const.sub continuous_id)).continuousAt)
  have hF2_c : Continuous F2 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v θ => latDens Q b (Complex.polarCoord.symm (r₅, θ) - v))
      ((cont_latDens hQ_pos).comp ((polar_symm_cont_c.comp (continuous_const.prodMk continuous_snd)).sub continuous_fst))
      (-Real.pi) Real.pi).mul continuous_const
  have hF3_c : Continuous F3 :=
    continuous_iff_continuousAt.mpr fun v₀ => by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) (r₅ + 1 / Q)).prod (isCompact_closedBall v₀ 1)).exists_bound_of_continuousOn
        ((cont_latDens hQ_pos).comp (continuous_fst.sub continuous_snd)).continuousOn
      exact continuousAt_of_dominated (μ := volume.restrict S_col) (bound := fun _ => M)
        (Eventually.of_forall fun v => ((cont_latDens hQ_pos).comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds v₀ one_pos) fun v hv =>
          (ae_restrict_mem hS_meas).mono fun w hw => hM (w, v) ⟨hS_sub hw, Metric.ball_subset_closedBall hv⟩)
        (integrableOn_const ((measure_mono hS_sub).trans_lt measure_closedBall_lt_top).ne)
        (Eventually.of_forall fun w => ((cont_latDens hQ_pos).comp (continuous_const.sub continuous_id)).continuousAt)
  let G : ℂ → ℝ := fun v => F1 v / r₅ ^ 2 + F2 v / r₅ + F3 v / (r₅ / Q)
  have hG1_i : IntegrableOn (fun v => F1 v / r₅ ^ 2) cell := (hF1_c.div_const _).continuousOn.integrableOn_compact hcell_cpct
  have hG2_i : IntegrableOn (fun v => F2 v / r₅) cell := (hF2_c.div_const _).continuousOn.integrableOn_compact hcell_cpct
  have hG12_i : IntegrableOn (fun v => F1 v / r₅ ^ 2 + F2 v / r₅) cell := hG1_i.add hG2_i
  have hG3_i : IntegrableOn (fun v => F3 v / (r₅ / Q)) cell := (hF3_c.div_const _).continuousOn.integrableOn_compact hcell_cpct
  have hG_i : IntegrableOn G cell := hG12_i.add hG3_i
  have hG_int_le : ∫ v in cell, G v ≤ 6 * Real.pi * I_cell := by
    dsimp only [G]
    rw [integral_add hG12_i hG3_i, integral_add hG1_i hG2_i,
        integral_div, integral_div, integral_div, hF1_int, hF2_int, hF3_int]
    have h1 : Real.pi * r₅ ^ 2 * I_cell / r₅ ^ 2 = Real.pi * I_cell := by field_simp [hr₅_pos.ne']
    have h2 : 2 * Real.pi * r₅ * I_cell / r₅ = 2 * Real.pi * I_cell := by field_simp [hr₅_pos.ne']
    have h3 : (volume S_col).toReal * I_cell / (r₅ / Q) ≤ 3 * Real.pi * I_cell := by
      rw [div_le_iff₀ (by positivity : 0 < r₅ / Q)]
      calc (volume S_col).toReal * I_cell
          ≤ (3 * Real.pi * (r₅ / Q)) * I_cell := mul_le_mul_of_nonneg_right hS_vol_le hI_cell_nn
        _ = 3 * Real.pi * I_cell * (r₅ / Q) := by ring
    linarith only [h1, h2, h3]
  have hex : ∃ v ∈ cell, G v ≤ 16 * C_cell * Real.log Q := by
    by_contra hall; push Not at hall
    have hpos_v : 0 < (volume cell).toReal := by rw [hcell_vol]; positivity
    have hIc : IntegrableOn (fun _ : ℂ => 16 * C_cell * Real.log Q) cell :=
      integrableOn_const hcell_cpct.measure_lt_top.ne
    have hpos_d : 0 < ∫ v in cell, (G v - 16 * C_cell * Real.log Q) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem hcell_cpct.measurableSet).mono fun v hv => (sub_pos.mpr (hall v hv)).le)
        (hG_i.sub hIc)]
      have hsub : cell ⊆ Function.support (fun v => G v - 16 * C_cell * Real.log Q) :=
        fun v hv => (sub_pos.mpr (hall v hv)).ne'
      rw [Set.inter_eq_self_of_subset_right hsub]
      by_contra h0
      have hz : volume cell = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
      rw [hz] at hpos_v; simp at hpos_v
    rw [integral_sub hG_i hIc, setIntegral_const, smul_eq_mul, Measure.real, hcell_vol] at hpos_d
    have hle : 6 * Real.pi * I_cell ≤ s ^ 2 * (16 * C_cell * Real.log Q) := by
      have hlog_nn : 0 ≤ Real.log Q := Real.log_nonneg (by linarith only [hQ])
      have hmul1 : Real.pi * I_cell ≤ s ^ 2 * (C_cell * Real.log Q) :=
        mul_le_mul hs_sq_ge hI_cell_le hI_cell_nn (by positivity)
      have hnn : 0 ≤ s ^ 2 * (C_cell * Real.log Q) := by positivity
      linarith only [hmul1, hnn, show s ^ 2 * (16 * C_cell * Real.log Q) = 16 * (s ^ 2 * (C_cell * Real.log Q)) by ring]
    linarith only [hpos_d, hG_int_le, hle]
  obtain ⟨v, _, hv_bd⟩ := hex
  have hF1_nn : 0 ≤ F1 v := setIntegral_nonneg measurableSet_closedBall fun _ _ => latDens_nonneg _ _ _
  have hF2_nn : 0 ≤ F2 v :=
    mul_nonneg (intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => latDens_nonneg _ _ _) hr₅_pos.le
  have hF3_nn : 0 ≤ F3 v := setIntegral_nonneg hS_meas fun _ _ => latDens_nonneg _ _ _
  refine ⟨v, ?_, ?_, ?_⟩
  · have h1 : F1 v / r₅ ^ 2 ≤ 16 * C_cell * Real.log Q := by
      have : 0 ≤ F2 v / r₅ := by positivity
      have : 0 ≤ F3 v / (r₅ / Q) := by positivity
      dsimp [G] at hv_bd; linarith only [hv_bd, ‹0 ≤ F2 v / r₅›, ‹0 ≤ F3 v / (r₅ / Q)›]
    exact (div_le_iff₀ (pow_pos hr₅_pos 2)).mp h1
  · have h1 : F2 v / r₅ ≤ 16 * C_cell * Real.log Q := by
      have : 0 ≤ F1 v / r₅ ^ 2 := by positivity
      have : 0 ≤ F3 v / (r₅ / Q) := by positivity
      dsimp [G] at hv_bd; linarith only [hv_bd, ‹0 ≤ F1 v / r₅ ^ 2›, ‹0 ≤ F3 v / (r₅ / Q)›]
    exact (div_le_iff₀ hr₅_pos).mp h1
  · have h1 : F3 v / (r₅ / Q) ≤ 16 * C_cell * Real.log Q := by
      have : 0 ≤ F1 v / r₅ ^ 2 := by positivity
      have : 0 ≤ F2 v / r₅ := by positivity
      dsimp [G] at hv_bd; linarith only [hv_bd, ‹0 ≤ F1 v / r₅ ^ 2›, ‹0 ≤ F2 v / r₅›]
    exact (div_le_iff₀ (by positivity : 0 < r₅ / Q)).mp h1

/-! ## Unified 3-Layer `regRet` Collar Map (`σ = 1` outer, `σ = -1` inner) -/

noncomputable def colS1 (σ t Q : ℝ) (w : ℂ) : ℝ :=
  ramp (Q * σ * (smNorm' w - (t - σ / Q)))

noncomputable def colS2 (σ t Q : ℝ) (w : ℂ) : ℝ :=
  ramp (Q * σ * (smNorm' w - (t - 2 * σ / Q)))

noncomputable def colU (σ t Q δ : ℝ) (w : ℂ) : ℝ :=
  1 - ramp ((σ / δ) * (smNorm' w - (t - 2 * σ / Q - σ * δ)))

/-- Unified smooth 3-layer collar competitor connecting `P` at radius `t` to `1` at `t - σ (2/Q + δ)`. -/
noncomputable def collarP (σ : ℝ) (P : ℂ → ℂ) (t Q δ : ℝ) (α w : ℂ) : ℂ :=
  let p := P (smProj t w)
  let q := ((1 - colU σ t Q δ w : ℝ) : ℂ) * p + (colU σ t Q δ w : ℂ)
  let r := regRet Q α q
  (colS1 σ t Q w : ℂ) * P w + ((1 - colS1 σ t Q w : ℝ) : ℂ) *
    ((colS2 σ t Q w : ℂ) * p + ((1 - colS2 σ t Q w : ℝ) : ℂ) * r)

lemma contDiff_collarP {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P)
    {σ t Q δ : ℝ} (hQ : 0 < Q) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4) :
    ContDiff ℝ smTop (collarP σ P t Q δ α) := by
  have hs1 : ContDiff ℝ smTop (colS1 σ t Q) :=
    contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  have hs2 : ContDiff ℝ smTop (colS2 σ t Q) :=
    contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  have hu : ContDiff ℝ smTop (colU σ t Q δ) :=
    contDiff_const.sub (contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const)))
  have hp : ContDiff ℝ smTop (fun w => P (smProj t w)) := hP.comp (contDiff_smProj t)
  have hq : ContDiff ℝ smTop (fun w => ((1 - colU σ t Q δ w : ℝ) : ℂ) * P (smProj t w) + (colU σ t Q δ w : ℂ)) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hu)).mul hp).add (Complex.ofRealCLM.contDiff.comp hu)
  have hr : ContDiff ℝ smTop (fun w => regRet Q α (((1 - colU σ t Q δ w : ℝ) : ℂ) * P (smProj t w) + (colU σ t Q δ w : ℂ))) :=
    (contDiff_regRet hQ hα).comp hq
  exact ((Complex.ofRealCLM.contDiff.comp hs1).mul hP).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs1)).mul
      (((Complex.ofRealCLM.contDiff.comp hs2).mul hp).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs2)).mul hr)))

lemma collarP_norm_le_one {P : ℂ → ℂ} {σ t Q δ : ℝ} (ht : 0 ≤ t) {α w : ℂ}
    (hα : ‖α‖ ≤ 1 / 4) (hPw : ‖P w‖ ≤ 1) (hPt : ∀ z, ‖z‖ ≤ t → ‖P z‖ ≤ 1) :
    ‖collarP σ P t Q δ α w‖ ≤ 1 := by
  have hp1 : ‖P (smProj t w)‖ ≤ 1 := hPt _ (smProj_norm_le ht w)
  exact mix_norm_le_one_c (ramp_mem_Icc _) hPw
    (mix_norm_le_one_c (ramp_mem_Icc _) hp1 (regRet_norm_le_one hα _))

lemma collarP_eq_P_outer {P : ℂ → ℂ} {t Q δ : ℝ} (hQ : 0 < Q) (ht : 3 / 8 ≤ t)
    {α w : ℂ} (hw : t ≤ ‖w‖) : collarP 1 P t Q δ α w = P w := by
  have hs1 : colS1 1 t Q w = 1 := by
    apply ramp_one_of_ge_one
    rw [smNorm'_eq_norm (ht.trans hw)]
    have hq : Q * (1 / Q) = 1 := by field_simp [hQ.ne']
    nlinarith only [hw, hQ, hq]
  dsimp [collarP]; rw [hs1]; simp

lemma collarP_eq_one_outer {P : ℂ → ℂ} {t Q δ : ℝ} (hQ : 4 ≤ Q) (hδ : 0 < δ)
    (hr3 : 1 / 2 ≤ t - 2 / Q - δ) {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hw : ‖w‖ ≤ t - 2 / Q - δ) :
    collarP 1 P t Q δ α w = 1 := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hsn : smNorm' w ≤ t - 2 / Q - δ := by
    by_cases h38 : ‖w‖ ≤ 3 / 8
    · exact (smNorm'_le_half h38).trans hr3
    · rw [smNorm'_eq_norm (not_le.mp h38).le]; exact hw
  have hs1 : colS1 1 t Q w = 0 :=
    ramp_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith only [hsn, hδ, show (0 : ℝ) < 1 / Q by positivity, show 2 / Q = 2 * (1 / Q) by ring]))
  have hs2 : colS2 1 t Q w = 0 :=
    ramp_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hsn, hδ]))
  have hu : colU 1 t Q δ w = 1 := by
    dsimp [colU]
    rw [ramp_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hsn])), sub_zero]
  dsimp [collarP]; rw [hs1, hs2, hu]; simp [regRet_one hQ hα]

lemma collarP_eq_P_inner {P : ℂ → ℂ} {t Q δ : ℝ} (hQ : 0 < Q) (ht : 1 / 2 ≤ t)
    {α w : ℂ} (hw : ‖w‖ ≤ t) : collarP (-1) P t Q δ α w = P w := by
  have hsn : smNorm' w ≤ t := by
    by_cases h38 : ‖w‖ ≤ 3 / 8
    · exact (smNorm'_le_half h38).trans ht
    · rw [smNorm'_eq_norm (not_le.mp h38).le]; exact hw
  have hs1 : colS1 (-1) t Q w = 1 := by
    apply ramp_one_of_ge_one
    have hq : Q * (1 / Q) = 1 := by field_simp [hQ.ne']
    have hrew : Q * (-1 : ℝ) * (smNorm' w - (t - (-1 : ℝ) / Q)) = Q * (t - smNorm' w) + Q * (1 / Q) := by ring
    rw [hrew, hq]; nlinarith only [hsn, hQ]
  dsimp [collarP]; rw [hs1]; simp

lemma collarP_eq_one_inner {P : ℂ → ℂ} {t Q δ : ℝ} (hQ : 4 ≤ Q) (hδ : 0 < δ) (ht : 3 / 8 ≤ t)
    {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hw : t + 2 / Q + δ ≤ ‖w‖) :
    collarP (-1) P t Q δ α w = 1 := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hsn : smNorm' w = ‖w‖ := smNorm'_eq_norm (by linarith only [ht, hw, hδ, show (0 : ℝ) < 2 / Q by positivity])
  have hs1 : colS1 (-1) t Q w = 0 := by
    apply ramp_zero_of_nonpos; rw [hsn]
    have : t + 1 / Q ≤ ‖w‖ := by
      linarith only [hw, hδ, show (0 : ℝ) < 1 / Q by positivity, show 2 / Q = 2 * (1 / Q) by ring]
    have hrew : Q * (-1 : ℝ) * (‖w‖ - (t - (-1 : ℝ) / Q)) = -Q * (‖w‖ - (t + 1 / Q)) := by ring
    rw [hrew]; nlinarith only [hQ_pos, this]
  have hs2 : colS2 (-1) t Q w = 0 := by
    apply ramp_zero_of_nonpos; rw [hsn]
    have hrew : Q * (-1 : ℝ) * (‖w‖ - (t - 2 * (-1 : ℝ) / Q)) = -Q * (‖w‖ - (t + 2 / Q)) := by ring
    rw [hrew]; nlinarith only [hQ_pos, hw, hδ]
  have hu : colU (-1) t Q δ w = 1 := by
    dsimp [colU]; rw [hsn]
    have hrew : (-1 : ℝ) / δ * (‖w‖ - (t - 2 * (-1 : ℝ) / Q - (-1 : ℝ) * δ)) = -(1 / δ) * (‖w‖ - (t + 2 / Q + δ)) := by ring
    rw [hrew, ramp_zero_of_nonpos (by nlinarith only [hw, show (0 : ℝ) < 1 / δ by positivity]), sub_zero]
  dsimp [collarP]; rw [hs1, hs2, hu]; simp [regRet_one hQ hα]

/-- Helper: annulus area and projected-map energy bound on any sub-annulus `[s₁, s₂]` with
    `t / 2 ≤ s₁ ≤ s₂ ≤ 2 * t` and `3 / 8 < s₁`. -/
private lemma collar_proj_ann_bounds {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P)
    {t Q s₁ s₂ M : ℝ} (hQ : 0 < Q) (ht : 3 / 4 ≤ t) (hs1_38 : 3 / 8 < s₁)
    (hs1_lo : t / 2 ≤ s₁) (hs12 : s₁ ≤ s₂) (hs2_hi : s₂ ≤ 2 * t)
    (hft : t * (∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (t, θ))) ≤ M) :
    let p_fn : ℂ → ℂ := fun w => P (smProj t w)
    let hp_sq : ℂ → ℝ := fun w => ‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2
    let Ak : Set ℂ := {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}
    (∫ w in Ak, hp_sq w) ≤ 8 * (s₂ - s₁) * M ∧
    (∫ w in Ak, Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) ≤ 2 * (s₂ - s₁) * M ∧
    (volume Ak).toReal ≤ 4 * Real.pi * t * (s₂ - s₁) := by
  intro p_fn hp_sq Ak
  have ht_pos : 0 < t := by linarith only [ht]
  have hs1_pos : 0 < s₁ := by linarith only [hs1_38]
  have hp_cd : ContDiff ℝ smTop p_fn := hP.comp (contDiff_smProj t)
  have hp_sq_c : Continuous hp_sq := ((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)
  let Ao : Set ℂ := {w : ℂ | s₁ < ‖w‖ ∧ ‖w‖ ≤ s₂}
  have hae : (Ao : Set ℂ) =ᵐ[volume] Ak := by
    have hsub : Ao ⊆ Ak := fun w hw => ⟨hw.1.le, hw.2⟩
    have hd : Ak \ Ao ⊆ Metric.sphere (0 : ℂ) s₁ := fun w hw => by
      simpa [Metric.mem_sphere] using le_antisymm (not_lt.mp fun h => hw.2 ⟨h, hw.1.2⟩) hw.1.1
    exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 s₁)⟩
  set ft : ℝ := ∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (t, θ))
  have hft_nn : 0 ≤ ft :=
    intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => pgDens_nonneg _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [setIntegral_congr_set hae.symm, mq3_polar_annulus hs1_pos.le hs12 hp_sq_c]
    have hci : Continuous (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, hp_sq (Complex.polarCoord.symm (ρ, θ))) :=
      continuous_id.mul (cont_polar_int_c hp_sq_c)
    refine (intervalIntegral.integral_mono_on (g := fun _ => 8 * M) hs12 (hci.intervalIntegrable _ _) intervalIntegrable_const fun ρ hρ => by
      have hρ_pos : 0 < ρ := hs1_pos.trans_le hρ.1
      have hρ_38 : 3 / 8 < ρ := hs1_38.trans_le hρ.1
      have htr2 : (t / ρ) ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hρ_pos).mpr (by linarith only [hs1_lo, hρ.1] : t ≤ 2 * ρ)) 2).trans_eq (by norm_num)
      have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
        ((hp_sq_c.comp (polar_symm_cont_c.comp ((continuous_const (y := ρ)).prodMk continuous_id))).intervalIntegrable _ _)
        (((cont_pgDens hP).comp (polar_symm_cont_c.comp ((continuous_const (y := t)).prodMk continuous_id))).const_mul 4 |>.intervalIntegrable _ _)
        fun θ _ => by
          have hgd_le : ‖cdx P (Complex.polarCoord.symm (t, θ))‖ ^ 2 + ‖cdy P (Complex.polarCoord.symm (t, θ))‖ ^ 2 ≤
              pgDens Q P (Complex.polarCoord.symm (t, θ)) := by
            dsimp only [pgDens]; linarith only [mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖P (Complex.polarCoord.symm (t, θ))‖ ^ 2))]
          exact (proj_grad_polar_c hP ht_pos hρ_38).trans (mul_le_mul htr2 hgd_le (by positivity) (by norm_num))
      rw [intervalIntegral.integral_const_mul] at hθ
      have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, hp_sq (Complex.polarCoord.symm (ρ, θ)) :=
        intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => by dsimp [hp_sq]; positivity
      calc ρ * _ ≤ (2 * t) * (4 * ft) := mul_le_mul (hρ.2.trans hs2_hi) hθ hnn (by positivity)
        _ = 8 * (t * ft) := by ring
        _ ≤ 8 * M := by linarith only [hft]).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  · have hpot_c : Continuous (fun w : ℂ => Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) :=
      continuous_const.mul ((continuous_const.sub (hp_cd.continuous.norm.pow 2)).pow 2)
    rw [setIntegral_congr_set hae.symm, mq3_polar_annulus hs1_pos.le hs12 hpot_c]
    have hci : Continuous (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, Q ^ 2 * (1 - ‖p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) ^ 2) :=
      continuous_id.mul (cont_polar_int_c hpot_c)
    refine (intervalIntegral.integral_mono_on (g := fun _ => 2 * M) hs12 (hci.intervalIntegrable _ _) intervalIntegrable_const fun ρ hρ => by
      have hρ_pos : 0 < ρ := hs1_pos.trans_le hρ.1
      have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
        (f := fun θ => Q ^ 2 * (1 - ‖p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) ^ 2)
        (g := fun θ => pgDens Q P (Complex.polarCoord.symm (t, θ)))
        ((hpot_c.comp (polar_symm_cont_c.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        (((cont_pgDens hP).comp (polar_symm_cont_c.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        fun θ _ => by
          have hsp_eq : p_fn (Complex.polarCoord.symm (ρ, θ)) = P (Complex.polarCoord.symm (t, θ)) := by
            have hns : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by simp [Complex.polarCoord_symm_apply, abs_of_pos hρ_pos]
            dsimp [p_fn, smProj]; congr 1
            rw [smNorm'_eq_norm (by linarith only [hs1_38, hρ.1, hns]), hns, Complex.polarCoord_symm_apply,
                Complex.polarCoord_symm_apply]
            dsimp only
            rw [← mul_assoc, Complex.ofReal_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]
          rw [hsp_eq]; dsimp only [pgDens]; linarith only [sq_nonneg ‖cdx P (Complex.polarCoord.symm (t, θ))‖, sq_nonneg ‖cdy P (Complex.polarCoord.symm (t, θ))‖]
      have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, Q ^ 2 * (1 - ‖p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => by positivity
      calc ρ * _ ≤ (2 * t) * ft := mul_le_mul (hρ.2.trans hs2_hi) hθ hnn (by positivity)
        _ = 2 * (t * ft) := by ring
        _ ≤ 2 * M := by linarith only [hft]).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  · have heq : (volume Ak).toReal = Real.pi * (s₂ ^ 2 - s₁ ^ 2) := by
      rw [show volume Ak = volume Ao from measure_congr hae.symm]
      have hpol := mq3_polar_annulus hs1_pos.le hs12 (f := fun _ => (1 : ℝ)) continuous_const
      have hl : ∫ _w in Ao, (1 : ℝ) = (volume Ao).toReal := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hr : ∫ ρ in s₁..s₂, ρ * ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) = Real.pi * (s₂ ^ 2 - s₁ ^ 2) := by
        simp_rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        rw [show (fun ρ : ℝ => ρ * (Real.pi - -Real.pi)) = fun ρ => (2 * Real.pi) * ρ from funext fun ρ => by ring,
            intervalIntegral.integral_const_mul, integral_id]; ring
      rw [hl, hr] at hpol; exact hpol
    rw [heq]
    have hsum : s₂ + s₁ ≤ 4 * t := by linarith only [hs12, hs2_hi]
    have hfac : s₂ ^ 2 - s₁ ^ 2 = (s₂ - s₁) * (s₂ + s₁) := by ring
    rw [hfac]
    calc Real.pi * ((s₂ - s₁) * (s₂ + s₁)) ≤ Real.pi * ((s₂ - s₁) * (4 * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hs12)) Real.pi_pos.le
      _ = 4 * Real.pi * t * (s₂ - s₁) := by ring

/-- Annulus 1 energy bound for `collarP` (independent of `α`). -/
private lemma collar_a1_bound {P : ℂ → ℂ} {C_r σ t Q δ M : ℝ}
    (hQ : 16 ≤ Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r) (hσ : σ = 1 ∨ σ = -1)
    (hP : ContDiff ℝ smTop P) (ht : 3 / 4 ≤ t) (hM_pos : 0 < M)
    (hP1 : ∀ w, ‖w‖ ≤ max t (t - σ / Q) → ‖P w‖ ≤ 1)
    (hft : t * (∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (t, θ))) ≤ M)
    (hcol : t * (∫ s in (min t (t - σ / Q))..(max t (t - σ / Q)),
      ∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (s, θ))) ≤ M / Q)
    {α : ℂ} :
    let a1 := min t (t - σ / Q)
    let b1 := max t (t - σ / Q)
    ∫ w in {w : ℂ | a1 < ‖w‖ ∧ ‖w‖ ≤ b1}, pgDens Q (collarP σ P t Q δ α) w ≤
      (56 + 8 * C_r ^ 2) * M / Q := by
  intro a1 b1
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have ht_pos : 0 < t := by linarith only [ht]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1Q : 1 / Q ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have h1Q_pos : (0 : ℝ) < 1 / Q := by positivity
  have hab : a1 ≤ b1 := min_le_max
  have h_ep : (σ = 1 → a1 = t - 1 / Q ∧ b1 = t) ∧ (σ = -1 → a1 = t ∧ b1 = t + 1 / Q) := by
    constructor <;> intro h <;> subst h
    · dsimp only [a1, b1]; exact ⟨min_eq_right (by linarith only [h1Q_pos]), max_eq_left (by linarith only [h1Q_pos])⟩
    · have h0 : t - (-1 : ℝ) / Q = t + 1 / Q := by ring
      dsimp only [a1, b1]; rw [h0]; exact ⟨min_eq_left (by linarith only [h1Q_pos]), max_eq_right (by linarith only [h1Q_pos])⟩
  have hlen : b1 - a1 = 1 / Q := by
    rcases hσ with h | h
    · obtain ⟨ha, hb⟩ := h_ep.1 h; rw [ha, hb]; ring
    · obtain ⟨ha, hb⟩ := h_ep.2 h; rw [ha, hb]; ring
  have ha1_lo : t / 2 ≤ a1 ∧ 3 / 8 < a1 := by
    rcases hσ with h | h
    · obtain ⟨ha, _⟩ := h_ep.1 h; rw [ha]; exact ⟨by linarith only [ht, h1Q], by linarith only [ht, h1Q]⟩
    · obtain ⟨ha, _⟩ := h_ep.2 h; rw [ha]; exact ⟨by linarith only [ht], by linarith only [ht]⟩
  have ha1_38 : 3 / 8 < a1 := ha1_lo.2
  have ha1_pos : 0 < a1 := by linarith only [ha1_38]
  have hb1_hi : b1 ≤ 2 * t := by
    rcases hσ with h | h
    · obtain ⟨_, hb⟩ := h_ep.1 h; rw [hb]; linarith only [ht]
    · obtain ⟨_, hb⟩ := h_ep.2 h; rw [hb]; linarith only [ht, h1Q]
  let A1 : Set ℂ := {w : ℂ | a1 < ‖w‖ ∧ ‖w‖ ≤ b1}
  let A1k : Set ℂ := {w : ℂ | a1 ≤ ‖w‖ ∧ ‖w‖ ≤ b1}
  have hae : (A1 : Set ℂ) =ᵐ[volume] A1k := by
    have hsub : A1 ⊆ A1k := fun w hw => ⟨hw.1.le, hw.2⟩
    have hd : A1k \ A1 ⊆ Metric.sphere (0 : ℂ) a1 := fun w hw => by
      simpa [Metric.mem_sphere] using le_antisymm (not_lt.mp fun h => hw.2 ⟨h, hw.1.2⟩) hw.1.1
    exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 a1)⟩
  let p_fn : ℂ → ℂ := fun w => P (smProj t w)
  have hp_cd : ContDiff ℝ smTop p_fn := hP.comp (contDiff_smProj t)
  have hs1_cd : ContDiff ℝ smTop (colS1 σ t Q) :=
    contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  let h1_fn : ℂ → ℂ := fun w => (colS1 σ t Q w : ℂ) * P w + ((1 - colS1 σ t Q w : ℝ) : ℂ) * p_fn w
  have hh1_cd : ContDiff ℝ smTop h1_fn :=
    ((Complex.ofRealCLM.contDiff.comp hs1_cd).mul hP).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs1_cd)).mul hp_cd)
  -- On the open set `{w | a1 < ‖w‖ ∧ ‖w‖ < b1}`, `colS2 = 1`, so `collarP = h1_fn`!
  let A1o : Set ℂ := {w : ℂ | a1 < ‖w‖ ∧ ‖w‖ < b1}
  have hA1o_open : IsOpen A1o :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hae_o : (A1o : Set ℂ) =ᵐ[volume] A1 := by
    have hsub : A1o ⊆ A1 := fun w hw => ⟨hw.1, hw.2.le⟩
    have hd : A1 \ A1o ⊆ Metric.sphere (0 : ℂ) b1 := fun w hw => by
      simpa [Metric.mem_sphere] using le_antisymm hw.1.2 (not_lt.mp fun h => hw.2 ⟨hw.1.1, h⟩)
    exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 b1)⟩
  have heq_open : ∀ w ∈ A1o, pgDens Q (collarP σ P t Q δ α) w = pgDens Q h1_fn w := fun w hw => by
    have hev : collarP σ P t Q δ α =ᶠ[𝓝 w] h1_fn :=
      Filter.eventually_of_mem (hA1o_open.mem_nhds hw) fun z hz => by
        have hsn : smNorm' z = ‖z‖ := smNorm'_eq_norm (by linarith only [ha1_38, hz.1])
        have hs2 : colS2 σ t Q z = 1 := by
          apply ramp_one_of_ge_one; rw [hsn]
          have hq : Q * (1 / Q) = 1 := by field_simp [hQ_pos.ne']
          rcases hσ with h | h
          · obtain ⟨ha, _⟩ := h_ep.1 h
            have hlo : t - 1 / Q < ‖z‖ := ha ▸ hz.1
            subst h
            have hrew : Q * (1 : ℝ) * (‖z‖ - (t - 2 * 1 / Q)) = Q * (‖z‖ - (t - 1 / Q)) + Q * (1 / Q) := by ring
            rw [hrew, hq]; nlinarith only [hlo, hQ_pos]
          · obtain ⟨_, hb⟩ := h_ep.2 h
            have hhi : ‖z‖ < t + 1 / Q := hb ▸ hz.2
            subst h
            have hrew : Q * (-1 : ℝ) * (‖z‖ - (t - 2 * (-1 : ℝ) / Q)) = Q * ((t + 1 / Q) - ‖z‖) + Q * (1 / Q) := by ring
            rw [hrew, hq]; nlinarith only [hhi, hQ_pos]
        dsimp [collarP, h1_fn, p_fn]; rw [hs2]; simp
    have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    have hx : cdx (collarP σ P t Q δ α) w = cdx h1_fn w :=
      (show (fun s : ℝ => collarP σ P t Q δ α (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => h1_fn (w + (s : ℂ)) from htx.eventually hev).deriv_eq
    have hy : cdy (collarP σ P t Q δ α) w = cdy h1_fn w :=
      (show (fun s : ℝ => collarP σ P t Q δ α (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => h1_fn (w + Complex.I * (s : ℂ)) from hty.eventually hev).deriv_eq
    dsimp [pgDens]; rw [hx, hy, hev.self_of_nhds]
  rw [setIntegral_congr_set hae_o.symm, setIntegral_congr_fun hA1o_open.measurableSet heq_open,
      setIntegral_congr_set hae_o]
  -- Pointwise bound on `pgDens Q h1_fn w` on `A1`!
  let dom : ℂ → ℝ := fun w =>
    4 * pgDens Q P w + 4 * (‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2) +
    (4 * C_r ^ 2 + 8) * Q ^ 2 * ‖P w - p_fn w‖ ^ 2
  have hdom_c : Continuous dom :=
    ((continuous_const.mul (cont_pgDens hP)).add
      (continuous_const.mul (((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)))).add
      (continuous_const.mul ((hP.continuous.sub hp_cd.continuous).norm.pow 2))
  have hA1_m : MeasurableSet A1 :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter (isClosed_le continuous_norm continuous_const).measurableSet
  have hA1_sub : A1 ⊆ Metric.closedBall (0 : ℂ) b1 := fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  have hmono : ∫ w in A1, pgDens Q h1_fn w ≤ ∫ w in A1, dom w :=
    setIntegral_mono_on
      (((cont_pgDens hh1_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 b1)).mono_set hA1_sub)
      ((hdom_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 b1)).mono_set hA1_sub)
      hA1_m fun w hw => by
        have hw_b1 : ‖w‖ ≤ max t (t - σ / Q) := hw.2
        have hPw1 : ‖P w‖ ≤ 1 := hP1 w hw_b1
        have hp1 : ‖p_fn w‖ ≤ 1 := hP1 _ ((smProj_norm_le ht_pos.le w).trans (le_max_left _ _))
        have hs1_m : colS1 σ t Q w ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
        have hh1_1 : ‖h1_fn w‖ ≤ 1 := mix_norm_le_one_c hs1_m hPw1 hp1
        have hmg := mix_grad_sq_le_c hs1_cd hP hp_cd hs1_m (w := w)
        have hsg := smNorm_ramp_grad_sq_le (c := Q * σ) (b := t - σ / Q) hCr (ha1_38.trans hw.1)
        have hc2 : (Q * σ) ^ 2 = Q ^ 2 := by rw [mul_pow, hσ2, mul_one]
        rw [hc2] at hsg
        have hpot : Q ^ 2 * (1 - ‖h1_fn w‖ ^ 2) ^ 2 ≤ 8 * Q ^ 2 * ‖h1_fn w - P w‖ ^ 2 + 2 * Q ^ 2 * (1 - ‖P w‖ ^ 2) ^ 2 := by
          have := one_sub_norm_sq_diff_c hh1_1 hPw1
          have hq := mul_le_mul_of_nonneg_left this (sq_nonneg Q); linarith only [hq]
        have hdiff_h : ‖h1_fn w - P w‖ ≤ ‖P w - p_fn w‖ := by
          have heq : h1_fn w - P w = -(((1 - colS1 σ t Q w : ℝ) : ℂ) * (P w - p_fn w)) := by
            dsimp [h1_fn]; push_cast; ring
          rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs1_m.2)]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hs1_m.1])
        have hdiff_sq : ‖h1_fn w - P w‖ ^ 2 ≤ ‖P w - p_fn w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_h 2
        have hsg_mul : (dx (colS1 σ t Q) w ^ 2 + dy (colS1 σ t Q) w ^ 2) * ‖P w - p_fn w‖ ^ 2 ≤
            C_r ^ 2 * Q ^ 2 * ‖P w - p_fn w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsg (sq_nonneg _)
        dsimp only [pgDens, dom] at hmg ⊢
        nlinarith only [hmg, hpot, hdiff_sq, hsg_mul, sq_nonneg Q,
          sq_nonneg ‖cdx P w‖, sq_nonneg ‖cdy P w‖, sq_nonneg (1 - ‖P w‖ ^ 2)]
  -- Integrate each of the 3 pieces of `dom` over `A1`!
  have hcol' : t * (∫ s in a1..b1, ∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (s, θ))) ≤ M / Q := hcol
  have hI_P : ∫ w in A1, pgDens Q P w ≤ 2 * M / Q := by
    rw [mq3_polar_annulus ha1_pos.le hab (cont_pgDens hP)]
    let f : ℝ → ℝ := fun ρ => ∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (ρ, θ))
    have hf_c : Continuous f := cont_polar_int_c (cont_pgDens hP)
    have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ => intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => pgDens_nonneg _ _ _
    have h1 : ∫ ρ in a1..b1, ρ * f ρ ≤ ∫ ρ in a1..b1, (2 * t) * f ρ :=
      intervalIntegral.integral_mono_on hab ((continuous_id.mul hf_c).intervalIntegrable _ _)
        ((continuous_const.mul hf_c).intervalIntegrable _ _) fun ρ hρ =>
          mul_le_mul_of_nonneg_right (hρ.2.trans hb1_hi) (hf_nn ρ)
    rw [intervalIntegral.integral_const_mul] at h1
    change ∫ ρ in a1..b1, ρ * f ρ ≤ 2 * M / Q
    have hcol_f : t * ∫ s in a1..b1, f s ≤ M / Q := hcol'
    linarith only [h1, hcol_f, show (2 * t) * (∫ ρ in a1..b1, f ρ) = 2 * (t * ∫ ρ in a1..b1, f ρ) by ring,
      show 2 * (M / Q) = 2 * M / Q by ring]
  have hI_p : ∫ w in A1, (‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2) ≤ 8 * M / Q := by
    obtain ⟨h1, _, _⟩ := collar_proj_ann_bounds hP hQ_pos ht ha1_38 ha1_lo.1 hab hb1_hi hft
    rw [hlen] at h1
    rw [setIntegral_congr_set hae]
    linarith only [h1, show 8 * (1 / Q) * M = 8 * M / Q by ring]
  have hI_diff : ∫ w in A1, Q ^ 2 * ‖P w - p_fn w‖ ^ 2 ≤ 2 * M / Q := by
    have hdiff_c : Continuous (fun w : ℂ => ‖P w - p_fn w‖ ^ 2) := (hP.continuous.sub hp_cd.continuous).norm.pow 2
    rw [integral_const_mul, mq3_polar_annulus ha1_pos.le hab hdiff_c]
    have hrad : ∀ ρ ∈ Set.Icc a1 b1, ∀ θ : ℝ,
        ‖P (Complex.polarCoord.symm (ρ, θ)) - p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 ≤
          (1 / Q) * ∫ s in a1..b1, pgDens Q P (Complex.polarCoord.symm (s, θ)) := fun ρ hρ θ => by
      have hρ_38 : 3 / 8 < ρ := ha1_38.trans_le hρ.1
      have hρ_pos : 0 < ρ := by linarith only [hρ_38]
      have hsp : p_fn (Complex.polarCoord.symm (ρ, θ)) = P (Complex.polarCoord.symm (t, θ)) := by
        have hns : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by simp [Complex.polarCoord_symm_apply, abs_of_pos hρ_pos]
        dsimp [p_fn, smProj]; congr 1
        rw [smNorm'_eq_norm (by linarith only [hρ_38, hns]), hns, Complex.polarCoord_symm_apply,
            Complex.polarCoord_symm_apply]
        dsimp only
        rw [← mul_assoc, Complex.ofReal_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]
      rw [hsp]
      let γ : ℝ → ℂ := fun s => P (Complex.polarCoord.symm (s, θ))
      have hγ_cd : ContDiff ℝ smTop γ := by
        have heq : γ = fun s : ℝ => P ((s : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) :=
          funext fun s => by simp [γ, Complex.polarCoord_symm_apply]
        rw [heq]; exact hP.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
      have hγ_d : ∀ s ∈ Set.Icc a1 b1, HasDerivAt γ (deriv γ s) s :=
        fun s _ => (hγ_cd.differentiable smTop_ne_zero s).hasDerivAt
      have hγ_dc : ContinuousOn (deriv γ) (Set.Icc a1 b1) :=
        (hγ_cd.continuous_deriv one_le_smTop).continuousOn
      have hnorm_deriv : ∀ s ∈ Set.Icc a1 b1, ‖deriv γ s‖ ^ 2 ≤ pgDens Q P (Complex.polarCoord.symm (s, θ)) := fun s hs => by
        have hs_pos : 0 < s := ha1_pos.trans_le hs.1
        have hgp := grad_sq_polar hP hs_pos (θ := θ)
        have hnn1 : 0 ≤ s⁻¹ ^ 2 * ‖deriv (fun ψ => P (Complex.polarCoord.symm (s, ψ))) θ‖ ^ 2 := by positivity
        have hnn2 : 0 ≤ Q ^ 2 * (1 - ‖P (Complex.polarCoord.symm (s, θ))‖ ^ 2) ^ 2 := by positivity
        dsimp only [pgDens, cdx, cdy, γ]; linarith only [hgp, hnn1, hnn2]
      have hftc : ∀ u v, a1 ≤ u → u ≤ v → v ≤ b1 →
          ‖γ v - γ u‖ ^ 2 ≤ (b1 - a1) * ∫ s in a1..b1, pgDens Q P (Complex.polarCoord.symm (s, θ)) := fun u v hau huv hvb => by
        have hsub : Set.Icc u v ⊆ Set.Icc a1 b1 := Set.Icc_subset_Icc hau hvb
        have h1 : ‖γ v - γ u‖ ^ 2 ≤ (v - u) * ∫ s in u..v, ‖deriv γ s‖ ^ 2 := by
          have hI1 : IntervalIntegrable (deriv γ) volume u v := (hγ_dc.mono hsub).intervalIntegrable_of_Icc huv
          have hI2 : IntervalIntegrable (fun s => ‖deriv γ s‖ ^ 2) volume u v := ((hγ_dc.mono hsub).norm.pow 2).intervalIntegrable_of_Icc huv
          have hfv : ∫ s in u..v, deriv γ s = γ v - γ u :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hγ_d s (hsub (by rwa [Set.uIcc_of_le huv] at hs))) hI1
          have hbd1 : ‖γ v - γ u‖ ≤ ∫ s in u..v, ‖deriv γ s‖ := by
            rw [← hfv]; exact intervalIntegral.norm_integral_le_integral_norm huv
          by_cases hlen' : u = v
          · subst hlen'; simp
          · have hpos' : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv hlen')
            set avg := (∫ s in u..v, ‖deriv γ s‖) / (v - u)
            have hnn' : 0 ≤ ∫ s in u..v, (‖deriv γ s‖ - avg) ^ 2 :=
              intervalIntegral.integral_nonneg huv fun _ _ => sq_nonneg _
            have hexp : ∫ s in u..v, (‖deriv γ s‖ - avg) ^ 2 =
                (∫ s in u..v, ‖deriv γ s‖ ^ 2) - 2 * avg * (∫ s in u..v, ‖deriv γ s‖) + (v - u) * avg ^ 2 := by
              have hrew : (fun s => (‖deriv γ s‖ - avg) ^ 2) = fun s => (‖deriv γ s‖ ^ 2 - 2 * avg * ‖deriv γ s‖) + avg ^ 2 :=
                funext fun s => by ring
              rw [hrew, intervalIntegral.integral_add (hI2.sub (hI1.norm.const_mul _)) intervalIntegrable_const,
                  intervalIntegral.integral_sub hI2 (hI1.norm.const_mul _),
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
            rw [hexp] at hnn'
            have hcalc : (v - u) * avg ^ 2 - 2 * avg * (∫ s in u..v, ‖deriv γ s‖) = -((∫ s in u..v, ‖deriv γ s‖) ^ 2 / (v - u)) := by
              dsimp [avg]; field_simp [hpos'.ne']; ring
            have hdiv : (∫ s in u..v, ‖deriv γ s‖) ^ 2 / (v - u) ≤ ∫ s in u..v, ‖deriv γ s‖ ^ 2 := by linarith only [hnn', hcalc]
            have hcs : (∫ s in u..v, ‖deriv γ s‖) ^ 2 ≤ (v - u) * ∫ s in u..v, ‖deriv γ s‖ ^ 2 := by
              rwa [div_le_iff₀ hpos', mul_comm] at hdiv
            exact (pow_le_pow_left₀ (norm_nonneg _) hbd1 2).trans hcs
        have h2 : ∫ s in u..v, ‖deriv γ s‖ ^ 2 ≤ ∫ s in u..v, pgDens Q P (Complex.polarCoord.symm (s, θ)) :=
          intervalIntegral.integral_mono_on huv
            (((hγ_dc.mono hsub).norm.pow 2).intervalIntegrable_of_Icc huv)
            (((cont_pgDens hP).comp (polar_symm_cont_c.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
            fun s hs => hnorm_deriv s (hsub hs)
        have h3 : ∫ s in u..v, pgDens Q P (Complex.polarCoord.symm (s, θ)) ≤
            ∫ s in a1..b1, pgDens Q P (Complex.polarCoord.symm (s, θ)) := by
          rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hab]
          exact setIntegral_mono_set
            (((cont_pgDens hP).comp (polar_symm_cont_c.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => pgDens_nonneg _ _ _)
            (Eventually.of_forall (Set.Ioc_subset_Ioc hau hvb))
        calc ‖γ v - γ u‖ ^ 2 ≤ (v - u) * ∫ s in u..v, ‖deriv γ s‖ ^ 2 := h1
          _ ≤ (b1 - a1) * ∫ s in a1..b1, pgDens Q P (Complex.polarCoord.symm (s, θ)) :=
            mul_le_mul (by linarith only [hau, hvb]) (h2.trans h3)
              (intervalIntegral.integral_nonneg huv fun _ _ => sq_nonneg _) (sub_nonneg.mpr hab)
      rw [← hlen]
      rcases le_total ρ t with hle | hle
      · rw [norm_sub_rev]; exact hftc ρ t hρ.1 hle (le_max_left _ _)
      · exact hftc t ρ (min_le_left _ _) hle hρ.2
    -- Integrate over `θ ∈ [-π, π]` and swap `s` and `θ`, then integrate over `ρ ∈ [a1, b1]`!
    have hswap : ∫ θ in (-Real.pi)..Real.pi, ∫ s in a1..b1, pgDens Q P (Complex.polarCoord.symm (s, θ)) =
        ∫ s in a1..b1, ∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (s, θ)) := by
      have hprod_i : Integrable (fun p : ℝ × ℝ => pgDens Q P (Complex.polarCoord.symm (p.2, p.1)))
          ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod (volume.restrict (Set.Ioc a1 b1))) := by
        rw [Measure.prod_restrict]
        exact (((cont_pgDens hP).comp (polar_symm_cont_c.comp (continuous_snd.prodMk continuous_fst))).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      simp_rw [intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi),
               intervalIntegral.integral_of_le hab]
      exact integral_integral_swap hprod_i
    have hstep : ∫ ρ in a1..b1, ρ * ∫ θ in (-Real.pi)..Real.pi, ‖P (Complex.polarCoord.symm (ρ, θ)) - p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 ≤
        (1 / Q) * (2 * M / Q ^ 2) := by
      have hci : Continuous (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, ‖P (Complex.polarCoord.symm (ρ, θ)) - p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) :=
        continuous_id.mul (cont_polar_int_c hdiff_c)
      have hpt : ∀ ρ ∈ Set.Icc a1 b1, ρ * ∫ θ in (-Real.pi)..Real.pi, ‖P (Complex.polarCoord.symm (ρ, θ)) - p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 ≤
          (1 / Q) * (2 * M / Q) := fun ρ hρ => by
        have hθ_c : Continuous (fun θ => ∫ s in a1..b1, pgDens Q P (Complex.polarCoord.symm (s, θ))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun θ s => pgDens Q P (Complex.polarCoord.symm (s, θ)))
            ((cont_pgDens hP).comp (polar_symm_cont_c.comp (continuous_snd.prodMk continuous_fst))) a1 b1
        have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
          ((hdiff_c.comp (polar_symm_cont_c.comp ((continuous_const (y := ρ)).prodMk continuous_id))).intervalIntegrable _ _)
          ((continuous_const.mul hθ_c).intervalIntegrable _ _) fun θ _ => hrad ρ hρ θ
        dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] at hθ
        rw [intervalIntegral.integral_const_mul, hswap] at hθ
        have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, ‖P (Complex.polarCoord.symm (ρ, θ)) - p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => sq_nonneg _
        calc ρ * _ ≤ (2 * t) * ((1 / Q) * ∫ s in a1..b1, ∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (s, θ))) :=
              mul_le_mul (hρ.2.trans hb1_hi) hθ hnn (by positivity)
          _ = (1 / Q) * (2 * (t * ∫ s in a1..b1, ∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (s, θ)))) := by ring
          _ ≤ (1 / Q) * (2 * (M / Q)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcol' zero_le_two) (by positivity)
          _ = (1 / Q) * (2 * M / Q) := by ring
      exact (intervalIntegral.integral_mono_on (g := fun _ => (1 / Q) * (2 * M / Q)) hab
        (hci.intervalIntegrable _ _) intervalIntegrable_const hpt).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, hlen]; field_simp [hQ_pos.ne'])
    have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg Q)
    have hq_simp : Q ^ 2 * ((1 / Q) * (2 * M / Q ^ 2)) = 2 * M / Q := by field_simp [hQ_pos.ne']
    linarith only [hmul, hq_simp]
  have hi1 : IntegrableOn (fun w => 4 * pgDens Q P w) A1 :=
    (((cont_pgDens hP).const_mul 4).continuousOn.integrableOn_compact (isCompact_closedBall 0 b1)).mono_set hA1_sub
  have hi2 : IntegrableOn (fun w => 4 * (‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2)) A1 :=
    ((((((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)).const_mul 4)).continuousOn.integrableOn_compact (isCompact_closedBall 0 b1)).mono_set hA1_sub
  have hi12 : IntegrableOn (fun w => 4 * pgDens Q P w + 4 * (‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2)) A1 := hi1.add hi2
  have hi3 : IntegrableOn (fun w => (4 * C_r ^ 2 + 8) * Q ^ 2 * ‖P w - p_fn w‖ ^ 2) A1 :=
    ((continuous_const.mul ((hP.continuous.sub hp_cd.continuous).norm.pow 2)).continuousOn.integrableOn_compact (isCompact_closedBall 0 b1)).mono_set hA1_sub
  have hdom_int : ∫ w in A1, dom w =
      4 * (∫ w in A1, pgDens Q P w) +
      4 * (∫ w in A1, (‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2)) +
      (4 * C_r ^ 2 + 8) * (∫ w in A1, Q ^ 2 * ‖P w - p_fn w‖ ^ 2) := by
    dsimp only [dom]
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    congr 1; rw [← integral_const_mul]; refine setIntegral_congr_fun hA1_m fun w _ => by ring
  rw [hdom_int] at hmono
  have hCr_nn : 0 ≤ 4 * C_r ^ 2 + 8 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hI_diff hCr_nn
  linarith only [hmono, hI_P, hI_p, h3,
    show 4 * (2 * M / Q) + 4 * (8 * M / Q) + (4 * C_r ^ 2 + 8) * (2 * M / Q) =
      (56 + 8 * C_r ^ 2) * M / Q by ring]

/-- Annulus 2 energy bound for `collarP` in terms of `regRet` derivative and potential on `A2k`. -/
private lemma collar_a2_bound {P : ℂ → ℂ} {C_r σ t Q δ M : ℝ}
    (hQ : 16 ≤ Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r) (hσ : σ = 1 ∨ σ = -1)
    (hP : ContDiff ℝ smTop P) (ht : 3 / 4 ≤ t) (hδ : 0 < δ) (_hδ_le : δ ≤ 1 / 16)
    (hP1 : ∀ w, ‖w‖ ≤ max t (t - σ * (2 / Q + δ)) → ‖P w‖ ≤ 1)
    (hft : t * (∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (t, θ))) ≤ M)
    {α : ℂ} (hαn : ‖α‖ ≤ 1 / 4) :
    let a2 := min (t - σ / Q) (t - 2 * σ / Q)
    let b2 := max (t - σ / Q) (t - 2 * σ / Q)
    let p_fn : ℂ → ℂ := fun w => P (smProj t w)
    let hp_sq : ℂ → ℝ := fun w => ‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2
    ∫ w in {w : ℂ | a2 < ‖w‖ ∧ ‖w‖ ≤ b2}, pgDens Q (collarP σ P t Q δ α) w ≤
      (100 + 32 * C_r ^ 2) * M / Q +
      8 * ∫ w in {w : ℂ | a2 ≤ ‖w‖ ∧ ‖w‖ ≤ b2},
        (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖regRet Q α (p_fn w)‖ ^ 2) ^ 2) := by
  intro a2 b2 p_fn hp_sq
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hQ4 : 4 ≤ Q := by linarith only [hQ]
  have ht_pos : 0 < t := by linarith only [ht]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1Q : 1 / Q ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have h1Q_pos : (0 : ℝ) < 1 / Q := by positivity
  have h2Q_eq : 2 / Q = 2 * (1 / Q) := by ring
  have h_ep : (σ = 1 → a2 = t - 2 / Q ∧ b2 = t - 1 / Q) ∧ (σ = -1 → a2 = t + 1 / Q ∧ b2 = t + 2 / Q) := by
    constructor <;> intro h <;> subst h
    · have h2 : t - 2 * 1 / Q = t - 2 / Q := by ring
      dsimp only [a2, b2]; rw [h2]
      exact ⟨min_eq_right (by linarith only [h1Q_pos, h2Q_eq]), max_eq_left (by linarith only [h1Q_pos, h2Q_eq])⟩
    · have h0 : t - (-1 : ℝ) / Q = t + 1 / Q := by ring
      have h2 : t - 2 * (-1 : ℝ) / Q = t + 2 / Q := by ring
      dsimp only [a2, b2]; rw [h0, h2]
      exact ⟨min_eq_left (by linarith only [h1Q_pos, h2Q_eq]), max_eq_right (by linarith only [h1Q_pos, h2Q_eq])⟩
  have ha2_bd : t / 2 ≤ a2 ∧ 3 / 8 < a2 ∧ a2 ≤ b2 ∧ b2 ≤ 2 * t ∧ b2 - a2 = 1 / Q := by
    rcases hσ with h | h
    · obtain ⟨ha, hb⟩ := h_ep.1 h; rw [ha, hb]
      exact ⟨by linarith only [ht, h1Q, h2Q_eq], by linarith only [ht, h1Q, h2Q_eq],
             by linarith only [h1Q_pos, h2Q_eq], by linarith only [ht, h1Q_pos], by ring⟩
    · obtain ⟨ha, hb⟩ := h_ep.2 h; rw [ha, hb]
      exact ⟨by linarith only [ht, h1Q_pos], by linarith only [ht, h1Q_pos],
             by linarith only [h1Q_pos, h2Q_eq], by linarith only [ht, h1Q, h2Q_eq], by ring⟩
  let A2 : Set ℂ := {w : ℂ | a2 < ‖w‖ ∧ ‖w‖ ≤ b2}
  let A2k : Set ℂ := {w : ℂ | a2 ≤ ‖w‖ ∧ ‖w‖ ≤ b2}
  let A2o : Set ℂ := {w : ℂ | a2 < ‖w‖ ∧ ‖w‖ < b2}
  have hA2k_cpct : IsCompact A2k := (isCompact_closedBall 0 b2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  have hA2o_open : IsOpen A2o :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hae_2o : (A2o : Set ℂ) =ᵐ[volume] A2 := by
    have hsub : A2o ⊆ A2 := fun w hw => ⟨hw.1, hw.2.le⟩
    have hd : A2 \ A2o ⊆ Metric.sphere (0 : ℂ) b2 := fun w hw => by
      simpa [Metric.mem_sphere] using le_antisymm hw.1.2 (not_lt.mp fun h => hw.2 ⟨hw.1.1, h⟩)
    exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 b2)⟩
  have hae_2k : (A2 : Set ℂ) =ᵐ[volume] A2k := by
    have hsub : A2 ⊆ A2k := fun w hw => ⟨hw.1.le, hw.2⟩
    have hd : A2k \ A2 ⊆ Metric.sphere (0 : ℂ) a2 := fun w hw => by
      simpa [Metric.mem_sphere] using le_antisymm (not_lt.mp fun h => hw.2 ⟨h, hw.1.2⟩) hw.1.1
    exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 a2)⟩
  have hp_cd : ContDiff ℝ smTop p_fn := hP.comp (contDiff_smProj t)
  have hp1_all : ∀ w, ‖p_fn w‖ ≤ 1 := fun w => hP1 _ ((smProj_norm_le ht_pos.le w).trans (le_max_left _ _))
  have hp_sq_c : Continuous hp_sq := ((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)
  have hs2_cd : ContDiff ℝ smTop (colS2 σ t Q) :=
    contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  let r_fn : ℂ → ℂ := fun w => regRet Q α (p_fn w)
  have hr_cd : ContDiff ℝ smTop r_fn := (contDiff_regRet hQ_pos hαn).comp hp_cd
  let h2_fn : ℂ → ℂ := fun w => (colS2 σ t Q w : ℂ) * p_fn w + ((1 - colS2 σ t Q w : ℝ) : ℂ) * r_fn w
  have hh2_cd : ContDiff ℝ smTop h2_fn :=
    ((Complex.ofRealCLM.contDiff.comp hs2_cd).mul hp_cd).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs2_cd)).mul hr_cd)
  have heq2 : ∀ w ∈ A2o, pgDens Q (collarP σ P t Q δ α) w = pgDens Q h2_fn w := fun w hw => by
    have hev : collarP σ P t Q δ α =ᶠ[𝓝 w] h2_fn :=
      Filter.eventually_of_mem (hA2o_open.mem_nhds hw) fun z hz => by
        have hsn : smNorm' z = ‖z‖ := smNorm'_eq_norm (by linarith only [ha2_bd.2.1, hz.1])
        have hs1 : colS1 σ t Q z = 0 := by
          apply ramp_zero_of_nonpos; rw [hsn]
          rcases hσ with h | h
          · obtain ⟨_, hb2⟩ := h_ep.1 h
            have hhi : ‖z‖ < t - 1 / Q := hb2 ▸ hz.2
            subst h; nlinarith only [hhi, hQ_pos]
          · obtain ⟨ha2, _⟩ := h_ep.2 h
            have hlo : t + 1 / Q < ‖z‖ := ha2 ▸ hz.1
            subst h
            have hrew : Q * (-1 : ℝ) * (‖z‖ - (t - (-1 : ℝ) / Q)) = -Q * (‖z‖ - (t + 1 / Q)) := by ring
            rw [hrew]; nlinarith only [hlo, hQ_pos]
        have hu : colU σ t Q δ z = 0 := by
          dsimp [colU]; rw [sub_eq_zero, eq_comm]; apply ramp_one_of_ge_one; rw [hsn]
          rcases hσ with h | h
          · obtain ⟨ha2, _⟩ := h_ep.1 h
            have hlo : t - 2 / Q < ‖z‖ := ha2 ▸ hz.1
            subst h
            have hrew : (1 : ℝ) / δ * (‖z‖ - (t - 2 * 1 / Q - 1 * δ)) = 1 + (‖z‖ - (t - 2 / Q)) / δ := by
              field_simp [hδ.ne']; ring
            rw [hrew]; linarith only [div_pos (sub_pos.mpr hlo) hδ]
          · obtain ⟨_, hb2⟩ := h_ep.2 h
            have hhi : ‖z‖ < t + 2 / Q := hb2 ▸ hz.2
            subst h
            have hrew : (-1 : ℝ) / δ * (‖z‖ - (t - 2 * (-1 : ℝ) / Q - (-1 : ℝ) * δ)) = 1 + ((t + 2 / Q) - ‖z‖) / δ := by
              field_simp [hδ.ne']; ring
            rw [hrew]; linarith only [div_pos (sub_pos.mpr hhi) hδ]
        dsimp [collarP, h2_fn, r_fn, p_fn]; rw [hs1, hu]; simp
    have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    have hx : cdx (collarP σ P t Q δ α) w = cdx h2_fn w :=
      (show (fun s : ℝ => collarP σ P t Q δ α (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => h2_fn (w + (s : ℂ)) from htx.eventually hev).deriv_eq
    have hy : cdy (collarP σ P t Q δ α) w = cdy h2_fn w :=
      (show (fun s : ℝ => collarP σ P t Q δ α (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => h2_fn (w + Complex.I * (s : ℂ)) from hty.eventually hev).deriv_eq
    dsimp [pgDens]; rw [hx, hy, hev.self_of_nhds]
  change ∫ w in A2, pgDens Q (collarP σ P t Q δ α) w ≤ _
  rw [setIntegral_congr_set hae_2o.symm, setIntegral_congr_fun hA2o_open.measurableSet heq2,
      setIntegral_congr_set hae_2o, setIntegral_congr_set hae_2k]
  have hα_mem : α ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by simpa [Metric.mem_closedBall] using hαn
  have hf2_i1a : IntegrableOn (fun w => 4 * hp_sq w) A2k :=
    (continuous_const.mul hp_sq_c).continuousOn.integrableOn_compact hA2k_cpct
  have hf2_i1b : IntegrableOn (fun w => (16 * C_r ^ 2 + 34) * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) A2k :=
    (continuous_const.mul ((continuous_const.sub (hp_cd.continuous.norm.pow 2)).pow 2)).continuousOn.integrableOn_compact hA2k_cpct
  have hf2_i1 : IntegrableOn (fun w => 4 * hp_sq w + (16 * C_r ^ 2 + 34) * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) A2k :=
    hf2_i1a.add hf2_i1b
  have hf2_i2 : IntegrableOn (fun w => 8 * (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖r_fn w‖ ^ 2) ^ 2)) A2k :=
    ((((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_const.prodMk hp_cd.continuous).continuousOn
      (fun _ _ => ⟨hα_mem, Set.mem_univ _⟩)).mul hp_sq_c.continuousOn).add
      (continuousOn_const.mul ((continuousOn_const.sub (hr_cd.continuous.norm.pow 2).continuousOn).pow 2))).const_mul 8 |>.integrableOn_compact hA2k_cpct
  let f2_dom : ℂ → ℝ := fun w =>
    (4 * hp_sq w + (16 * C_r ^ 2 + 34) * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) +
    8 * (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖r_fn w‖ ^ 2) ^ 2)
  have hmono2 : ∫ w in A2k, pgDens Q h2_fn w ≤ ∫ w in A2k, f2_dom w :=
    setIntegral_mono_on ((cont_pgDens hh2_cd).continuousOn.integrableOn_compact hA2k_cpct)
      (hf2_i1.add hf2_i2) hA2k_cpct.measurableSet fun w hw => by
        have hs2_m : colS2 σ t Q w ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
        have hr1 : ‖r_fn w‖ ≤ 1 := regRet_norm_le_one hαn _
        have hh2_1 : ‖h2_fn w‖ ≤ 1 := mix_norm_le_one_c hs2_m (hp1_all w) hr1
        have hmg := mix_grad_sq_le_c hs2_cd hp_cd hr_cd hs2_m (w := w)
        have hsg := smNorm_ramp_grad_sq_le (c := Q * σ) (b := t - 2 * σ / Q) hCr (ha2_bd.2.1.trans_le hw.1)
        have hc2 : (Q * σ) ^ 2 = Q ^ 2 := by rw [mul_pow, hσ2, mul_one]
        rw [hc2] at hsg
        have hdist : ‖p_fn w - r_fn w‖ ≤ 2 * (1 - ‖p_fn w‖ ^ 2) := by
          rw [norm_sub_rev]; exact regRet_dist_le hQ4 hαn (hp1_all w)
        have hdist2 : ‖p_fn w - r_fn w‖ ^ 2 ≤ 4 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hdist 2; linarith only [this]
        have hr_grad : ‖cdx r_fn w‖ ^ 2 + ‖cdy r_fn w‖ ^ 2 ≤ 2 * ‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w := by
          have hcdx_r : ‖cdx r_fn w‖ ≤ ‖fderiv ℝ (regRet Q α) (p_fn w)‖ * ‖cdx p_fn w‖ := by
            have h1 := ((contDiff_regRet hQ_pos hαn).differentiable smTop_ne_zero (p_fn w)).hasFDerivAt
            have h2 := hasDerivAt_cdx_c (hp_cd.differentiable smTop_ne_zero w)
            have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa only [Complex.ofReal_zero, add_zero] using h1) h2
            have hd : cdx r_fn w = fderiv ℝ (regRet Q α) (p_fn w) (cdx p_fn w) := hc.deriv
            rw [hd]; exact ContinuousLinearMap.le_opNorm _ _
          have hcdy_r : ‖cdy r_fn w‖ ≤ ‖fderiv ℝ (regRet Q α) (p_fn w)‖ * ‖cdy p_fn w‖ := by
            have h1 := ((contDiff_regRet hQ_pos hαn).differentiable smTop_ne_zero (p_fn w)).hasFDerivAt
            have h2 := hasDerivAt_cdy_c (hp_cd.differentiable smTop_ne_zero w)
            have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h1) h2
            have hd : cdy r_fn w = fderiv ℝ (regRet Q α) (p_fn w) (cdy p_fn w) := hc.deriv
            rw [hd]; exact ContinuousLinearMap.le_opNorm _ _
          have hx2 := pow_le_pow_left₀ (norm_nonneg _) hcdx_r 2
          have hy2 := pow_le_pow_left₀ (norm_nonneg _) hcdy_r 2
          rw [mul_pow] at hx2 hy2
          dsimp [hp_sq]; nlinarith only [hx2, hy2, sq_nonneg (‖fderiv ℝ (regRet Q α) (p_fn w)‖ * ‖cdx p_fn w‖),
            sq_nonneg (‖fderiv ℝ (regRet Q α) (p_fn w)‖ * ‖cdy p_fn w‖)]
        have hpot : Q ^ 2 * (1 - ‖h2_fn w‖ ^ 2) ^ 2 ≤ 8 * Q ^ 2 * ‖h2_fn w - p_fn w‖ ^ 2 + 2 * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by
          have := one_sub_norm_sq_diff_c hh2_1 (hp1_all w)
          have hq := mul_le_mul_of_nonneg_left this (sq_nonneg Q); linarith only [hq]
        have hdiff_h : ‖h2_fn w - p_fn w‖ ^ 2 ≤ ‖p_fn w - r_fn w‖ ^ 2 := by
          have hle : ‖h2_fn w - p_fn w‖ ≤ ‖p_fn w - r_fn w‖ := by
            have heq : h2_fn w - p_fn w = -(((1 - colS2 σ t Q w : ℝ) : ℂ) * (p_fn w - r_fn w)) := by
              dsimp [h2_fn]; push_cast; ring
            rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs2_m.2)]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hs2_m.1])
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hsg_mul : (dx (colS2 σ t Q) w ^ 2 + dy (colS2 σ t Q) w ^ 2) * ‖p_fn w - r_fn w‖ ^ 2 ≤
            C_r ^ 2 * Q ^ 2 * ‖p_fn w - r_fn w‖ ^ 2 := mul_le_mul_of_nonneg_right hsg (sq_nonneg _)
        have hq_dist : Q ^ 2 * ‖p_fn w - r_fn w‖ ^ 2 ≤ 4 * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by
          nlinarith only [hdist2, sq_nonneg Q]
        have hcr_dist : C_r ^ 2 * Q ^ 2 * ‖p_fn w - r_fn w‖ ^ 2 ≤ 4 * C_r ^ 2 * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by
          nlinarith only [hq_dist, sq_nonneg C_r]
        have hq_diff : Q ^ 2 * ‖h2_fn w - p_fn w‖ ^ 2 ≤ 4 * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by
          nlinarith only [hdiff_h, hq_dist, sq_nonneg Q]
        dsimp only [pgDens, f2_dom, hp_sq] at hmg hr_grad ⊢
        nlinarith only [hmg, hr_grad, hpot, hq_diff, hcr_dist, hsg_mul, sq_nonneg Q,
          sq_nonneg (1 - ‖r_fn w‖ ^ 2), sq_nonneg C_r]
  obtain ⟨hA2_p, hA2_pot, _⟩ := collar_proj_ann_bounds hP hQ_pos ht ha2_bd.2.1 ha2_bd.1 ha2_bd.2.2.1 ha2_bd.2.2.2.1 hft
  rw [ha2_bd.2.2.2.2] at hA2_p hA2_pot
  dsimp only [f2_dom] at hmono2
  rw [integral_add hf2_i1 hf2_i2, integral_add hf2_i1a hf2_i1b,
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono2
  rw [integral_const_mul] at hA2_pot
  have hpot_mul := mul_le_mul_of_nonneg_left hA2_pot (by positivity : 0 ≤ 16 * C_r ^ 2 + 34)
  change ∫ w in A2k, pgDens Q h2_fn w ≤ (100 + 32 * C_r ^ 2) * M / Q +
    8 * ∫ w in A2k, (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖r_fn w‖ ^ 2) ^ 2)
  linarith only [hmono2, hA2_p, hpot_mul,
    show (16 * C_r ^ 2 + 34) * (Q ^ 2 * ∫ w in A2k, (1 - ‖p_fn w‖ ^ 2) ^ 2) =
      (16 * C_r ^ 2 + 34) * Q ^ 2 * ∫ w in A2k, (1 - ‖p_fn w‖ ^ 2) ^ 2 by ring,
    show 4 * (8 * (1 / Q) * M) + (16 * C_r ^ 2 + 34) * (2 * (1 / Q) * M) = (100 + 32 * C_r ^ 2) * M / Q by ring]

/-- Annulus 3 energy bound for `collarP` in terms of `regRet` derivative and potential on `A3k`. -/
private lemma collar_a3_bound {P : ℂ → ℂ} {C_r σ t Q δ : ℝ}
    (hQ : 16 ≤ Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r) (hσ : σ = 1 ∨ σ = -1)
    (hP : ContDiff ℝ smTop P) (ht : 3 / 4 ≤ t) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (hP1 : ∀ w, ‖w‖ ≤ max t (t - σ * (2 / Q + δ)) → ‖P w‖ ≤ 1)
    {α : ℂ} (hαn : ‖α‖ ≤ 1 / 4) :
    let a3 := min (t - 2 * σ / Q) (t - σ * (2 / Q + δ))
    let b3 := max (t - 2 * σ / Q) (t - σ * (2 / Q + δ))
    let p_fn : ℂ → ℂ := fun w => P (smProj t w)
    let hp_sq : ℂ → ℝ := fun w => ‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2
    let q_fn : ℂ → ℂ := fun w => ((1 - colU σ t Q δ w : ℝ) : ℂ) * p_fn w + (colU σ t Q δ w : ℂ)
    let hq_bd : ℂ → ℝ := fun w => 4 * hp_sq w + 16 * C_r ^ 2 / δ ^ 2
    ∫ w in {w : ℂ | a3 < ‖w‖ ∧ ‖w‖ ≤ b3}, pgDens Q (collarP σ P t Q δ α) w ≤
      ∫ w in {w : ℂ | a3 ≤ ‖w‖ ∧ ‖w‖ ≤ b3},
        (‖fderiv ℝ (regRet Q α) (q_fn w)‖ ^ 2 * hq_bd w + Q ^ 2 * (1 - ‖regRet Q α (q_fn w)‖ ^ 2) ^ 2) := by
  intro a3 b3 p_fn hp_sq q_fn hq_bd
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have ht_pos : 0 < t := by linarith only [ht]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1Q : 1 / Q ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have h1Q_pos : (0 : ℝ) < 1 / Q := by positivity
  have h2Q_eq : 2 / Q = 2 * (1 / Q) := by ring
  have h_ep : (σ = 1 → a3 = t - 2 / Q - δ ∧ b3 = t - 2 / Q) ∧ (σ = -1 → a3 = t + 2 / Q ∧ b3 = t + 2 / Q + δ) := by
    constructor <;> intro h <;> subst h
    · have h1 : t - 1 * (2 / Q + δ) = t - 2 / Q - δ := by ring
      have h2 : t - 2 * 1 / Q = t - 2 / Q := by ring
      dsimp only [a3, b3]; rw [h1, h2]
      exact ⟨min_eq_right (by linarith only [hδ]), max_eq_left (by linarith only [hδ])⟩
    · have h1 : t - (-1 : ℝ) * (2 / Q + δ) = t + 2 / Q + δ := by ring
      have h2 : t - 2 * (-1 : ℝ) / Q = t + 2 / Q := by ring
      dsimp only [a3, b3]; rw [h1, h2]
      exact ⟨min_eq_left (by linarith only [hδ]), max_eq_right (by linarith only [hδ])⟩
  have ha3_38 : 3 / 8 < a3 := by
    rcases hσ with h | h
    · obtain ⟨ha, _⟩ := h_ep.1 h; rw [ha]; linarith only [ht, h1Q, h2Q_eq, hδ_le]
    · obtain ⟨ha, _⟩ := h_ep.2 h; rw [ha]; linarith only [ht, h1Q_pos, h2Q_eq]
  let A3 : Set ℂ := {w : ℂ | a3 < ‖w‖ ∧ ‖w‖ ≤ b3}
  let A3k : Set ℂ := {w : ℂ | a3 ≤ ‖w‖ ∧ ‖w‖ ≤ b3}
  let A3o : Set ℂ := {w : ℂ | a3 < ‖w‖ ∧ ‖w‖ < b3}
  have hA3k_cpct : IsCompact A3k := (isCompact_closedBall 0 b3).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  have hA3o_open : IsOpen A3o :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hae_3o : (A3o : Set ℂ) =ᵐ[volume] A3 := by
    have hsub : A3o ⊆ A3 := fun w hw => ⟨hw.1, hw.2.le⟩
    have hd : A3 \ A3o ⊆ Metric.sphere (0 : ℂ) b3 := fun w hw => by
      simpa [Metric.mem_sphere] using le_antisymm hw.1.2 (not_lt.mp fun h => hw.2 ⟨hw.1.1, h⟩)
    exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 b3)⟩
  have hae_3k : (A3 : Set ℂ) =ᵐ[volume] A3k := by
    have hsub : A3 ⊆ A3k := fun w hw => ⟨hw.1.le, hw.2⟩
    have hd : A3k \ A3 ⊆ Metric.sphere (0 : ℂ) a3 := fun w hw => by
      simpa [Metric.mem_sphere] using le_antisymm (not_lt.mp fun h => hw.2 ⟨h, hw.1.2⟩) hw.1.1
    exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 a3)⟩
  have hp_cd : ContDiff ℝ smTop p_fn := hP.comp (contDiff_smProj t)
  have hp1_all : ∀ w, ‖p_fn w‖ ≤ 1 := fun w => hP1 _ ((smProj_norm_le ht_pos.le w).trans (le_max_left _ _))
  have hp_sq_c : Continuous hp_sq := ((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)
  have hu_cd : ContDiff ℝ smTop (colU σ t Q δ) :=
    contDiff_const.sub (contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const)))
  have hq_cd : ContDiff ℝ smTop q_fn :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hu_cd)).mul hp_cd).add (Complex.ofRealCLM.contDiff.comp hu_cd)
  have hq_bd_c : Continuous hq_bd := (continuous_const.mul hp_sq_c).add continuous_const
  let r3_fn : ℂ → ℂ := fun w => regRet Q α (q_fn w)
  have hr3_cd : ContDiff ℝ smTop r3_fn := (contDiff_regRet hQ_pos hαn).comp hq_cd
  have heq3 : ∀ w ∈ A3o, pgDens Q (collarP σ P t Q δ α) w = pgDens Q r3_fn w := fun w hw => by
    have hev : collarP σ P t Q δ α =ᶠ[𝓝 w] r3_fn :=
      Filter.eventually_of_mem (hA3o_open.mem_nhds hw) fun z hz => by
        have hsn : smNorm' z = ‖z‖ := smNorm'_eq_norm (by linarith only [ha3_38, hz.1])
        have hs1 : colS1 σ t Q z = 0 := by
          apply ramp_zero_of_nonpos; rw [hsn]
          rcases hσ with h | h
          · obtain ⟨_, hb3⟩ := h_ep.1 h
            have hhi : ‖z‖ < t - 2 / Q := hb3 ▸ hz.2
            subst h; nlinarith only [hhi, hQ_pos, h1Q_pos, h2Q_eq]
          · obtain ⟨ha3, _⟩ := h_ep.2 h
            have hlo : t + 2 / Q < ‖z‖ := ha3 ▸ hz.1
            subst h
            have hrew : Q * (-1 : ℝ) * (‖z‖ - (t - (-1 : ℝ) / Q)) = -Q * (‖z‖ - (t + 1 / Q)) := by ring
            rw [hrew]; nlinarith only [hlo, hQ_pos, h1Q_pos, h2Q_eq]
        have hs2 : colS2 σ t Q z = 0 := by
          apply ramp_zero_of_nonpos; rw [hsn]
          rcases hσ with h | h
          · obtain ⟨_, hb3⟩ := h_ep.1 h
            have hhi : ‖z‖ < t - 2 / Q := hb3 ▸ hz.2
            subst h; nlinarith only [hhi, hQ_pos]
          · obtain ⟨ha3, _⟩ := h_ep.2 h
            have hlo : t + 2 / Q < ‖z‖ := ha3 ▸ hz.1
            subst h
            have hrew : Q * (-1 : ℝ) * (‖z‖ - (t - 2 * (-1 : ℝ) / Q)) = -Q * (‖z‖ - (t + 2 / Q)) := by ring
            rw [hrew]; nlinarith only [hlo, hQ_pos]
        dsimp [collarP, r3_fn, q_fn, p_fn]; rw [hs1, hs2]; simp
    have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    have hx : cdx (collarP σ P t Q δ α) w = cdx r3_fn w :=
      (show (fun s : ℝ => collarP σ P t Q δ α (w + (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => r3_fn (w + (s : ℂ)) from htx.eventually hev).deriv_eq
    have hy : cdy (collarP σ P t Q δ α) w = cdy r3_fn w :=
      (show (fun s : ℝ => collarP σ P t Q δ α (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun s => r3_fn (w + Complex.I * (s : ℂ)) from hty.eventually hev).deriv_eq
    dsimp [pgDens]; rw [hx, hy, hev.self_of_nhds]
  change ∫ w in A3, pgDens Q (collarP σ P t Q δ α) w ≤ _
  rw [setIntegral_congr_set hae_3o.symm, setIntegral_congr_fun hA3o_open.measurableSet heq3,
      setIntegral_congr_set hae_3o, setIntegral_congr_set hae_3k]
  have hα_mem : α ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by simpa [Metric.mem_closedBall] using hαn
  have hg3_i : IntegrableOn (fun w => ‖fderiv ℝ (regRet Q α) (q_fn w)‖ ^ 2 * hq_bd w + Q ^ 2 * (1 - ‖r3_fn w‖ ^ 2) ^ 2) A3k :=
    ((((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_const.prodMk hq_cd.continuous).continuousOn
      (fun _ _ => ⟨hα_mem, Set.mem_univ _⟩)).mul hq_bd_c.continuousOn).add
      (continuousOn_const.mul ((continuousOn_const.sub (hr3_cd.continuous.norm.pow 2).continuousOn).pow 2))).integrableOn_compact hA3k_cpct
  exact setIntegral_mono_on ((cont_pgDens hr3_cd).continuousOn.integrableOn_compact hA3k_cpct)
    hg3_i hA3k_cpct.measurableSet fun w hw => by
      have hcdx_r : ‖cdx r3_fn w‖ ≤ ‖fderiv ℝ (regRet Q α) (q_fn w)‖ * ‖cdx q_fn w‖ := by
        have h1 := ((contDiff_regRet hQ_pos hαn).differentiable smTop_ne_zero (q_fn w)).hasFDerivAt
        have h2 := hasDerivAt_cdx_c (hq_cd.differentiable smTop_ne_zero w)
        have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa only [Complex.ofReal_zero, add_zero] using h1) h2
        have hd : cdx r3_fn w = fderiv ℝ (regRet Q α) (q_fn w) (cdx q_fn w) := hc.deriv
        rw [hd]; exact ContinuousLinearMap.le_opNorm _ _
      have hcdy_r : ‖cdy r3_fn w‖ ≤ ‖fderiv ℝ (regRet Q α) (q_fn w)‖ * ‖cdy q_fn w‖ := by
        have h1 := ((contDiff_regRet hQ_pos hαn).differentiable smTop_ne_zero (q_fn w)).hasFDerivAt
        have h2 := hasDerivAt_cdy_c (hq_cd.differentiable smTop_ne_zero w)
        have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h1) h2
        have hd : cdy r3_fn w = fderiv ℝ (regRet Q α) (q_fn w) (cdy q_fn w) := hc.deriv
        rw [hd]; exact ContinuousLinearMap.le_opNorm _ _
      have hq_grad : ‖cdx q_fn w‖ ^ 2 + ‖cdy q_fn w‖ ^ 2 ≤ hq_bd w := by
        let r_cut : ℂ → ℝ := fun z => ramp ((σ / δ) * (smNorm' z - (t - 2 * σ / Q - σ * δ)))
        have hr_cut_cd : ContDiff ℝ smTop r_cut :=
          contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
        have hr_m : r_cut w ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _
        have hq_eq : q_fn = fun z => (r_cut z : ℂ) * p_fn z + ((1 - r_cut z : ℝ) : ℂ) * (1 : ℂ) :=
          funext fun z => by dsimp [q_fn, colU, r_cut]; push_cast; ring
        have hmg := mix_grad_sq_le_c hr_cut_cd hp_cd (contDiff_const (c := (1 : ℂ))) hr_m (w := w)
        have hsg := smNorm_ramp_grad_sq_le (c := σ / δ) (b := t - 2 * σ / Q - σ * δ) hCr (ha3_38.trans_le hw.1)
        have hc2 : (σ / δ) ^ 2 = 1 / δ ^ 2 := by rw [div_pow, hσ2]
        rw [hc2] at hsg
        have hdiff : ‖p_fn w - 1‖ ^ 2 ≤ 4 := by
          have hle : ‖p_fn w - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hp1_all w, show ‖(1 : ℂ)‖ = 1 by simp])
          exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by norm_num)
        have h1x : cdx (fun _ : ℂ => (1 : ℂ)) w = 0 := deriv_const 0 1
        have h1y : cdy (fun _ : ℂ => (1 : ℂ)) w = 0 := deriv_const 0 1
        have hsg_mul : (dx r_cut w ^ 2 + dy r_cut w ^ 2) * ‖p_fn w - 1‖ ^ 2 ≤ 4 * C_r ^ 2 / δ ^ 2 := by
          calc (dx r_cut w ^ 2 + dy r_cut w ^ 2) * ‖p_fn w - 1‖ ^ 2
              ≤ (C_r ^ 2 * (1 / δ ^ 2)) * 4 := mul_le_mul hsg hdiff (sq_nonneg _) (by positivity)
            _ = 4 * C_r ^ 2 / δ ^ 2 := by ring
        rw [hq_eq]
        dsimp only [hq_bd, hp_sq]
        dsimp only at hmg
        rw [h1x, h1y, norm_zero, zero_pow (by norm_num), add_zero, mul_zero, add_zero] at hmg
        linarith only [hmg, hsg_mul, show 4 * (4 * C_r ^ 2 / δ ^ 2) = 16 * C_r ^ 2 / δ ^ 2 by ring]
      have hx2 := pow_le_pow_left₀ (norm_nonneg _) hcdx_r 2
      have hy2 := pow_le_pow_left₀ (norm_nonneg _) hcdy_r 2
      rw [mul_pow] at hx2 hy2
      have hgrad : ‖cdx r3_fn w‖ ^ 2 + ‖cdy r3_fn w‖ ^ 2 ≤ ‖fderiv ℝ (regRet Q α) (q_fn w)‖ ^ 2 * hq_bd w := by
        calc ‖cdx r3_fn w‖ ^ 2 + ‖cdy r3_fn w‖ ^ 2
            ≤ ‖fderiv ℝ (regRet Q α) (q_fn w)‖ ^ 2 * (‖cdx q_fn w‖ ^ 2 + ‖cdy q_fn w‖ ^ 2) := by linarith only [hx2, hy2]
          _ ≤ ‖fderiv ℝ (regRet Q α) (q_fn w)‖ ^ 2 * hq_bd w := mul_le_mul_of_nonneg_left hq_grad (sq_nonneg _)
      dsimp only [pgDens]; linarith only [hgrad]

/-- Main unified collar energy bound: given `P` on the collar boundary `t ≥ 3/4` with `16 ≤ Q`,
    `σ = 1 ∨ σ = -1`, `0 < δ ≤ 1/16`, and boundary/strip bounds controlled by `M > 0`,
    there exists `α ∈ closedBall 0 (1/4)` such that `P_fill = collarP σ P t Q δ α` has total
    collar energy `≤ C_col * ((log Q / Q + δ * log Q) * M + (t / δ) * log Q + t * log Q)`! -/
lemma collarP_energy_bound {C_r : ℝ} (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r) :
    ∃ C_col : ℝ, 1 ≤ C_col ∧
      ∀ {Q σ t δ M : ℝ} {P : ℂ → ℂ},
        16 ≤ Q → (σ = 1 ∨ σ = -1) → 3 / 4 ≤ t → 0 < δ → δ ≤ 1 / 16 → 0 < M →
        ContDiff ℝ smTop P →
        (∀ w, ‖w‖ ≤ max t (t - σ * (2 / Q + δ)) → ‖P w‖ ≤ 1) →
        t * (∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (t, θ))) ≤ M →
        t * (∫ s in (min t (t - σ / Q))..(max t (t - σ / Q)),
          ∫ θ in (-Real.pi)..Real.pi, pgDens Q P (Complex.polarCoord.symm (s, θ))) ≤ M / Q →
        ∃ α ∈ Metric.closedBall (0 : ℂ) (1 / 4),
          ∫ w in {w : ℂ | min t (t - σ * (2 / Q + δ)) < ‖w‖ ∧ ‖w‖ ≤ max t (t - σ * (2 / Q + δ))},
            pgDens Q (collarP σ P t Q δ α) w ≤
            C_col * ((Real.log Q / Q + δ * Real.log Q) * M + (t / δ) * Real.log Q + t * Real.log Q) := by
  let K_R : ℝ := 3 * C_r * Real.sqrt 2 + 16
  let C_L : ℝ := 128 * K_R ^ 2
  let C_col : ℝ := max 1 (200 + 80 * C_r ^ 2 + 640 * C_L + 1024 * Real.pi * C_r ^ 2 * C_L + 256 * Real.pi * C_L)
  refine ⟨C_col, le_max_left _ _, ?_⟩
  intro Q σ t δ M P hQ hσ ht hδ hδ_le hM_pos hP hP1 hft hcol
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hQ4 : 4 ≤ Q := by linarith only [hQ]
  have ht_pos : 0 < t := by linarith only [ht]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlog4 : 1 < Real.log 4 := by
    have h2 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
    exact (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) h2
  have hlog_gt1 : 1 < Real.log Q := lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) hQ4)
  have hlog_pos : 0 < Real.log Q := by linarith only [hlog_gt1]
  have h1Q : 1 / Q ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
  have h1Q_pos : (0 : ℝ) < 1 / Q := by positivity
  have h2Q_eq : 2 / Q = 2 * (1 / Q) := by ring
  -- Define endpoints of the 3 annuli A1, A2, A3 uniformly for `σ = ±1`!
  let a1 := min t (t - σ / Q); let b1 := max t (t - σ / Q)
  let a2 := min (t - σ / Q) (t - 2 * σ / Q); let b2 := max (t - σ / Q) (t - 2 * σ / Q)
  let a3 := min (t - 2 * σ / Q) (t - σ * (2 / Q + δ)); let b3 := max (t - 2 * σ / Q) (t - σ * (2 / Q + δ))
  let r_min := min t (t - σ * (2 / Q + δ)); let r_max := max t (t - σ * (2 / Q + δ))
  have h_out : σ = 1 →
      r_min = t - 2 / Q - δ ∧ r_max = t ∧ a1 = t - 1 / Q ∧ b1 = t ∧
      a2 = t - 2 / Q ∧ b2 = t - 1 / Q ∧ a3 = t - 2 / Q - δ ∧ b3 = t - 2 / Q := by
    intro h; subst h
    have h1 : t - 1 * (2 / Q + δ) = t - 2 / Q - δ := by ring
    have h2 : t - 2 * 1 / Q = t - 2 / Q := by ring
    dsimp only [r_min, r_max, a1, b1, a2, b2, a3, b3]; rw [h1, h2]
    refine ⟨min_eq_right ?_, max_eq_left ?_, min_eq_right ?_, max_eq_left ?_,
            min_eq_right ?_, max_eq_left ?_, min_eq_right ?_, max_eq_left ?_⟩ <;>
      linarith only [hδ, h1Q_pos, h2Q_eq]
  have h_in : σ = -1 →
      r_min = t ∧ r_max = t + 2 / Q + δ ∧ a1 = t ∧ b1 = t + 1 / Q ∧
      a2 = t + 1 / Q ∧ b2 = t + 2 / Q ∧ a3 = t + 2 / Q ∧ b3 = t + 2 / Q + δ := by
    intro h; subst h
    have h0 : t - (-1 : ℝ) / Q = t + 1 / Q := by ring
    have h1 : t - (-1 : ℝ) * (2 / Q + δ) = t + 2 / Q + δ := by ring
    have h2 : t - 2 * (-1 : ℝ) / Q = t + 2 / Q := by ring
    dsimp only [r_min, r_max, a1, b1, a2, b2, a3, b3]; rw [h0, h1, h2]
    refine ⟨min_eq_left ?_, max_eq_right ?_, min_eq_left ?_, max_eq_right ?_,
            min_eq_left ?_, max_eq_right ?_, min_eq_left ?_, max_eq_right ?_⟩ <;>
      linarith only [hδ, h1Q_pos, h2Q_eq]
  have hr_bounds : t / 2 ≤ r_min ∧ r_max ≤ 2 * t ∧ 3 / 8 < r_min := by
    rcases hσ with h | h
    · obtain ⟨hr1, hr2, _⟩ := h_out h; rw [hr1, hr2]
      exact ⟨by linarith only [ht, h1Q, h2Q_eq, hδ_le], by linarith only [ht], by linarith only [ht, h1Q, h2Q_eq, hδ_le]⟩
    · obtain ⟨hr1, hr2, _⟩ := h_in h; rw [hr1, hr2]
      exact ⟨by linarith only [ht], by linarith only [ht, h1Q, h2Q_eq, hδ_le], by linarith only [ht]⟩
  have ha2_bd : r_min ≤ a2 ∧ a2 ≤ b2 ∧ b2 ≤ r_max ∧ b2 - a2 = 1 / Q := by
    rcases hσ with h | h
    · obtain ⟨hr1, hr2, _, _, ha2, hb2, _⟩ := h_out h; rw [hr1, hr2, ha2, hb2]
      exact ⟨by linarith only [hδ], by linarith only [h1Q_pos, h2Q_eq], by linarith only [h1Q_pos], by ring⟩
    · obtain ⟨hr1, hr2, _, _, ha2, hb2, _⟩ := h_in h; rw [hr1, hr2, ha2, hb2]
      exact ⟨by linarith only [h1Q_pos], by linarith only [h1Q_pos, h2Q_eq], by linarith only [hδ], by ring⟩
  have ha3_bd : r_min ≤ a3 ∧ a3 ≤ b3 ∧ b3 ≤ r_max ∧ b3 - a3 = δ := by
    rcases hσ with h | h
    · obtain ⟨hr1, hr2, _, _, _, _, ha3, hb3⟩ := h_out h; rw [hr1, hr2, ha3, hb3]
      exact ⟨by linarith only [], by linarith only [hδ], by linarith only [h1Q_pos, h2Q_eq], by ring⟩
    · obtain ⟨hr1, hr2, _, _, _, _, ha3, hb3⟩ := h_in h; rw [hr1, hr2, ha3, hb3]
      exact ⟨by linarith only [h1Q_pos, h2Q_eq], by linarith only [hδ], by linarith only [], by ring⟩
  let A_tot : Set ℂ := {w : ℂ | r_min < ‖w‖ ∧ ‖w‖ ≤ r_max}
  let A1 : Set ℂ := {w : ℂ | a1 < ‖w‖ ∧ ‖w‖ ≤ b1}
  let A2 : Set ℂ := {w : ℂ | a2 < ‖w‖ ∧ ‖w‖ ≤ b2}
  let A3 : Set ℂ := {w : ℂ | a3 < ‖w‖ ∧ ‖w‖ ≤ b3}
  let A2k : Set ℂ := {w : ℂ | a2 ≤ ‖w‖ ∧ ‖w‖ ≤ b2}
  let A3k : Set ℂ := {w : ℂ | a3 ≤ ‖w‖ ∧ ‖w‖ ≤ b3}
  have hA2k_cpct : IsCompact A2k := (isCompact_closedBall 0 b2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  have hA3k_cpct : IsCompact A3k := (isCompact_closedBall 0 b3).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  -- Annulus 1 bound (holds for every `α`).
  have hP1_a1 : ∀ w, ‖w‖ ≤ max t (t - σ / Q) → ‖P w‖ ≤ 1 := fun w hw => by
    refine hP1 w (hw.trans ?_)
    change b1 ≤ r_max
    rcases hσ with h | h
    · obtain ⟨_, hr2, _, hb1, _⟩ := h_out h; rw [hb1, hr2]
    · obtain ⟨_, hr2, _, hb1, _⟩ := h_in h; rw [hb1, hr2]; linarith only [hδ, h1Q_pos, h2Q_eq]
  have hA1_bd : ∀ α : ℂ, ∫ w in A1, pgDens Q (collarP σ P t Q δ α) w ≤ (56 + 8 * C_r ^ 2) * M / Q :=
    fun α => collar_a1_bound hQ hCr hσ hP ht hM_pos hP1_a1 hft hcol
  -- Projected map `p_fn` and linear homotopy `q_fn`!
  let p_fn : ℂ → ℂ := fun w => P (smProj t w)
  have hp_cd : ContDiff ℝ smTop p_fn := hP.comp (contDiff_smProj t)
  have hp1_all : ∀ w, ‖p_fn w‖ ≤ 1 := fun w => hP1 _ ((smProj_norm_le ht_pos.le w).trans (le_max_left _ _))
  let hp_sq : ℂ → ℝ := fun w => ‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2
  have hp_sq_c : Continuous hp_sq := ((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)
  have hu_cd : ContDiff ℝ smTop (colU σ t Q δ) :=
    contDiff_const.sub (contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const)))
  have hs2_cd : ContDiff ℝ smTop (colS2 σ t Q) :=
    contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  let q_fn : ℂ → ℂ := fun w => ((1 - colU σ t Q δ w : ℝ) : ℂ) * p_fn w + (colU σ t Q δ w : ℂ)
  have hq_cd : ContDiff ℝ smTop q_fn :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hu_cd)).mul hp_cd).add (Complex.ofRealCLM.contDiff.comp hu_cd)
  have hq1_all : ∀ w, ‖q_fn w‖ ≤ 1 := fun w => by
    have hr := ramp_mem_Icc ((σ / δ) * (smNorm' w - (t - 2 * σ / Q - σ * δ)))
    have hm : 1 - colU σ t Q δ w ∈ Set.Icc (0 : ℝ) 1 := by dsimp [colU]; exact ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
    simpa [q_fn] using mix_norm_le_one_c hm (hp1_all w) (by simp : ‖(1 : ℂ)‖ ≤ 1)
  -- Projected bounds on `A2k` and `A3k`.
  obtain ⟨hA2_p, hA2_pot, hA2_v⟩ := collar_proj_ann_bounds hP hQ_pos ht
    (hr_bounds.2.2.trans_le ha2_bd.1) (hr_bounds.1.trans ha2_bd.1) ha2_bd.2.1 (ha2_bd.2.2.1.trans hr_bounds.2.1) hft
  obtain ⟨hA3_p, _, hA3_v⟩ := collar_proj_ann_bounds hP hQ_pos ht
    (hr_bounds.2.2.trans_le ha3_bd.1) (hr_bounds.1.trans ha3_bd.1) ha3_bd.2.1 (ha3_bd.2.2.1.trans hr_bounds.2.1) hft
  rw [ha2_bd.2.2.2] at hA2_p hA2_pot hA2_v
  rw [ha3_bd.2.2.2] at hA3_p hA3_v
  -- Dominating `α`-dependent functions `G2, G3` on `B = closedBall 0 (1/4)`!
  let B : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 4)
  have hB : IsCompact B := isCompact_closedBall 0 (1 / 4)
  let hq_bd : ℂ → ℝ := fun w => 4 * hp_sq w + 16 * C_r ^ 2 / δ ^ 2
  have hq_bd_c : Continuous hq_bd := (continuous_const.mul hp_sq_c).add continuous_const
  let G2 : ℂ → ℝ := fun α => 8 * ∫ w in A2k, (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖regRet Q α (p_fn w)‖ ^ 2) ^ 2)
  let G3 : ℂ → ℝ := fun α => ∫ w in A3k, (‖fderiv ℝ (regRet Q α) (q_fn w)‖ ^ 2 * hq_bd w + Q ^ 2 * (1 - ‖regRet Q α (q_fn w)‖ ^ 2) ^ 2)
  have hG2_i : IntegrableOn G2 B := by
    let F : ℂ × ℂ → ℝ := fun p => ‖fderiv ℝ (regRet Q p.1) (p_fn p.2)‖ ^ 2 * hp_sq p.2 + Q ^ 2 * (1 - ‖regRet Q p.1 (p_fn p.2)‖ ^ 2) ^ 2
    have hmap : Set.MapsTo (fun p : ℂ × ℂ => (p.1, p_fn p.2)) (B ×ˢ A2k) (B ×ˢ Set.univ) := fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hFc : ContinuousOn F (B ×ˢ A2k) :=
      (((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_fst.prodMk (hp_cd.continuous.comp continuous_snd)).continuousOn hmap).mul
        (hp_sq_c.comp continuous_snd).continuousOn).add
        (continuousOn_const.mul ((continuousOn_const.sub (((contOn_regRet_joint hQ_pos).comp
          (continuous_fst.prodMk (hp_cd.continuous.comp continuous_snd)).continuousOn hmap).norm.pow 2)).pow 2))
    have hpi : Integrable F ((volume.restrict B).prod (volume.restrict A2k)) := by
      rw [Measure.prod_restrict]; exact hFc.integrableOn_compact (hB.prod hA2k_cpct)
    exact hpi.integral_prod_left.const_mul 8
  have hG3_i : IntegrableOn G3 B := by
    let F : ℂ × ℂ → ℝ := fun p => ‖fderiv ℝ (regRet Q p.1) (q_fn p.2)‖ ^ 2 * hq_bd p.2 + Q ^ 2 * (1 - ‖regRet Q p.1 (q_fn p.2)‖ ^ 2) ^ 2
    have hmap : Set.MapsTo (fun p : ℂ × ℂ => (p.1, q_fn p.2)) (B ×ˢ A3k) (B ×ˢ Set.univ) := fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hFc : ContinuousOn F (B ×ˢ A3k) :=
      (((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_fst.prodMk (hq_cd.continuous.comp continuous_snd)).continuousOn hmap).mul
        (hq_bd_c.comp continuous_snd).continuousOn).add
        (continuousOn_const.mul ((continuousOn_const.sub (((contOn_regRet_joint hQ_pos).comp
          (continuous_fst.prodMk (hq_cd.continuous.comp continuous_snd)).continuousOn hmap).norm.pow 2)).pow 2))
    have hpi : Integrable F ((volume.restrict B).prod (volume.restrict A3k)) := by
      rw [Measure.prod_restrict]; exact hFc.integrableOn_compact (hB.prod hA3k_cpct)
    exact hpi.integral_prod_left
  -- Average `G2 + G3` over `B = closedBall 0 (1/4)` via Fubini + `regRet_avg_bounds`!
  have hvol_B : (volume B).toReal = Real.pi / 16 := by
    dsimp [B]
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal]
    change (1 / 4 : ℝ) ^ 2 * Real.pi = Real.pi / 16; ring
  have havg_aux : ∀ {K : Set ℂ} {g : ℂ → ℂ} {w_fn : ℂ → ℝ},
      IsCompact K → ContDiff ℝ smTop g → (∀ w, ‖g w‖ ≤ 1) → Continuous w_fn → (∀ w, 0 ≤ w_fn w) →
      ∫ α in B, ∫ w in K, (‖fderiv ℝ (regRet Q α) (g w)‖ ^ 2 * w_fn w + Q ^ 2 * (1 - ‖regRet Q α (g w)‖ ^ 2) ^ 2) ≤
        (volume B).toReal * (C_L * Real.log Q * (∫ w in K, w_fn w) + C_L * (volume K).toReal) := by
    intro K g w_fn hK hg hg1 hw_c hw_nn
    let F : ℂ × ℂ → ℝ := fun p => ‖fderiv ℝ (regRet Q p.1) (g p.2)‖ ^ 2 * w_fn p.2 + Q ^ 2 * (1 - ‖regRet Q p.1 (g p.2)‖ ^ 2) ^ 2
    have hmap : Set.MapsTo (fun p : ℂ × ℂ => (p.1, g p.2)) (B ×ˢ K) (B ×ˢ Set.univ) := fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hFc : ContinuousOn F (B ×ˢ K) :=
      (((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_fst.prodMk (hg.continuous.comp continuous_snd)).continuousOn hmap).mul
        (hw_c.comp continuous_snd).continuousOn).add
        (continuousOn_const.mul ((continuousOn_const.sub (((contOn_regRet_joint hQ_pos).comp
          (continuous_fst.prodMk (hg.continuous.comp continuous_snd)).continuousOn hmap).norm.pow 2)).pow 2))
    have hpi : Integrable F ((volume.restrict B).prod (volume.restrict K)) := by
      rw [Measure.prod_restrict]; exact hFc.integrableOn_compact (hB.prod hK)
    rw [integral_integral_swap hpi]
    have hpt : ∀ w ∈ K, ∫ α in B, F (α, w) ≤ (volume B).toReal * (C_L * Real.log Q * w_fn w + C_L) := fun w _ => by
      obtain ⟨h1, h2⟩ := regRet_avg_bounds hQ4 hCr (hg1 w)
      have hB_i1 : IntegrableOn (fun α => ‖fderiv ℝ (regRet Q α) (g w)‖ ^ 2) B :=
        ((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun α hα => ⟨hα, Set.mem_univ _⟩)).integrableOn_compact hB
      have hB_i2 : IntegrableOn (fun α => Q ^ 2 * (1 - ‖regRet Q α (g w)‖ ^ 2) ^ 2) B :=
        (continuousOn_const.mul ((continuousOn_const.sub (((contOn_regRet_joint hQ_pos).comp
          (continuous_id.prodMk continuous_const).continuousOn (fun α hα => ⟨hα, Set.mem_univ _⟩)).norm.pow 2)).pow 2)).integrableOn_compact hB
      dsimp only [F]
      rw [integral_add (hB_i1.mul_const (w_fn w)) hB_i2, integral_mul_const]
      have h1' : ∫ α in B, ‖fderiv ℝ (regRet Q α) (g w)‖ ^ 2 ≤ (volume B).toReal * (C_L * Real.log Q) := by
        rw [hvol_B]; dsimp [C_L, K_R]; linarith only [h1, show Real.pi / 16 * (128 * (3 * C_r * Real.sqrt 2 + 16) ^ 2 * Real.log Q) =
          (3 * C_r * Real.sqrt 2 + 16) ^ 2 * (8 * Real.pi * Real.log Q) by ring]
      have h2' : ∫ α in B, Q ^ 2 * (1 - ‖regRet Q α (g w)‖ ^ 2) ^ 2 ≤ (volume B).toReal * C_L := by
        rw [hvol_B]; dsimp [C_L, K_R]
        have hkr : 16 ≤ (3 * C_r * Real.sqrt 2 + 16) ^ 2 := by
          have : 16 ≤ 3 * C_r * Real.sqrt 2 + 16 := by linarith only [show 0 ≤ 3 * C_r * Real.sqrt 2 by positivity]
          nlinarith only [this]
        have hpi_le : Real.pi ≤ Real.pi / 16 * (128 * (3 * C_r * Real.sqrt 2 + 16) ^ 2) := by
          nlinarith only [hkr, Real.pi_pos]
        exact h2.trans hpi_le
      have hm := mul_le_mul_of_nonneg_right h1' (hw_nn w)
      linarith only [hm, h2']
    have hi_a : IntegrableOn (fun w => C_L * Real.log Q * w_fn w) K :=
      (hw_c.continuousOn.integrableOn_compact hK).const_mul (C_L * Real.log Q)
    have hi_b : IntegrableOn (fun _ : ℂ => C_L) K := integrableOn_const hK.measure_lt_top.ne
    have hi_ab : IntegrableOn (fun w => C_L * Real.log Q * w_fn w + C_L) K := hi_a.add hi_b
    have hmono := setIntegral_mono_on hpi.integral_prod_right (hi_ab.const_mul (volume B).toReal)
      hK.measurableSet hpt
    rw [integral_const_mul, integral_add hi_a hi_b, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hmono
    linarith only [hmono, show (volume B).toReal * (C_L * Real.log Q * (∫ w in K, w_fn w) + (volume K).toReal * C_L) =
      (volume B).toReal * (C_L * Real.log Q * (∫ w in K, w_fn w) + C_L * (volume K).toReal) by ring]
  have hG2_avg : ∫ α in B, G2 α ≤
      (volume B).toReal * (64 * C_L * (Real.log Q / Q) * M + 32 * Real.pi * C_L * (t / Q)) := by
    have h := havg_aux hA2k_cpct hp_cd hp1_all hp_sq_c (fun _ => by dsimp [hp_sq]; positivity)
    dsimp [G2]; rw [integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 8)
    have h2 : 8 * (C_L * Real.log Q * (∫ w in A2k, hp_sq w) + C_L * (volume A2k).toReal) ≤
        64 * C_L * (Real.log Q / Q) * M + 32 * Real.pi * C_L * (t / Q) := by
      have ha := mul_le_mul_of_nonneg_left hA2_p (by positivity : 0 ≤ C_L * Real.log Q)
      have hb := mul_le_mul_of_nonneg_left hA2_v (by positivity : 0 ≤ C_L)
      linarith only [ha, hb,
        show C_L * Real.log Q * (8 * (1 / Q) * M) = 8 * C_L * (Real.log Q / Q) * M by ring,
        show C_L * (4 * Real.pi * t * (1 / Q)) = 4 * Real.pi * C_L * (t / Q) by ring]
    have hrew : 8 * ((volume B).toReal * (C_L * Real.log Q * (∫ w in A2k, hp_sq w) + C_L * (volume A2k).toReal)) =
        (volume B).toReal * (8 * (C_L * Real.log Q * (∫ w in A2k, hp_sq w) + C_L * (volume A2k).toReal)) := by ring
    exact (h1.trans_eq hrew).trans (mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg)
  have hG3_avg : ∫ α in B, G3 α ≤
      (volume B).toReal * (32 * C_L * (δ * Real.log Q) * M + 64 * Real.pi * C_r ^ 2 * C_L * (t / δ) * Real.log Q + 4 * Real.pi * C_L * t * δ) := by
    have h := havg_aux hA3k_cpct hq_cd hq1_all hq_bd_c (fun _ => by dsimp [hq_bd, hp_sq]; positivity)
    have hq_int : ∫ w in A3k, hq_bd w ≤ 32 * δ * M + 64 * Real.pi * C_r ^ 2 * (t / δ) := by
      dsimp [hq_bd]
      rw [integral_add ((hp_sq_c.continuousOn.integrableOn_compact hA3k_cpct).const_mul 4)
          (integrableOn_const hA3k_cpct.measure_lt_top.ne), integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
      have h1 := mul_le_mul_of_nonneg_right hA3_v (by positivity : 0 ≤ 16 * C_r ^ 2 / δ ^ 2)
      have h2 : 4 * Real.pi * t * δ * (16 * C_r ^ 2 / δ ^ 2) = 64 * Real.pi * C_r ^ 2 * (t / δ) := by
        field_simp [hδ.ne']; ring
      linarith only [hA3_p, h1, h2]
    have h2 : C_L * Real.log Q * (∫ w in A3k, hq_bd w) + C_L * (volume A3k).toReal ≤
        32 * C_L * (δ * Real.log Q) * M + 64 * Real.pi * C_r ^ 2 * C_L * (t / δ) * Real.log Q + 4 * Real.pi * C_L * t * δ := by
      have ha := mul_le_mul_of_nonneg_left hq_int (by positivity : 0 ≤ C_L * Real.log Q)
      have hb := mul_le_mul_of_nonneg_left hA3_v (by positivity : 0 ≤ C_L)
      linarith only [ha, hb,
        show C_L * Real.log Q * (32 * δ * M + 64 * Real.pi * C_r ^ 2 * (t / δ)) =
          32 * C_L * (δ * Real.log Q) * M + 64 * Real.pi * C_r ^ 2 * C_L * (t / δ) * Real.log Q by ring,
        show C_L * (4 * Real.pi * t * δ) = 4 * Real.pi * C_L * t * δ by ring]
    exact h.trans (mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg)
  -- Pick `α ∈ B` with `G2 α + G3 α ≤ avg` via `mq3_exists_le_avg`!
  let M_avg : ℝ :=
    64 * C_L * (Real.log Q / Q) * M + 32 * Real.pi * C_L * (t / Q) +
    (32 * C_L * (δ * Real.log Q) * M + 64 * Real.pi * C_r ^ 2 * C_L * (t / δ) * Real.log Q + 4 * Real.pi * C_L * t * δ)
  have hsum_avg : ∫ α in B, (G2 α + G3 α) ≤ M_avg * (Real.pi / 16) := by
    rw [integral_add hG2_i hG3_i]
    have h1 := add_le_add hG2_avg hG3_avg
    rw [hvol_B] at h1; linarith only [h1]
  obtain ⟨α, hα_mem, hα_bd⟩ := mq3_exists_le_avg (hG2_i.add hG3_i) hsum_avg
  have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα_mem
  refine ⟨α, hα_mem, ?_⟩
  -- Now bound `∫_{A2} pgDens (collarP α)` and `∫_{A3} pgDens (collarP α)` in terms of `G2 α`, `G3 α`, and deterministic terms!
  have hP_fill_cd := contDiff_collarP hP hQ_pos hαn (σ := σ) (t := t) (δ := δ)
  have hA2_bd : ∫ w in A2, pgDens Q (collarP σ P t Q δ α) w ≤ (100 + 32 * C_r ^ 2) * M / Q + G2 α :=
    collar_a2_bound hQ hCr hσ hP ht hδ hδ_le hP1 hft hαn
  have hA3_bd : ∫ w in A3, pgDens Q (collarP σ P t Q δ α) w ≤ G3 α :=
    collar_a3_bound hQ hCr hσ hP ht hδ hδ_le hP1 hαn
  -- Combine `A_tot = A1 ∪ A2 ∪ A3` (disjoint union) and simplify algebra!
  have hsplit_tot : ∫ w in A_tot, pgDens Q (collarP σ P t Q δ α) w =
      (∫ w in A1, pgDens Q (collarP σ P t Q δ α) w) +
      (∫ w in A2, pgDens Q (collarP σ P t Q δ α) w) +
      (∫ w in A3, pgDens Q (collarP σ P t Q δ α) w) := by
    have hI_all : ∀ s₁ s₂, s₁ ≤ s₂ → s₂ ≤ r_max →
        IntegrableOn (pgDens Q (collarP σ P t Q δ α)) {w : ℂ | s₁ < ‖w‖ ∧ ‖w‖ ≤ s₂} := fun s₁ s₂ _ hs2 =>
      ((cont_pgDens hP_fill_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 r_max)).mono_set
        fun w hw => by simpa [Metric.mem_closedBall] using hw.2.trans hs2
    have hmeas : ∀ s₁ s₂ : ℝ, MeasurableSet {w : ℂ | s₁ < ‖w‖ ∧ ‖w‖ ≤ s₂} := fun _ _ =>
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter (isClosed_le continuous_norm continuous_const).measurableSet
    rcases hσ with h | h
    · obtain ⟨hr1, hr2, ha1, hb1, ha2, hb2, ha3, hb3⟩ := h_out h
      have heq : A_tot = A3 ∪ A2 ∪ A1 := by
        ext w; dsimp only [A_tot, A1, A2, A3, Set.mem_union, Set.mem_ofPred_eq]
        rw [hr1, hr2, ha1, hb1, ha2, hb2, ha3, hb3]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hA : t - 1 / Q < ‖w‖
          · exact Or.inr ⟨hA, h2⟩
          · by_cases hB : t - 2 / Q < ‖w‖
            · exact Or.inl (Or.inr ⟨hB, not_lt.mp hA⟩)
            · exact Or.inl (Or.inl ⟨h1, not_lt.mp hB⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith only [h2, h1Q_pos, h2Q_eq]⟩
          · exact ⟨by linarith only [h1, hδ], by linarith only [h2, h1Q_pos]⟩
          · exact ⟨by linarith only [h1, hδ, h1Q_pos, h2Q_eq], h2⟩
      have hd32 : Disjoint A3 A2 := Set.disjoint_left.mpr fun w h3 h2 => by
        have h3' : ‖w‖ ≤ t - 2 / Q := hb3 ▸ h3.2
        have h2' : t - 2 / Q < ‖w‖ := ha2 ▸ h2.1
        linarith only [h3', h2']
      have hd321 : Disjoint (A3 ∪ A2) A1 := Set.disjoint_left.mpr fun w h32 h1 => by
        have h1' : t - 1 / Q < ‖w‖ := ha1 ▸ h1.1
        rcases h32 with h3 | h2
        · have h3' : ‖w‖ ≤ t - 2 / Q := hb3 ▸ h3.2; linarith only [h3', h1', h1Q_pos, h2Q_eq]
        · have h2' : ‖w‖ ≤ t - 1 / Q := hb2 ▸ h2.2; linarith only [h2', h1']
      have hb1_le : b1 ≤ r_max := by rw [hb1, hr2]
      rw [heq, setIntegral_union hd321 (hmeas a1 b1) ((hI_all a3 b3 ha3_bd.2.1 ha3_bd.2.2.1).union (hI_all a2 b2 ha2_bd.2.1 ha2_bd.2.2.1))
          (hI_all a1 b1 min_le_max hb1_le),
          setIntegral_union hd32 (hmeas a2 b2) (hI_all a3 b3 ha3_bd.2.1 ha3_bd.2.2.1) (hI_all a2 b2 ha2_bd.2.1 ha2_bd.2.2.1)]; ring
    · obtain ⟨hr1, hr2, ha1, hb1, ha2, hb2, ha3, hb3⟩ := h_in h
      have heq : A_tot = A1 ∪ A2 ∪ A3 := by
        ext w; dsimp only [A_tot, A1, A2, A3, Set.mem_union, Set.mem_ofPred_eq]
        rw [hr1, hr2, ha1, hb1, ha2, hb2, ha3, hb3]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hA : t + 2 / Q < ‖w‖
          · exact Or.inr ⟨hA, h2⟩
          · by_cases hB : t + 1 / Q < ‖w‖
            · exact Or.inl (Or.inr ⟨hB, not_lt.mp hA⟩)
            · exact Or.inl (Or.inl ⟨h1, not_lt.mp hB⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith only [h2, hδ, h1Q_pos, h2Q_eq]⟩
          · exact ⟨by linarith only [h1, h1Q_pos], by linarith only [h2, hδ]⟩
          · exact ⟨by linarith only [h1, h1Q_pos, h2Q_eq], h2⟩
      have hd12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun w h1 h2 => by
        have h1' : ‖w‖ ≤ t + 1 / Q := hb1 ▸ h1.2
        have h2' : t + 1 / Q < ‖w‖ := ha2 ▸ h2.1
        linarith only [h1', h2']
      have hd123 : Disjoint (A1 ∪ A2) A3 := Set.disjoint_left.mpr fun w h12 h3 => by
        have h3' : t + 2 / Q < ‖w‖ := ha3 ▸ h3.1
        rcases h12 with h1 | h2
        · have h1' : ‖w‖ ≤ t + 1 / Q := hb1 ▸ h1.2; linarith only [h1', h3', h1Q_pos, h2Q_eq]
        · have h2' : ‖w‖ ≤ t + 2 / Q := hb2 ▸ h2.2; linarith only [h2', h3']
      have hb1_le : b1 ≤ r_max := by rw [hb1, hr2]; linarith only [hδ, h1Q_pos, h2Q_eq]
      rw [heq, setIntegral_union hd123 (hmeas a3 b3) ((hI_all a1 b1 min_le_max hb1_le).union (hI_all a2 b2 ha2_bd.2.1 ha2_bd.2.2.1))
          (hI_all a3 b3 ha3_bd.2.1 ha3_bd.2.2.1),
          setIntegral_union hd12 (hmeas a2 b2) (hI_all a1 b1 min_le_max hb1_le) (hI_all a2 b2 ha2_bd.2.1 ha2_bd.2.2.1)]
  -- Final algebraic assembly!
  have hα_bd' : G2 α + G3 α ≤ M_avg := by
    dsimp [Pi.add_apply] at hα_bd
    have hmul : 16 / Real.pi * (M_avg * (Real.pi / 16)) = M_avg := by field_simp [Real.pi_pos.ne']
    linarith only [hα_bd, hmul]
  have htot : ∫ w in A_tot, pgDens Q (collarP σ P t Q δ α) w ≤
      (156 + 40 * C_r ^ 2) * M / Q + M_avg := by
    rw [hsplit_tot]
    have h1 := hA1_bd α
    have h2 := hA2_bd
    have h3 := hA3_bd
    linarith only [h1, h2, h3, hα_bd',
      show (56 + 8 * C_r ^ 2) * M / Q + (100 + 32 * C_r ^ 2) * M / Q = (156 + 40 * C_r ^ 2) * M / Q by ring]
  have hM_div : M / Q ≤ (Real.log Q / Q) * M := by
    rw [show (Real.log Q / Q) * M = Real.log Q * (M / Q) by ring]
    exact le_mul_of_one_le_left (by positivity) hlog_gt1.le
  have htQ : t / Q ≤ t * Real.log Q := by
    calc t / Q ≤ t * 1 := by rw [mul_one]; exact div_le_self ht_pos.le (by linarith only [hQ])
      _ ≤ t * Real.log Q := mul_le_mul_of_nonneg_left hlog_gt1.le ht_pos.le
  have htδ : t * δ ≤ t * Real.log Q :=
    mul_le_mul_of_nonneg_left (hδ_le.trans (by linarith only [hlog_gt1])) ht_pos.le
  have hCL_nn : 0 ≤ C_L := by positivity
  have hCcol_ge : 200 + 80 * C_r ^ 2 + 640 * C_L + 1024 * Real.pi * C_r ^ 2 * C_L + 256 * Real.pi * C_L ≤ C_col := le_max_right _ _
  have hCL_ge1 : 1 ≤ C_L := by
    dsimp [C_L, K_R]
    have hkr : 16 ≤ 3 * C_r * Real.sqrt 2 + 16 := by linarith only [show 0 ≤ 3 * C_r * Real.sqrt 2 by positivity]
    nlinarith only [hkr]
  have hfinal : (156 + 40 * C_r ^ 2) * M / Q + M_avg ≤
      C_col * ((Real.log Q / Q + δ * Real.log Q) * M + (t / δ) * Real.log Q + t * Real.log Q) := by
    have hA : (156 + 40 * C_r ^ 2) * M / Q + 64 * C_L * (Real.log Q / Q) * M ≤
        C_col * ((Real.log Q / Q) * M) := by
      have h1 : (156 + 40 * C_r ^ 2) * M / Q ≤ (156 + 40 * C_r ^ 2) * ((Real.log Q / Q) * M) := by
        rw [show (156 + 40 * C_r ^ 2) * M / Q = (156 + 40 * C_r ^ 2) * (M / Q) by ring]
        exact mul_le_mul_of_nonneg_left hM_div (by positivity)
      have h2 : 156 + 40 * C_r ^ 2 + 64 * C_L ≤ C_col := by
        have : 0 ≤ C_r ^ 2 := sq_nonneg C_r
        have : 0 ≤ Real.pi * C_r ^ 2 * C_L := by positivity
        have : 0 ≤ Real.pi * C_L := by positivity
        linarith only [hCcol_ge, hCL_ge1, ‹0 ≤ C_r ^ 2›, ‹0 ≤ Real.pi * C_r ^ 2 * C_L›, ‹0 ≤ Real.pi * C_L›]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (Real.log Q / Q) * M)
      linarith only [h1, h3]
    have hB : 32 * C_L * (δ * Real.log Q) * M ≤ C_col * ((δ * Real.log Q) * M) := by
      have h2 : 32 * C_L ≤ C_col := by
        have : 0 ≤ C_r ^ 2 := sq_nonneg C_r
        have : 0 ≤ Real.pi * C_r ^ 2 * C_L := by positivity
        have : 0 ≤ Real.pi * C_L := by positivity
        linarith only [hCcol_ge, hCL_nn, ‹0 ≤ C_r ^ 2›, ‹0 ≤ Real.pi * C_r ^ 2 * C_L›, ‹0 ≤ Real.pi * C_L›]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (δ * Real.log Q) * M)
      linarith only [h3]
    have hC : 64 * Real.pi * C_r ^ 2 * C_L * (t / δ) * Real.log Q ≤ C_col * ((t / δ) * Real.log Q) := by
      have h2 : 64 * Real.pi * C_r ^ 2 * C_L ≤ C_col := by
        have : 0 ≤ C_r ^ 2 := sq_nonneg C_r
        have : 0 ≤ Real.pi * C_r ^ 2 * C_L := by positivity
        have : 0 ≤ Real.pi * C_L := by positivity
        linarith only [hCcol_ge, hCL_nn, ‹0 ≤ C_r ^ 2›, ‹0 ≤ Real.pi * C_r ^ 2 * C_L›, ‹0 ≤ Real.pi * C_L›]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (t / δ) * Real.log Q)
      linarith only [h3]
    have hD : 32 * Real.pi * C_L * (t / Q) + 4 * Real.pi * C_L * t * δ ≤ C_col * (t * Real.log Q) := by
      have h1 : 32 * Real.pi * C_L * (t / Q) ≤ 32 * Real.pi * C_L * (t * Real.log Q) :=
        mul_le_mul_of_nonneg_left htQ (by positivity)
      have h2 : 4 * Real.pi * C_L * t * δ ≤ 4 * Real.pi * C_L * (t * Real.log Q) := by
        rw [mul_assoc (4 * Real.pi * C_L)]
        exact mul_le_mul_of_nonneg_left htδ (by positivity)
      have h3 : 36 * Real.pi * C_L ≤ C_col := by
        have : 0 ≤ C_r ^ 2 := sq_nonneg C_r
        have : 0 ≤ Real.pi * C_r ^ 2 * C_L := by positivity
        have : 0 ≤ Real.pi * C_L := by positivity
        linarith only [hCcol_ge, hCL_nn, ‹0 ≤ C_r ^ 2›, ‹0 ≤ Real.pi * C_r ^ 2 * C_L›, ‹0 ≤ Real.pi * C_L›]
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ t * Real.log Q)
      linarith only [h1, h2, h4]
    dsimp [M_avg]
    linarith only [hA, hB, hC, hD]
  exact htot.trans hfinal

end GeoSampleMI1
