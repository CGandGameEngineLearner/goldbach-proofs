import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.DefsAndWitness

/-!
  Good-circle extraction (V01/paper.md section JT1):
  Given `U : Field` with `ok U`, `Integrable (dens ell U)`, `Integrable (degreeDensity U)`,
  and `deg U = n`, for every `t₀ ∈ (0, 1)` and `R₀ > 0` there exists `R ≥ R₀` such that:
  1. `∀ θ : ℝ, t₀ < ‖U.1 (R * exp (i θ))‖`,
  2. `∫_0^{2π} Im(conj(ψ) * ∂_θ ψ) dθ = 2π * n` (where `ψ = U.1 / ‖U.1‖`),
  3. equivalently, `∫_{C_R} A · τ ds + ∫_0^{2π} Im(conj(ψ) * D_{A,θ} ψ) dθ = 2π * n`.
  Proved via polar-coordinate Markov selection on `[R, 2R]`, smooth truncation approximation
  of `trunc U`, 2D Green's theorem on the disc `B_R`, and integer rounding of the winding number.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-- Smooth unit-disc truncation factor `τ_δ(r) = 1 / √(r^2 + ...)` approximating `min(1, 1/r)`.
    We use `φ_δ(z) = U.1 z / √(max(1, ‖U.1 z‖^2))` regularized via
    `s_δ(u) := ((u - 1) + √((u - 1)^2 + δ^2)) / 2 + 1 ≈ max(1, u)`. -/
def smoothMax1 (δ u : ℝ) : ℝ :=
  1 + ((u - 1) + Real.sqrt ((u - 1) ^ 2 + δ ^ 2)) / 2

lemma smoothMax1_ge_one (δ u : ℝ) : 1 ≤ smoothMax1 δ u := by
  unfold smoothMax1
  have h1 : |u - 1| ≤ Real.sqrt ((u - 1) ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  linarith [neg_le_abs (u - 1)]

lemma smoothMax1_ge_u (δ u : ℝ) : u ≤ smoothMax1 δ u := by
  unfold smoothMax1
  have h1 : |u - 1| ≤ Real.sqrt ((u - 1) ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  linarith [le_abs_self (u - 1)]

lemma smoothMax1_pos (δ u : ℝ) : 0 < smoothMax1 δ u :=
  lt_of_lt_of_le one_pos (smoothMax1_ge_one δ u)

lemma smoothMax1_sub_max_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    smoothMax1 δ u - max 1 u ≤ δ / 2 := by
  unfold smoothMax1
  have hrt : Real.sqrt ((u - 1) ^ 2 + δ ^ 2) ≤ |u - 1| + δ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs]; nlinarith [abs_nonneg (u - 1)]
  by_cases hu : u ≤ 1
  · rw [max_eq_left hu]; rw [abs_of_nonpos (by linarith)] at hrt; linarith
  · rw [max_eq_right (le_of_not_ge hu)]; rw [abs_of_pos (by linarith)] at hrt; linarith

lemma smoothMax1_contDiff (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ ⊤ (smoothMax1 δ) := by
  unfold smoothMax1
  refine contDiff_const.add ((contDiff_id.sub contDiff_const |>.add ?_).div_const 2)
  rw [contDiff_iff_contDiffAt]
  intro u
  have hne : (u - 1) ^ 2 + δ ^ 2 ≠ 0 := by positivity
  exact (Real.contDiffAt_sqrt hne).comp u (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).contDiffAt

lemma smoothMax1_deriv_bounds {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    0 ≤ deriv (smoothMax1 δ) u ∧ deriv (smoothMax1 δ) u ≤ 1 := by
  have hd : HasDerivAt (smoothMax1 δ) ((1 + (u - 1) / Real.sqrt ((u - 1) ^ 2 + δ ^ 2)) / 2) u := by
    unfold smoothMax1
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 + δ ^ 2) (2 * (u - 1)) u := by
      simpa [pow_one] using (h1.pow 2).add_const (δ ^ 2)
    have h3 : HasDerivAt (fun t : ℝ => Real.sqrt ((t - 1) ^ 2 + δ ^ 2))
        (2 * (u - 1) / (2 * Real.sqrt ((u - 1) ^ 2 + δ ^ 2))) u :=
      h2.sqrt (by positivity)
    convert ((h1.add h3).div_const 2).const_add 1 using 1
    field_simp [show Real.sqrt ((u - 1) ^ 2 + δ ^ 2) ≠ 0 by positivity]
  rw [hd.deriv]
  have habs : |(u - 1) / Real.sqrt ((u - 1) ^ 2 + δ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hlr := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- Smooth approximation `truncS δ U z = U.1 z / √(smoothMax1 δ ‖U.1 z‖^2)`. -/
def truncS (δ : ℝ) (U : Field) (z : ℂ) : ℂ :=
  U.1 z / (Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)) : ℂ)

lemma truncS_contDiff {δ : ℝ} (hδ : 0 < δ) {U : Field} (hU : ContDiff ℝ ⊤ U.1) :
    ContDiff ℝ ⊤ (truncS δ U) := by
  unfold truncS
  have hre : ContDiff ℝ ⊤ (fun z : ℂ => (U.1 z).re) := Complex.reCLM.contDiff.comp hU
  have him : ContDiff ℝ ⊤ (fun z : ℂ => (U.1 z).im) := Complex.imCLM.contDiff.comp hU
  have hns : ContDiff ℝ ⊤ (fun z : ℂ => ‖U.1 z‖ ^ 2) := by
    have heq : (fun z : ℂ => ‖U.1 z‖ ^ 2) = fun z : ℂ => (U.1 z).re ^ 2 + (U.1 z).im ^ 2 := by
      funext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]; exact (hre.pow 2).add (him.pow 2)
  have hsm : ContDiff ℝ ⊤ (fun z : ℂ => smoothMax1 δ (‖U.1 z‖ ^ 2)) :=
    (smoothMax1_contDiff δ hδ).comp hns
  have hden : ContDiff ℝ ⊤ (fun z : ℂ => Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2))) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have h1 : ContDiffAt ℝ ⊤ Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)) :=
      Real.contDiffAt_sqrt (smoothMax1_pos δ _).ne'
    have h2 : ContDiffAt ℝ ⊤ (fun w : ℂ => smoothMax1 δ (‖U.1 w‖ ^ 2)) z :=
      hsm.contDiffAt
    exact h1.comp z h2
  have hinv : ContDiff ℝ ⊤ (fun z : ℂ => (Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)))⁻¹) :=
    hden.inv fun z => (Real.sqrt_pos.mpr (smoothMax1_pos δ _)).ne'
  have heq : (fun z : ℂ => U.1 z / ((Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)) : ℝ) : ℂ)) =
      fun z : ℂ => (Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)))⁻¹ • U.1 z := by
    funext z; rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  rw [heq]; exact hinv.smul hU

lemma truncS_contDiffS {δ : ℝ} (hδ : 0 < δ) {U : Field}
    (hU : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.1) :
    ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (truncS δ U) := by
  unfold truncS
  have hre : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (U.1 z).re) :=
    (Complex.reCLM.contDiff.of_le le_top).comp hU
  have him : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (U.1 z).im) :=
    (Complex.imCLM.contDiff.of_le le_top).comp hU
  have hns : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => ‖U.1 z‖ ^ 2) := by
    have heq : (fun z : ℂ => ‖U.1 z‖ ^ 2) = fun z : ℂ => (U.1 z).re ^ 2 + (U.1 z).im ^ 2 := by
      funext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]; exact (hre.pow 2).add (him.pow 2)
  have hsm : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => smoothMax1 δ (‖U.1 z‖ ^ 2)) :=
    ((smoothMax1_contDiff δ hδ).of_le le_top).comp hns
  have hden : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2))) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have h1 : ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ)) Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)) :=
      (Real.contDiffAt_sqrt (smoothMax1_pos δ _).ne').of_le le_top
    exact h1.comp z hsm.contDiffAt
  have hinv : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)))⁻¹) :=
    hden.inv fun z => (Real.sqrt_pos.mpr (smoothMax1_pos δ _)).ne'
  have heq : (fun z : ℂ => U.1 z / ((Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)) : ℝ) : ℂ)) =
      fun z : ℂ => (Real.sqrt (smoothMax1 δ (‖U.1 z‖ ^ 2)))⁻¹ • U.1 z := by
    funext z; rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  rw [heq]; exact hinv.smul hU

lemma truncS_norm_le_one (δ : ℝ) (U : Field) (z : ℂ) : ‖truncS δ U z‖ ≤ 1 := by
  unfold truncS
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_le_one (Real.sqrt_pos.mpr (smoothMax1_pos δ _))]
  exact Real.le_sqrt_of_sq_le (smoothMax1_ge_u δ (‖U.1 z‖ ^ 2))

private def polarPt (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

private lemma exp_I_re (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re]

private lemma exp_I_im (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im]

private lemma polarPt_dr (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => polarPt s θ) (Complex.exp (Complex.I * (θ : ℂ))) r := by
  simpa [polarPt] using (hasDerivAt_id r).ofReal_comp.mul_const (Complex.exp (Complex.I * (θ : ℂ)))

private lemma polarPt_dθ (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => polarPt r t) ((r : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 := (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp.const_mul (r : ℂ))
  simpa [polarPt, mul_assoc, mul_left_comm, mul_comm] using h1

private lemma dx_eq_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    dx f z = fderiv ℝ f z 1 := by
  unfold dx
  have hdf := (hf.differentiable (by norm_num)) z
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
  have hfa : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ)) := by simpa using hdf.hasFDerivAt
  exact (hfa.comp_hasDerivAt (0 : ℝ) hl).deriv

private lemma dy_eq_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    dy f z = fderiv ℝ f z Complex.I := by
  unfold dy
  have hdf := (hf.differentiable (by norm_num)) z
  have hl : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
  have hfa : HasFDerivAt f (fderiv ℝ f z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by simpa using hdf.hasFDerivAt
  exact (hfa.comp_hasDerivAt (0 : ℝ) hl).deriv

private lemma fderiv_apply_complex {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z d : ℂ) :
    fderiv ℝ f z d = d.re * dx f z + d.im * dy f z := by
  rw [dx_eq_fderiv hf z, dy_eq_fderiv hf z]
  have hde : d = d.re • (1 : ℂ) + d.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hde]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma comp_polarPt_dr {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => f (polarPt s θ))
      (Real.cos θ * dx f (polarPt r θ) + Real.sin θ * dy f (polarPt r θ)) r := by
  have h1 := ((hf.differentiable (by norm_num)) (polarPt r θ)).hasFDerivAt.comp_hasDerivAt r (polarPt_dr r θ)
  exact h1.congr_deriv (by rw [fderiv_apply_complex hf, exp_I_re, exp_I_im])

private lemma comp_polarPt_dθ {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => f (polarPt r t))
      (-r * Real.sin θ * dx f (polarPt r θ) + r * Real.cos θ * dy f (polarPt r θ)) θ := by
  have h1 := ((hf.differentiable (by norm_num)) (polarPt r θ)).hasFDerivAt.comp_hasDerivAt θ (polarPt_dθ r θ)
  refine h1.congr_deriv ?_
  rw [fderiv_apply_complex hf]
  have hre : ((r : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))).re = -r * Real.sin θ := by
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, exp_I_im]; ring
  have him : ((r : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))).im = r * Real.cos θ := by
    rw [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, exp_I_re]
  rw [hre, him]

private lemma green_tang_dr {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => s * (-P (polarPt s θ) * Real.sin θ + Q (polarPt s θ) * Real.cos θ))
      ((-P (polarPt r θ) * Real.sin θ + Q (polarPt r θ) * Real.cos θ) +
       r * (-(Real.cos θ * dx P (polarPt r θ) + Real.sin θ * dy P (polarPt r θ)) * Real.sin θ +
            (Real.cos θ * dx Q (polarPt r θ) + Real.sin θ * dy Q (polarPt r θ)) * Real.cos θ)) r := by
  have hp : HasDerivAt (fun s : ℝ => -P (polarPt s θ) * Real.sin θ)
      (-(Real.cos θ * dx P (polarPt r θ) + Real.sin θ * dy P (polarPt r θ)) * Real.sin θ) r :=
    (comp_polarPt_dr hP r θ).neg.mul_const (Real.sin θ)
  have hq : HasDerivAt (fun s : ℝ => Q (polarPt s θ) * Real.cos θ)
      ((Real.cos θ * dx Q (polarPt r θ) + Real.sin θ * dy Q (polarPt r θ)) * Real.cos θ) r :=
    (comp_polarPt_dr hQ r θ).mul_const (Real.cos θ)
  have h := (hasDerivAt_id r).mul (hp.add hq)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp only [Pi.mul_apply, Pi.add_apply, id_eq])).congr_deriv (by
    simp only [Pi.add_apply, id_eq]; ring)

private lemma green_rad_dθ {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => P (polarPt r t) * Real.cos t + Q (polarPt r t) * Real.sin t)
      ((-r * Real.sin θ * dx P (polarPt r θ) + r * Real.cos θ * dy P (polarPt r θ)) * Real.cos θ -
        P (polarPt r θ) * Real.sin θ +
       ((-r * Real.sin θ * dx Q (polarPt r θ) + r * Real.cos θ * dy Q (polarPt r θ)) * Real.sin θ +
        Q (polarPt r θ) * Real.cos θ)) θ := by
  have hp := (comp_polarPt_dθ hP r θ).mul (Real.hasDerivAt_cos θ)
  have hq := (comp_polarPt_dθ hQ r θ).mul (Real.hasDerivAt_sin θ)
  convert hp.add hq using 1; ring

private lemma continuous_dx {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (dx f) := by
  have : dx f = fun z => fderiv ℝ f z 1 := funext (dx_eq_fderiv hf)
  rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hf.continuous_fderiv (by norm_num))

private lemma continuous_dy {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (dy f) := by
  have : dy f = fun z => fderiv ℝ f z Complex.I := funext (dy_eq_fderiv hf)
  rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hf.continuous_fderiv (by norm_num))

private lemma continuous_polarPt : Continuous (fun p : ℝ × ℝ => polarPt p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))

private lemma continuous_polarPt_r (r : ℝ) : Continuous (polarPt r) :=
  continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma green_rad_ftc {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((-r * Real.sin θ * dx P (polarPt r θ) + r * Real.cos θ * dy P (polarPt r θ)) * Real.cos θ -
        P (polarPt r θ) * Real.sin θ +
       ((-r * Real.sin θ * dx Q (polarPt r θ) + r * Real.cos θ * dy Q (polarPt r θ)) * Real.sin θ +
        Q (polarPt r θ) * Real.cos θ))) = 0 := by
  let rad : ℝ → ℝ := fun θ => P (polarPt r θ) * Real.cos θ + Q (polarPt r θ) * Real.sin θ
  have hpr : Continuous (polarPt r) := continuous_polarPt_r r
  have hdxP : Continuous (fun θ => dx P (polarPt r θ)) := (continuous_dx hP).comp hpr
  have hdyP : Continuous (fun θ => dy P (polarPt r θ)) := (continuous_dy hP).comp hpr
  have hdxQ : Continuous (fun θ => dx Q (polarPt r θ)) := (continuous_dx hQ).comp hpr
  have hdyQ : Continuous (fun θ => dy Q (polarPt r θ)) := (continuous_dy hQ).comp hpr
  have hPc : Continuous (fun θ => P (polarPt r θ)) := hP.continuous.comp hpr
  have hQc : Continuous (fun θ => Q (polarPt r θ)) := hQ.continuous.comp hpr
  have h1 : Continuous (fun θ : ℝ => (-r * Real.sin θ * dx P (polarPt r θ) + r * Real.cos θ * dy P (polarPt r θ)) * Real.cos θ) :=
    (((continuous_const.mul Real.continuous_sin).mul hdxP).add
      ((continuous_const.mul Real.continuous_cos).mul hdyP)).mul Real.continuous_cos
  have h2 : Continuous (fun θ : ℝ => P (polarPt r θ) * Real.sin θ) := hPc.mul Real.continuous_sin
  have h3 : Continuous (fun θ : ℝ => (-r * Real.sin θ * dx Q (polarPt r θ) + r * Real.cos θ * dy Q (polarPt r θ)) * Real.sin θ) :=
    (((continuous_const.mul Real.continuous_sin).mul hdxQ).add
      ((continuous_const.mul Real.continuous_cos).mul hdyQ)).mul Real.continuous_sin
  have h4 : Continuous (fun θ : ℝ => Q (polarPt r θ) * Real.cos θ) := hQc.mul Real.continuous_cos
  have hcd := (h1.sub h2).add (h3.add h4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := rad)
    (fun θ _ => green_rad_dθ hP hQ r θ) (hcd.intervalIntegrable _ _)]
  have heq : rad (2 * Real.pi) = rad 0 := by
    dsimp only [rad, polarPt]
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, show ((0 : ℝ) : ℂ) = 0 by simp, mul_zero, Complex.exp_zero,
      Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  rw [heq, sub_self]

private def greenTang (P Q : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  -P (polarPt r θ) * Real.sin θ + Q (polarPt r θ) * Real.cos θ

private def greenDTang (P Q : ℂ → ℝ) (s θ : ℝ) : ℝ :=
  greenTang P Q s θ + s * (-(Real.cos θ * dx P (polarPt s θ) + Real.sin θ * dy P (polarPt s θ)) * Real.sin θ +
    (Real.cos θ * dx Q (polarPt s θ) + Real.sin θ * dy Q (polarPt s θ)) * Real.cos θ)

private def greenDRad (P Q : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  (-r * Real.sin θ * dx P (polarPt r θ) + r * Real.cos θ * dy P (polarPt r θ)) * Real.cos θ -
    P (polarPt r θ) * Real.sin θ +
   ((-r * Real.sin θ * dx Q (polarPt r θ) + r * Real.cos θ * dy Q (polarPt r θ)) * Real.sin θ +
    Q (polarPt r θ) * Real.cos θ)

private lemma greenDTang_continuous {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) :
    Continuous (fun p : ℝ × ℝ => greenDTang P Q p.1 p.2) := by
  have h1 := ((hP.continuous.comp continuous_polarPt).neg.mul (Real.continuous_sin.comp continuous_snd)).add
    ((hQ.continuous.comp continuous_polarPt).mul (Real.continuous_cos.comp continuous_snd))
  have h2 := ((Real.continuous_cos.comp continuous_snd).mul ((continuous_dx hP).comp continuous_polarPt)).add
    ((Real.continuous_sin.comp continuous_snd).mul ((continuous_dy hP).comp continuous_polarPt))
  have h3 := ((Real.continuous_cos.comp continuous_snd).mul ((continuous_dx hQ).comp continuous_polarPt)).add
    ((Real.continuous_sin.comp continuous_snd).mul ((continuous_dy hQ).comp continuous_polarPt))
  exact h1.add (continuous_fst.mul ((h2.neg.mul (Real.continuous_sin.comp continuous_snd)).add
    (h3.mul (Real.continuous_cos.comp continuous_snd))))

private lemma greenDTang_continuous_r {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r : ℝ) :
    Continuous (greenDTang P Q r) := by
  have hpr : Continuous (polarPt r) := continuous_polarPt_r r
  have h1 := ((hP.continuous.comp hpr).neg.mul Real.continuous_sin).add
    ((hQ.continuous.comp hpr).mul Real.continuous_cos)
  have h2 := (Real.continuous_cos.mul ((continuous_dx hP).comp hpr)).add
    (Real.continuous_sin.mul ((continuous_dy hP).comp hpr))
  have h3 := (Real.continuous_cos.mul ((continuous_dx hQ).comp hpr)).add
    (Real.continuous_sin.mul ((continuous_dy hQ).comp hpr))
  exact h1.add (continuous_const.mul ((h2.neg.mul Real.continuous_sin).add (h3.mul Real.continuous_cos)))

private lemma greenTang_continuous_r {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (s : ℝ) :
    Continuous (fun θ : ℝ => s * greenTang P Q s θ) := by
  have hps : Continuous (polarPt s) := continuous_polarPt_r s
  exact continuous_const.mul (((hP.continuous.comp hps).neg.mul Real.continuous_sin).add
    ((hQ.continuous.comp hps).mul Real.continuous_cos))

private lemma green_F_hasDerivAt {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), s * greenTang P Q s θ)
      (r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (dx Q (polarPt r θ) - dy P (polarPt r θ))) r := by
  have hdtang_cont := greenDTang_continuous hP hQ
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := r - 1) (b := r + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn hdtang_cont.continuousOn
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s θ => s * greenTang P Q s θ) (F' := greenDTang P Q)
    (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    (x₀ := r) (s := Metric.ball r 1) (Metric.ball_mem_nhds r one_pos)
    (bound := fun _ => max B 0)
    (Eventually.of_forall fun s => (greenTang_continuous_r hP hQ s).aestronglyMeasurable)
    ((greenTang_continuous_r hP hQ r).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((greenDTang_continuous_r hP hQ r).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ s hs => by
      have hs' : s ∈ Icc (r - 1) (r + 1) := by
        have := Metric.mem_ball.mp hs; rw [Real.dist_eq] at this
        rcases abs_le.mp this.le with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      exact (hB (s, θ) ⟨hs', Ioc_subset_Icc_self hθ⟩).trans (le_max_left _ _))
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ s _ => green_tang_dr hP hQ s θ)
  have hF_eq : (fun s : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), s * greenTang P Q s θ) =
      fun s => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), s * greenTang P Q s θ :=
    funext fun s => intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  rw [hF_eq]
  have hval : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), greenDTang P Q r θ) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (dx Q (polarPt r θ) - dy P (polarPt r θ)) := by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hdiff : ∀ θ : ℝ, greenDTang P Q r θ - greenDRad P Q r θ = r * (dx Q (polarPt r θ) - dy P (polarPt r θ)) := fun θ => by
      dsimp only [greenDTang, greenTang, greenDRad]
      linear_combination r * (dx Q (polarPt r θ) - dy P (polarPt r θ)) * (Real.sin_sq_add_cos_sq θ)
    have hi1 : IntervalIntegrable (greenDTang P Q r) volume 0 (2 * Real.pi) :=
      (greenDTang_continuous_r hP hQ r).intervalIntegrable _ _
    have hpr : Continuous (polarPt r) := continuous_polarPt_r r
    have hi_rhs : IntervalIntegrable (fun θ => r * (dx Q (polarPt r θ) - dy P (polarPt r θ))) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (((continuous_dx hQ).comp hpr).sub ((continuous_dy hP).comp hpr))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (greenDRad P Q r) volume 0 (2 * Real.pi) := by
      have heq : greenDRad P Q r = fun θ => greenDTang P Q r θ - r * (dx Q (polarPt r θ) - dy P (polarPt r θ)) :=
        funext fun θ => by linarith [hdiff θ]
      rw [heq]; exact hi1.sub hi_rhs
    calc (∫ θ in (0 : ℝ)..(2 * Real.pi), greenDTang P Q r θ)
        = (∫ θ in (0 : ℝ)..(2 * Real.pi), greenDTang P Q r θ) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), greenDRad P Q r θ) := by
          unfold greenDRad; rw [green_rad_ftc hP hQ r, sub_zero]
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (greenDTang P Q r θ - greenDRad P Q r θ) :=
          (intervalIntegral.integral_sub hi1 hi2).symm
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), r * (dx Q (polarPt r θ) - dy P (polarPt r θ)) :=
          intervalIntegral.integral_congr fun θ _ => hdiff θ
      _ = r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (dx Q (polarPt r θ) - dy P (polarPt r θ)) :=
          intervalIntegral.integral_const_mul _ _
  exact hhd.2.congr_deriv hval

/-- Green's theorem on the disc `B_R` (in polar coordinates!) for any `C^2` vector field `(P, Q)` on `ℂ`:
    `∫ r in 0..R, r * ∫ θ in 0..2π, (∂_x Q - ∂_y P)(r e^{iθ}) = ∫ θ in 0..2π, R * (-P sin θ + Q cos θ)`. -/
theorem green_disc_polar {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q)
    {R : ℝ} (_hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (dx Q ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
       dy P ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      R * (-P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.sin θ +
           Q ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.cos θ) := by
  have hg_cont : Continuous (fun r : ℝ => r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (dx Q (polarPt r θ) - dy P (polarPt r θ))) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_dx hQ).comp continuous_polarPt).sub ((continuous_dy hP).comp continuous_polarPt)) _ _)
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := R)
    (f := fun s : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), s * greenTang P Q s θ)
    (fun r _ => green_F_hasDerivAt hP hQ r) (hg_cont.intervalIntegrable (0 : ℝ) R)
  simp only [zero_mul, intervalIntegral.integral_zero, sub_zero] at hres
  exact hres

/-! ### Real-analytic zero set has Lebesgue measure zero -/

lemma volume_zero_set_analytic_real {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ) (hne : ∃ x₀ : ℝ, φ x₀ ≠ 0) :
    volume {x : ℝ | φ x = 0} = 0 := by
  have hana : ∀ x : ℝ, AnalyticAt ℝ φ x := fun x =>
    (contDiff_iff_contDiffAt.mp hφ x).analyticAt
  let S : Set ℝ := {x : ℝ | ∀ᶠ y in nhds x, φ y = 0}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx => hx.eventually_nhds
  have hSc_open : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun x hx => by
    rcases (hana x).eventually_eq_zero_or_eventually_ne_zero with h0 | h1
    · exact False.elim (hx h0)
    · rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1.eventually_nhds] with y hy hys
      have hne_evt : ∀ᶠ w in nhds y, w ≠ x → φ w ≠ 0 := hy
      have : ∃ w, w ≠ x ∧ φ w = 0 ∧ φ w ≠ 0 := by
        have hb : ∀ᶠ w in nhds y, (w ≠ x → φ w ≠ 0) ∧ φ w = 0 := hne_evt.and hys
        have hinf : (nhds y).NeBot := inferInstance
        have : ∀ᶠ w in nhds y, w = x := by filter_upwards [hb] with w ⟨himp, heq⟩; exact by_contra fun h => himp h heq
        have hyx : y = x := tendsto_nhds_unique tendsto_id (tendsto_const_nhds.congr' (this.mono fun _ h => h.symm))
        subst hyx; exact False.elim (hx hys)
      rcases this with ⟨_, _, h1', h2'⟩; exact h2' h1'
  have hS_empty : S = ∅ := by
    have hS_closed : IsClosed S := isOpen_compl_iff.mp hSc_open
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h | h
    · exact h
    · rcases hne with ⟨x₀, hx₀⟩
      have hxS : x₀ ∈ S := by rw [h]; exact mem_univ x₀
      exact False.elim (hx₀ hxS.self_of_nhds)
  have hcount : ({x : ℝ | φ x = 0}).Countable := by
    have hiso : ∀ x ∈ ({x : ℝ | φ x = 0}), ∃ δ > 0, ∀ y, |y - x| < δ → φ y = 0 → y = x := by
      intro x _
      rcases (hana x).eventually_eq_zero_or_eventually_ne_zero with h0 | h1
      · have : x ∈ S := h0; rw [hS_empty] at this; exact False.elim this
      · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
        rcases h1 with ⟨δ, hδ, hprop⟩
        exact ⟨δ, hδ, fun y hy hfy => by_contra fun hne' => hprop (by simpa [Real.dist_eq] using hy) hne' hfy⟩
    choose δ hδ_pos hδ_iso using hiso
    have hq : ∀ x : {x : ℝ | φ x = 0}, ∃ q : ℚ, |(q : ℝ) - x.1| < δ x.1 x.2 / 2 := fun x => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x.1 - δ x.1 x.2 / 2 < x.1 + δ x.1 x.2 / 2 by linarith [hδ_pos x.1 x.2])
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose f hf using hq
    refine Set.countable_coe_iff.mp (Function.Injective.countable (f := f) ?_)
    intro x y hxy
    apply Subtype.ext
    have h1 := hf x; have h2 := hf y; rw [hxy] at h1
    by_cases hle : δ x.1 x.2 ≤ δ y.1 y.2
    · have hdist : |x.1 - y.1| < δ y.1 y.2 := by
        calc |x.1 - y.1| = |(x.1 - (f y : ℝ)) + ((f y : ℝ) - y.1)| := by ring_nf
          _ ≤ |x.1 - (f y : ℝ)| + |(f y : ℝ) - y.1| := abs_add_le _ _
          _ = |(f y : ℝ) - x.1| + |(f y : ℝ) - y.1| := by rw [abs_sub_comm]
          _ < δ x.1 x.2 / 2 + δ y.1 y.2 / 2 := add_lt_add h1 h2
          _ ≤ δ y.1 y.2 := by linarith
      exact hδ_iso y.1 y.2 x.1 hdist x.2
    · push Not at hle
      have hdist : |y.1 - x.1| < δ x.1 x.2 := by
        calc |y.1 - x.1| = |(y.1 - (f y : ℝ)) + ((f y : ℝ) - x.1)| := by ring_nf
          _ ≤ |y.1 - (f y : ℝ)| + |(f y : ℝ) - x.1| := abs_add_le _ _
          _ = |(f y : ℝ) - y.1| + |(f y : ℝ) - x.1| := by rw [abs_sub_comm]
          _ < δ y.1 y.2 / 2 + δ x.1 x.2 / 2 := add_lt_add h2 h1
          _ < δ x.1 x.2 := by linarith
      exact (hδ_iso x.1 x.2 y.1 hdist y.2).symm
  exact hcount.measure_zero volume

lemma volume_zero_set_analytic_complex {h : ℂ → ℝ} (hh : ContDiff ℝ ⊤ h) (hne : ∃ z₀ : ℂ, h z₀ ≠ 0) :
    volume {z : ℂ | h z = 0} = 0 := by
  rcases hne with ⟨z₀, hz₀⟩
  have hmp := Complex.volume_preserving_equiv_real_prod
  let Z : Set (ℝ × ℝ) := {p | h ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_singleton 0 |>.preimage
      (hh.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).measurable
  have hZ_zero : volume Z = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply_symm hZ_meas]
    have hbad : volume {y : ℝ | h ((z₀.re : ℂ) + Complex.I * (y : ℂ)) = 0} = 0 :=
      volume_zero_set_analytic_real
        (hh.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)))
        ⟨z₀.im, by
          have : (z₀.re : ℂ) + Complex.I * (z₀.im : ℂ) = z₀ := by apply Complex.ext <;> simp
          rwa [this]⟩
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hZ_meas) |>.mpr ?_
    have hgood : ∀ᵐ y : ℝ, h ((z₀.re : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
      simpa [ae_iff] using hbad
    filter_upwards [hgood] with y hy
    exact volume_zero_set_analytic_real
      (hh.comp (Complex.ofRealCLM.contDiff.add (contDiff_const (c := Complex.I * (y : ℂ)))))
      ⟨z₀.re, hy⟩
  have heq : {z : ℂ | h z = 0} = Complex.measurableEquivRealProd ⁻¹' Z := by
    ext z; simp only [mem_ofPred_eq, mem_preimage, Z]
    have : ((Complex.measurableEquivRealProd z).1 : ℂ) + Complex.I * ((Complex.measurableEquivRealProd z).2 : ℂ) = z := by
      apply Complex.ext <;> simp
    rw [this]
  rw [heq, hmp.measure_preimage hZ_meas.nullMeasurableSet, hZ_zero]

end GeoSmoothTypeOne
