import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.GreenDisc
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.GoodCircle
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.PolyApproxSard
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetGreenCoarea
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetCoarea

/-!
  Analytic ingredients for JT3 (V01/paper.md):
  - `poly2_curl_omega_zero`: for a polynomial complex field `P = pRe + i pIm`, the angular 1-form
    `ω_P = Im(conj P · ∇P) / |P|^2` is closed on `{|P| > 0}` (uses `Polynomial.derivative_map`,
    no Schwarz theorem needed).
  - `volume_preimage_null_of_reg`: if `volume N = 0`, then `{p ∈ ball2 R | ∇g p ≠ 0} ∩ g⁻¹(N)`
    has 2D Lebesgue measure 0.
  - `sublevel_circulation`: for any regular value `c ∈ (0, t₀^2)`,
    `∑_k ∫_0^{L_k} (Im(conj P · D_A P) / c) · τ ds = 2π (n - flux c)`.
  - `level_pointwise_lower`: pointwise lower bound on `|D_A P|^2 / |∇g|` on `Γ_c` via
    Cauchy-Schwarz + 1D Fourier isoperimetric inequality (`signed_area_le_sq_length`).
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-- Cartesian Green's theorem on the disc `B_R` for `C^2` vector fields `(P, Q)` on `ℂ`,
    obtained directly from `green_disc_polar` and `polar_integral_eq`. -/
lemma green_disc {R : ℝ} (hR : 0 < R) {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) :
    (∫ z in Metric.ball (0 : ℂ) R, (dx Q z - dy P z)) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      R * (-Real.sin θ * P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
            Real.cos θ * Q ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
  let f : ℂ → ℝ := fun z => dx Q z - dy P z
  have hdx_cont : Continuous (dx Q) := by
    have heq : dx Q = fun z => fderiv ℝ Q z (1 : ℂ) := funext fun z => by
      unfold dx
      exact ((((hQ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
        ((hasDerivAt_id 0).ofReal_comp.const_add z)).congr_deriv (by simp)).deriv
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hQ.continuous_fderiv (by norm_num))
  have hdy_cont : Continuous (dy P) := by
    have heq : dy P = fun z => fderiv ℝ P z Complex.I := funext fun z => by
      unfold dy
      exact ((((hP.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
        (((hasDerivAt_id 0).ofReal_comp.const_mul Complex.I).const_add z)).congr_deriv (by simp)).deriv
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hP.continuous_fderiv (by norm_num))
  have hf_cont : Continuous f := hdx_cont.sub hdy_cont
  have hind_int : Integrable ((Metric.ball (0 : ℂ) R).indicator f) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)).mono_set
      Metric.ball_subset_closedBall
  have hpol := polar_integral_eq hind_int
  rw [integral_indicator measurableSet_ball] at hpol
  rw [hpol]
  have hcut : ∀ r ∈ Ioi (0 : ℝ), r ≠ R →
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Metric.ball (0 : ℂ) R).indicator f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (Ioo (0 : ℝ) R).indicator
        (fun s => s * ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) r := by
    intro r hr hne
    have hnorm : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := fun θ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr), mul_comm Complex.I (θ : ℂ),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.indicator_of_mem (s := Ioo (0 : ℝ) R) ⟨hr, hlt⟩]
      congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      exact Set.indicator_of_mem (s := Metric.ball (0 : ℂ) R)
        (by rw [Metric.mem_ball, dist_zero_right, hnorm θ]; exact hlt) f
    · rw [Set.indicator_of_notMem (s := Ioo (0 : ℝ) R) (fun h => not_lt.mpr hgt.le h.2)]
      have h0 : ∀ θ : ℝ, (Metric.ball (0 : ℂ) R).indicator f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0 :=
        fun θ => Set.indicator_of_notMem (s := Metric.ball (0 : ℂ) R)
          (by rw [Metric.mem_ball, dist_zero_right, hnorm θ]; exact not_lt.mpr hgt.le) f
      simp [h0]
  have hae : (fun r : ℝ => r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Metric.ball (0 : ℂ) R).indicator f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) R).indicator
        (fun s => s * ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    have hcompl : ∀ᵐ r : ℝ ∂volume, r ≠ R := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hcompl] with r hr hne
    exact hcut r hr hne
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le]
  rw [green_disc_polar hP hQ hR.le]
  refine intervalIntegral.integral_congr fun θ _ => by ring

/-! ### Smooth step function `χ : ℝ → ℝ` equal to `0` on `(-∞, a]` and `1` on `[b, ∞)` -/

def smoothStep (a b t : ℝ) : ℝ :=
  let u := expNegInvGlue (t - a)
  let v := expNegInvGlue (b - t)
  u / (u + v)

lemma smoothStep_contDiff {a b : ℝ} (hab : a < b) : ContDiff ℝ (⊤ : ℕ∞) (smoothStep a b) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t => expNegInvGlue (t - a)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun t => expNegInvGlue (b - t)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  refine hu.div (hu.add hv) fun t => ?_
  by_cases hta : t - a ≤ 0
  · have hbt : 0 < b - t := by linarith only [hab, hta]
    exact (add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos hbt)).ne'
  · exact (add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (lt_of_not_ge hta)) (expNegInvGlue.nonneg _)).ne'

lemma smoothStep_of_le {a b t : ℝ} (_hab : a < b) (ht : t ≤ a) : smoothStep a b t = 0 := by
  unfold smoothStep
  have h1 : expNegInvGlue (t - a) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  simp [h1]

lemma smoothStep_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : smoothStep a b t = 1 := by
  unfold smoothStep
  have h2 : expNegInvGlue (b - t) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have h1 : 0 < expNegInvGlue (t - a) := expNegInvGlue.pos_of_pos (by linarith)
  dsimp only; rw [h2, add_zero]; exact div_self h1.ne'

/-! ### Exact closedness of `ω_P = Im(conj P · ∇P) / |P|^2` for bivariate polynomials -/

lemma gradGx_poly2Eval (p : Polynomial (Polynomial ℝ)) (q : ℝ × ℝ) :
    gradGx (poly2Eval p) q = poly2Eval (poly2DerivX p) q := by
  unfold gradGx
  have hfd := ((contDiff_poly2Eval p).differentiable (by norm_num)).differentiableAt (x := q) |>.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => poly2Eval p (t, q.2)) (fderiv ℝ (poly2Eval p) q (1, 0)) q.1 :=
    (hfd.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  exact h1.unique (poly2Eval_hasDerivAt_x p q.1 q.2)

lemma gradGy_poly2Eval (p : Polynomial (Polynomial ℝ)) (q : ℝ × ℝ) :
    gradGy (poly2Eval p) q = poly2Eval p.derivative q := by
  unfold gradGy
  have hfd := ((contDiff_poly2Eval p).differentiable (by norm_num)).differentiableAt (x := q) |>.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => poly2Eval p (q.1, t)) (fderiv ℝ (poly2Eval p) q (0, 1)) q.2 :=
    (hfd.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  exact h1.unique (poly2Eval_hasDerivAt_y p q.1 q.2)

lemma poly2_dx_dy_comm (p : Polynomial (Polynomial ℝ)) (q : ℝ × ℝ) :
    gradGx (fun r => poly2Eval p.derivative r) q =
    gradGy (fun r => poly2Eval (poly2DerivX p) r) q := by
  rw [gradGx_poly2Eval, gradGy_poly2Eval, poly2DerivX_derivative_comm]

lemma poly2_curl_omega_zero (pRe pIm : Polynomial (Polynomial ℝ)) {q : ℝ × ℝ}
    (hpos : 0 < poly2Eval pRe q ^ 2 + poly2Eval pIm q ^ 2) :
    let u := poly2Eval pRe
    let v := poly2Eval pIm
    let g := fun r => u r ^ 2 + v r ^ 2
    let ω1 := fun r => (u r * gradGx v r - v r * gradGx u r) / g r
    let ω2 := fun r => (u r * gradGy v r - v r * gradGy u r) / g r
    gradGx ω2 q - gradGy ω1 q = 0 := by
  intro u v g ω1 ω2
  have hux : ∀ r, gradGx u r = poly2Eval (poly2DerivX pRe) r := gradGx_poly2Eval pRe
  have huy : ∀ r, gradGy u r = poly2Eval pRe.derivative r := gradGy_poly2Eval pRe
  have hvx : ∀ r, gradGx v r = poly2Eval (poly2DerivX pIm) r := gradGx_poly2Eval pIm
  have hvy : ∀ r, gradGy v r = poly2Eval pIm.derivative r := gradGy_poly2Eval pIm
  have hdu_x : HasDerivAt (fun t : ℝ => u (t, q.2)) (gradGx u q) q.1 := by
    rw [hux]; exact poly2Eval_hasDerivAt_x pRe q.1 q.2
  have hdu_y : HasDerivAt (fun t : ℝ => u (q.1, t)) (gradGy u q) q.2 := by
    rw [huy]; exact poly2Eval_hasDerivAt_y pRe q.1 q.2
  have hdv_x : HasDerivAt (fun t : ℝ => v (t, q.2)) (gradGx v q) q.1 := by
    rw [hvx]; exact poly2Eval_hasDerivAt_x pIm q.1 q.2
  have hdv_y : HasDerivAt (fun t : ℝ => v (q.1, t)) (gradGy v q) q.2 := by
    rw [hvy]; exact poly2Eval_hasDerivAt_y pIm q.1 q.2
  have hdu_yx : HasDerivAt (fun t : ℝ => gradGy u (t, q.2)) (poly2Eval (poly2DerivX pRe.derivative) q) q.1 :=
    (poly2Eval_hasDerivAt_x pRe.derivative q.1 q.2).congr_of_eventuallyEq (Eventually.of_forall fun t => huy (t, q.2))
  have hdu_xy : HasDerivAt (fun t : ℝ => gradGx u (q.1, t)) (poly2Eval (poly2DerivX pRe).derivative q) q.2 :=
    (poly2Eval_hasDerivAt_y (poly2DerivX pRe) q.1 q.2).congr_of_eventuallyEq (Eventually.of_forall fun t => hux (q.1, t))
  have hdv_yx : HasDerivAt (fun t : ℝ => gradGy v (t, q.2)) (poly2Eval (poly2DerivX pIm.derivative) q) q.1 :=
    (poly2Eval_hasDerivAt_x pIm.derivative q.1 q.2).congr_of_eventuallyEq (Eventually.of_forall fun t => hvy (t, q.2))
  have hdv_xy : HasDerivAt (fun t : ℝ => gradGx v (q.1, t)) (poly2Eval (poly2DerivX pIm).derivative q) q.2 :=
    (poly2Eval_hasDerivAt_y (poly2DerivX pIm) q.1 q.2).congr_of_eventuallyEq (Eventually.of_forall fun t => hvx (q.1, t))
  have hω2_c1 : ContDiffAt ℝ 1 ω2 q := by
    have hu1 : ContDiffAt ℝ 1 u q := ((contDiff_poly2Eval pRe).of_le (by norm_num)).contDiffAt
    have hv1 : ContDiffAt ℝ 1 v q := ((contDiff_poly2Eval pIm).of_le (by norm_num)).contDiffAt
    have hvy1 : ContDiffAt ℝ 1 (gradGy v) q := (contDiff_gradGy ((contDiff_poly2Eval pIm).of_le (by norm_num))).contDiffAt
    have huy1 : ContDiffAt ℝ 1 (gradGy u) q := (contDiff_gradGy ((contDiff_poly2Eval pRe).of_le (by norm_num))).contDiffAt
    exact ((hu1.mul hvy1).sub (hv1.mul huy1)).div ((hu1.pow 2).add (hv1.pow 2)) hpos.ne'
  have hω1_c1 : ContDiffAt ℝ 1 ω1 q := by
    have hu1 : ContDiffAt ℝ 1 u q := ((contDiff_poly2Eval pRe).of_le (by norm_num)).contDiffAt
    have hv1 : ContDiffAt ℝ 1 v q := ((contDiff_poly2Eval pIm).of_le (by norm_num)).contDiffAt
    have hvx1 : ContDiffAt ℝ 1 (gradGx v) q := (contDiff_gradGx ((contDiff_poly2Eval pIm).of_le (by norm_num))).contDiffAt
    have hux1 : ContDiffAt ℝ 1 (gradGx u) q := (contDiff_gradGx ((contDiff_poly2Eval pRe).of_le (by norm_num))).contDiffAt
    exact ((hu1.mul hvx1).sub (hv1.mul hux1)).div ((hu1.pow 2).add (hv1.pow 2)) hpos.ne'
  have hω2_d1 := ((hω2_c1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hω1_d1 := ((hω1_c1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hω2_d2 := ((hdu_x.mul hdv_yx).sub (hdv_x.mul hdu_yx)).div ((hdu_x.pow 2).add (hdv_x.pow 2)) hpos.ne'
  have hω1_d2 := ((hdu_y.mul hdv_xy).sub (hdv_y.mul hdu_xy)).div ((hdu_y.pow 2).add (hdv_y.pow 2)) hpos.ne'
  have he2 : gradGx ω2 q = _ := hω2_d1.unique hω2_d2
  have he1 : gradGy ω1 q = _ := hω1_d1.unique hω1_d2
  rw [he2, he1, poly2DerivX_derivative_comm pRe, poly2DerivX_derivative_comm pIm]
  have hne : u q ^ 2 + v q ^ 2 ≠ 0 := hpos.ne'
  change (((gradGx u q * gradGy v q + u q * poly2Eval (poly2DerivX pIm).derivative q -
      (gradGx v q * gradGy u q + v q * poly2Eval (poly2DerivX pRe).derivative q)) * g q -
      (u q * gradGy v q - v q * gradGy u q) * (2 * u q ^ (2 - 1) * gradGx u q + 2 * v q ^ (2 - 1) * gradGx v q)) / g q ^ 2) -
    (((gradGy u q * gradGx v q + u q * poly2Eval (poly2DerivX pIm).derivative q -
      (gradGy v q * gradGx u q + v q * poly2Eval (poly2DerivX pRe).derivative q)) * g q -
      (u q * gradGx v q - v q * gradGx u q) * (2 * u q ^ (2 - 1) * gradGy u q + 2 * v q ^ (2 - 1) * gradGy v q)) / g q ^ 2) = 0
  dsimp only [g]; simp only [Nat.reduceSub, pow_one]; field_simp [hne]; ring

/-! ### Preimage of a null set under a regular `C^2` map is null -/

lemma volume_preimage_null_of_reg {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R : ℝ}
    {N : Set ℝ} (hN : volume N = 0) :
    volume ({p ∈ ball2 R | fderiv ℝ g p ≠ 0} ∩ g ⁻¹' N) = 0 := by
  let O : Set (ℝ × ℝ) := {p ∈ ball2 R | fderiv ℝ g p ≠ 0}
  have hO_open : IsOpen O := (isOpen_ball2 R).inter
    (isOpen_ne.preimage (hg.continuous_fderiv (by norm_num)))
  have hloc_y : ∀ (g' : ℝ × ℝ → ℝ) (q₀ : ℝ × ℝ), ContDiff ℝ 2 g' → gradGy g' q₀ ≠ 0 →
      ∃ V : Set (ℝ × ℝ), IsOpen V ∧ q₀ ∈ V ∧ volume (V ∩ g' ⁻¹' N) = 0 := by
    intro g' q₀ hg' hgy
    obtain ⟨x₁, x₂, y₁, y₂, c₁, c₂, h2, hx1, hx2, hy1, hy2, hc1, hc2, hprop, huniq⟩ := local_chart_y hg' hgy
    let φ : ℝ × ℝ → ℝ × ℝ := fun r => (r.1, h2 r.1 r.2)
    let V : Set (ℝ × ℝ) := (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂) ∩ g' ⁻¹' Ioo c₁ c₂
    refine ⟨V, (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_Ioo.preimage hg'.continuous),
      ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨hc1, hc2⟩⟩, ?_⟩
    -- Obtain `N' ⊇ N` measurable with `volume N' = 0`!
    let N' := toMeasurable volume N
    have hN'_m : MeasurableSet N' := measurableSet_toMeasurable volume N
    have hN'_0 : volume N' = 0 := by rw [measure_toMeasurable, hN]
    let S : Set (ℝ × ℝ) := Ioo x₁ x₂ ×ˢ (Ioo c₁ c₂ ∩ N')
    have hS_m : MeasurableSet S := isOpen_Ioo.measurableSet.prod (isOpen_Ioo.measurableSet.inter hN'_m)
    have hsub : V ∩ g' ⁻¹' N ⊆ φ '' S := fun q ⟨⟨⟨hqx, hqy⟩, hqg⟩, hqN⟩ =>
      ⟨(q.1, g' q), ⟨hqx, hqg, subset_toMeasurable volume N hqN⟩, Prod.ext rfl (huniq q ⟨hqx, hqy⟩ hqg).symm⟩
    refine measure_mono_null hsub ?_
    rw [← setLIntegral_one]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_m
      (fun r hr => by
        have hp := hprop r.1 hr.1 r.2 hr.2.1
        have hfd : HasFDerivAt (Function.uncurry h2) (fderiv ℝ (Function.uncurry h2) r) r :=
          (hp.2.2.2.2.1.differentiableAt (by norm_num)).hasFDerivAt
        have hd2 : HasFDerivAt (fun s : ℝ × ℝ => h2 s.1 s.2)
            ((-gradGx g' (φ r) / gradGy g' (φ r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (1 / gradGy g' (φ r)) • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
          refine hfd.congr_fderiv ?_; apply ContinuousLinearMap.ext; intro v
          have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          conv_lhs => rw [hv]
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
          have h1d : HasDerivAt (fun u : ℝ => Function.uncurry h2 (u, r.2))
              (fderiv ℝ (Function.uncurry h2) r (1, 0)) r.1 :=
            (hfd.comp_hasDerivAt r.1 ((hasDerivAt_id r.1).prodMk (hasDerivAt_const r.1 r.2))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl)
          have h2d : HasDerivAt (fun v : ℝ => Function.uncurry h2 (r.1, v))
              (fderiv ℝ (Function.uncurry h2) r (0, 1)) r.2 :=
            (hfd.comp_hasDerivAt r.2 ((hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id r.2))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl)
          rw [h1d.unique hp.2.2.2.2.2.1, h2d.unique hp.2.2.2.2.2.2]; dsimp only [φ]; ring
        exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hd2).hasFDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ heq => by
        dsimp only [φ] at heq
        exact Prod.ext (Prod.mk.inj heq).1 (by
          have := congr_arg g' heq
          rwa [(hprop r₁.1 hr₁.1 r₁.2 hr₁.2.1).2.1, (hprop r₂.1 hr₂.1 r₂.2 hr₂.2.1).2.1] at this))]
    have hS0 : volume S = 0 := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod,
        measure_mono_null inter_subset_right hN'_0, mul_zero]
    rw [Measure.restrict_eq_zero.mpr hS0, lintegral_zero_measure]
  have hloc : ∀ p₀ ∈ O, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p₀ ∈ V ∧ volume (V ∩ g ⁻¹' N) = 0 := by
    intro p₀ hp₀
    by_cases hgy : gradGy g p₀ ≠ 0
    · exact hloc_y g p₀ hg hgy
    · push Not at hgy
      have hgx : gradGx g p₀ ≠ 0 := by intro h0; apply hp₀.2; apply ContinuousLinearMap.ext; intro v; simp [fderiv_apply_eq_gradG, h0, hgy]
      let gs : ℝ × ℝ → ℝ := fun q => g q.swap
      have hgs : ContDiff ℝ 2 gs := hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
      have hgy_eq : gradGy gs p₀.swap = gradGx g p₀ := by
        unfold gradGy gradGx
        have hfd := (((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp p₀.swap
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt)
        change (fderiv ℝ (g ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) p₀.swap) (0, 1) = _
        rw [hfd.fderiv]; rfl
      obtain ⟨Vs, hVso, hVsm, hVs0⟩ := hloc_y gs p₀.swap hgs (by rwa [hgy_eq])
      refine ⟨Prod.swap ⁻¹' Vs, hVso.preimage continuous_swap, hVsm, ?_⟩
      have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := Measure.measurePreserving_swap
      have hpre : Prod.swap ⁻¹' Vs ∩ g ⁻¹' N = Prod.swap ⁻¹' (Vs ∩ gs ⁻¹' N) := by ext p; simp [gs]
      rw [hpre, hmp.measure_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding, hVs0]
  choose V hVo hVm hV0 using fun p : O => hloc p.1 p.2
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hcov : O ∩ g ⁻¹' N ⊆ ⋃ p ∈ T, (V p ∩ g ⁻¹' N) := by
    rintro q ⟨hqO, hqN⟩
    have hm : q ∈ ⋃ p ∈ T, V p := by rw [hT_eq]; exact Set.mem_iUnion.mpr ⟨⟨q, hqO⟩, hVm ⟨q, hqO⟩⟩
    obtain ⟨p, hpT, hqp⟩ := Set.mem_iUnion₂.mp hm
    exact Set.mem_iUnion₂.mpr ⟨p, hpT, hqp, hqN⟩
  exact measure_mono_null hcov ((measure_biUnion_null_iff hT_cnt).mpr fun p _ => hV0 p)

/-! ### Circulation of `v = Im(conj P · D_A P) / |P|^2` on a regular level set -/

/-- For a polynomial complex field `P` with boundary winding number `n` and `|P| > t₀` on `∂B_R`,
    and a `C^∞` gauge field `A = (A1, A2)`, on any regular level set `Γ_c` (`0 < c < t₀^2`):
    `∑_k ∫_0^{L_k} v(γ_k s) · γ_k'(s) ds = 2π n - ∫_{S_c} B`, where `v = Im(conj P · D_A P) / |P|^2`. -/
lemma sublevel_circulation {pRe pIm : Polynomial (Polynomial ℝ)} {A1 A2 : ℂ → ℝ}
    (hA1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A1)
    (hA2 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A2)
    {R t₀ c : ℝ} (hR : 0 < R) (hc : 0 < c) (hct : c < t₀ ^ 2) {n : ℤ}
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 →
      t₀ ^ 2 < poly2Eval pRe p ^ 2 + poly2Eval pIm p ^ 2)
    (hwind :
      let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
            (‖P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ)) *
          deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
            (‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ).im =
        2 * Real.pi * (n : ℝ))
    (hreg : ∀ p ∈ levelSet2 (fun q => poly2Eval pRe q ^ 2 + poly2Eval pIm q ^ 2) R c,
      fderiv ℝ (fun q => poly2Eval pRe q ^ 2 + poly2Eval pIm q ^ 2) p ≠ 0)
    {m : ℕ} {L : Fin m → ℝ} {γ : Fin m → ℝ → ℝ × ℝ}
    (hL : ∀ k, 0 < L k) (hγ_cd : ∀ k, ContDiff ℝ 2 (γ k))
    (hγ_per : ∀ k s, γ k (s + L k) = γ k s)
    (hγ_mem : ∀ k s, γ k s ∈ levelSet2 (fun q => poly2Eval pRe q ^ 2 + poly2Eval pIm q ^ 2) R c)
    (hγ_der : ∀ k s, HasDerivAt (γ k) (tangG (fun q => poly2Eval pRe q ^ 2 + poly2Eval pIm q ^ 2) (γ k s)) s)
    (hγ_inj : ∀ k s₁ s₂, s₁ ∈ Ico 0 (L k) → s₂ ∈ Ico 0 (L k) → γ k s₁ = γ k s₂ → s₁ = s₂)
    (hγ_disj : ∀ k₁ k₂ s₁ s₂, γ k₁ s₁ = γ k₂ s₂ → k₁ = k₂)
    (hγ_cov : (⋃ k : Fin m, γ k '' Ico 0 (L k)) = levelSet2 (fun q => poly2Eval pRe q ^ 2 + poly2Eval pIm q ^ 2) R c) :
    let u := poly2Eval pRe
    let v := poly2Eval pIm
    let g := fun r => u r ^ 2 + v r ^ 2
    let ω1 := fun r => (u r * gradGx v r - v r * gradGx u r) / g r
    let ω2 := fun r => (u r * gradGy v r - v r * gradGy u r) / g r
    let a1 := fun r => A1 ⟨r.1, r.2⟩
    let a2 := fun r => A2 ⟨r.1, r.2⟩
    ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      (((ω1 (γ k s) - a1 (γ k s)) * (tangG g (γ k s)).1) +
        ((ω2 (γ k s) - a2 (γ k s)) * (tangG g (γ k s)).2)) =
    2 * Real.pi * (n : ℝ) - ∫ p in sublevel2 g R c, (gradGx a2 p - gradGy a1 p) := by
  intro u v g ω1 ω2 a1 a2
  have hg_cd : ContDiff ℝ 2 g := (((contDiff_poly2Eval pRe).pow 2).add ((contDiff_poly2Eval pIm).pow 2)).of_le (by norm_num)
  have hbd_c : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → c < g p := fun p hp hR' =>
    lt_trans hct (hbd p hp hR')
  -- Step 1: Green on `sublevel2` for `A = (a1, a2)`
  have hA_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ => (a1 q, a2 q)) := by
    have htoC : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) :=
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.of_le le_top
    exact ((hA1.comp htoC).prodMk (hA2.comp htoC)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hgreen_A := green_sublevel hg_cd hbd_c hreg hL hγ_cd hγ_per hγ_mem hγ_der hγ_inj hγ_disj hγ_cov hA_cd
  -- Step 2: Regularized `F = χ(g) • (ω1, ω2)` (globally `C^1`, equals `(ω1, ω2)` on `{g ≥ 3c/4}`)!
  let χ : ℝ → ℝ := smoothStep (c / 2) (3 * c / 4)
  have hc_lt : c / 2 < 3 * c / 4 := by linarith only [hc]
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := smoothStep_contDiff hc_lt
  have hχ0 : ∀ x : ℝ, x ≤ c / 2 → χ x = 0 := fun x hx => smoothStep_of_le hc_lt hx
  have hχ1 : ∀ x : ℝ, 3 * c / 4 ≤ x → χ x = 1 := fun x hx => smoothStep_of_ge hc_lt hx
  let F : ℝ × ℝ → ℝ × ℝ := fun q => if g q < c / 4 then (0, 0) else (χ (g q) * ω1 q, χ (g q) * ω2 q)
  have hω_cd : ∀ q : ℝ × ℝ, 0 < g q → ContDiffAt ℝ 2 (fun r => (ω1 r, ω2 r)) q := fun q hq => by
    have hu : ContDiffAt ℝ 2 u q := ((contDiff_poly2Eval pRe).of_le (by norm_num)).contDiffAt
    have hv : ContDiffAt ℝ 2 v q := ((contDiff_poly2Eval pIm).of_le (by norm_num)).contDiffAt
    have hg1 : ContDiffAt ℝ 2 g q := (hu.pow 2).add (hv.pow 2)
    have hux : ContDiffAt ℝ 2 (gradGx u) q := by
      have : gradGx u = poly2Eval (poly2DerivX pRe) := funext (gradGx_poly2Eval pRe)
      rw [this]; exact ((contDiff_poly2Eval _).of_le (by norm_num)).contDiffAt
    have huy : ContDiffAt ℝ 2 (gradGy u) q := by
      have : gradGy u = poly2Eval pRe.derivative := funext (gradGy_poly2Eval pRe)
      rw [this]; exact ((contDiff_poly2Eval _).of_le (by norm_num)).contDiffAt
    have hvx : ContDiffAt ℝ 2 (gradGx v) q := by
      have : gradGx v = poly2Eval (poly2DerivX pIm) := funext (gradGx_poly2Eval pIm)
      rw [this]; exact ((contDiff_poly2Eval _).of_le (by norm_num)).contDiffAt
    have hvy : ContDiffAt ℝ 2 (gradGy v) q := by
      have : gradGy v = poly2Eval pIm.derivative := funext (gradGy_poly2Eval pIm)
      rw [this]; exact ((contDiff_poly2Eval _).of_le (by norm_num)).contDiffAt
    exact (((hu.mul hvx).sub (hv.mul hux)).div hg1 hq.ne').prodMk
      (((hu.mul hvy).sub (hv.mul huy)).div hg1 hq.ne')
  have hF_cd : ContDiff ℝ 2 F := contDiff_iff_contDiffAt.mpr fun q => by
    by_cases hlt : g q < c / 2
    · exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt hg_cd.continuous continuous_const).mem_nhds hlt] with r hr
        dsimp only [F]; split_ifs with h1
        · rfl
        · rw [hχ0 (g r) hr.le]; simp)
    · push Not at hlt
      have hpos : 0 < g q := by linarith only [hc, hlt]
      exact (((hχ_cd.of_le (by norm_num)).contDiffAt.comp q hg_cd.contDiffAt).smul (hω_cd q hpos)).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const hg_cd.continuous).mem_nhds (by linarith only [hc, hlt] : c / 4 < g q)] with r hr
        have hnot : ¬g r < c / 4 := not_lt.mpr hr.le
        change (if g r < c / 4 then ((0 : ℝ), (0 : ℝ)) else (χ (g r) * ω1 r, χ (g r) * ω2 r)) =
          (χ (g r) * ω1 r, χ (g r) * ω2 r)
        exact ite_eq_right hnot)
  have hF_eq_ω : ∀ q : ℝ × ℝ, 3 * c / 4 < g q → F =ᶠ[nhds q] fun r => (ω1 r, ω2 r) := fun q hq => by
    filter_upwards [(isOpen_lt continuous_const hg_cd.continuous).mem_nhds hq] with r hr
    have hnot : ¬g r < c / 4 := not_lt.mpr (by linarith only [hc, show 3 * c / 4 < g r from hr])
    change (if g r < c / 4 then ((0 : ℝ), (0 : ℝ)) else (χ (g r) * ω1 r, χ (g r) * ω2 r)) = (ω1 r, ω2 r)
    rw [ite_eq_right hnot, hχ1 (g r) hr.le, one_mul, one_mul]
  have hgreen_F := green_sublevel hg_cd hbd_c hreg hL hγ_cd hγ_per hγ_mem hγ_der hγ_inj hγ_disj hγ_cov (hF_cd.of_le (by norm_num))
  have hRHS_F : ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      ((F (γ k s)).1 * (tangG g (γ k s)).1 + (F (γ k s)).2 * (tangG g (γ k s)).2) =
      ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
        (ω1 (γ k s) * (tangG g (γ k s)).1 + ω2 (γ k s) * (tangG g (γ k s)).2) :=
    Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun s _ => by
      have he := (hF_eq_ω (γ k s) (by have hm := (hγ_mem k s).2; linarith only [hm, hc])).eq_of_nhds
      rw [he]
  -- Apply `green_disc` on `ball2 R` to `F`!
  let F1c : ℂ → ℝ := fun z => (F (z.re, z.im)).1
  let F2c : ℂ → ℝ := fun z => (F (z.re, z.im)).2
  have hF1_cd : ContDiff ℝ 2 F1c := (contDiff_fst.comp hF_cd).comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)
  have hF2_cd : ContDiff ℝ 2 F2c := (contDiff_snd.comp hF_cd).comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)
  have hgd := green_disc hR hF1_cd hF2_cd
  have hcurl_zero_ann : ∀ p : ℝ × ℝ, c ≤ g p →
      gradGx (fun q => (F q).2) p - gradGy (fun q => (F q).1) p = 0 := fun p hp => by
    have he := hF_eq_ω p (by linarith)
    have h1 : gradGx (fun q => (F q).2) p = gradGx ω2 p := by
      unfold gradGx
      have he2 : (fun q => (F q).2) =ᶠ[nhds p] ω2 := he.mono fun r hr => congr_arg Prod.snd hr
      rw [he2.fderiv_eq]
    have h2 : gradGy (fun q => (F q).1) p = gradGy ω1 p := by
      unfold gradGy
      have he1 : (fun q => (F q).1) =ᶠ[nhds p] ω1 := he.mono fun r hr => congr_arg Prod.fst hr
      rw [he1.fderiv_eq]
    rw [h1, h2]; exact poly2_curl_omega_zero pRe pIm (by linarith)
  -- `∫_{ball2 R} curl F = ∫_{sublevel2 g R c} curl F`
  have hdisc_eq_sub : ∫ z in Metric.ball (0 : ℂ) R, (dx F2c z - dy F1c z) =
      ∫ p in sublevel2 g R c, (gradGx (fun q => (F q).2) p - gradGy (fun q => (F q).1) p) := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hdx_eq : ∀ z : ℂ, dx F2c z = gradGx (fun q => (F q).2) (z.re, z.im) := fun z => by
      unfold dx gradGx
      have hd := ((contDiff_snd.comp hF_cd).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        (((hasDerivAt_id 0).const_add z.re).prodMk (hasDerivAt_const 0 z.im))
      have heq : (fun t : ℝ => F2c (z + (t : ℂ))) = (Prod.snd ∘ F) ∘ fun t : ℝ => (z.re + id t, z.im) := funext fun t => by simp [F2c]
      rw [heq]; simpa only [Function.comp_def, id_eq, add_zero] using hd.deriv
    have hdy_eq : ∀ z : ℂ, dy F1c z = gradGy (fun q => (F q).1) (z.re, z.im) := fun z => by
      unfold dy gradGy
      have hd := ((contDiff_fst.comp hF_cd).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 z.re).prodMk ((hasDerivAt_id 0).const_add z.im))
      have heq : (fun t : ℝ => F1c (z + Complex.I * (t : ℂ))) = (Prod.fst ∘ F) ∘ fun t : ℝ => (z.re, z.im + id t) := funext fun t => by simp [F1c]
      rw [heq]; simpa only [Function.comp_def, id_eq, add_zero] using hd.deriv
    have hpre : Metric.ball (0 : ℂ) R = Complex.measurableEquivRealProd ⁻¹' ball2 R := by
      ext z; simp only [Metric.mem_ball, dist_zero_right, Set.mem_preimage, ball2]
      change ‖z‖ < R ↔ z.re ^ 2 + z.im ^ 2 < R ^ 2
      have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq]; exact ⟨fun h => by nlinarith [norm_nonneg z], fun h => by nlinarith [norm_nonneg z]⟩
    have h1 : ∫ z in Metric.ball (0 : ℂ) R, (dx F2c z - dy F1c z) =
        ∫ p in ball2 R, (gradGx (fun q => (F q).2) p - gradGy (fun q => (F q).1) p) := by
      rw [hpre]; simp_rw [hdx_eq, hdy_eq]
      exact hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p => gradGx (fun q => (F q).2) p - gradGy (fun q => (F q).1) p) (ball2 R)
    rw [h1]
    have hS_m : MeasurableSet (sublevel2 g R c) := ((isOpen_ball2 R).inter (isOpen_lt hg_cd.continuous continuous_const)).measurableSet
    have hsub : sublevel2 g R c ⊆ ball2 R := fun _ hp => hp.1
    rw [show sublevel2 g R c = ball2 R ∩ sublevel2 g R c from (inter_eq_right.mpr hsub).symm,
      ← setIntegral_indicator hS_m]
    refine setIntegral_congr_fun (isOpen_ball2 R).measurableSet fun p hp => ?_
    by_cases hpc : g p < c
    · exact (Set.indicator_of_mem (s := sublevel2 g R c) ⟨hp, hpc⟩ (fun p => gradGx (fun q => (F q).2) p - gradGy (fun q => (F q).1) p)).symm
    · rw [Set.indicator_of_notMem (s := sublevel2 g R c) (fun hs => hpc hs.2)]
      exact hcurl_zero_ann p (le_of_not_gt hpc)
  -- Boundary integral in `green_disc` equals `hwind = 2π n`!
  have hbdr_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      R * (-Real.sin θ * F1c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
            Real.cos θ * F2c ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      2 * Real.pi * (n : ℝ) := by
    rw [← hwind]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hre_all : ∀ t : ℝ, ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re = R * Real.cos t := fun t => by
      rw [mul_comm Complex.I (t : ℂ), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have him_all : ∀ t : ℝ, ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im = R * Real.sin t := fun t => by
      rw [mul_comm Complex.I (t : ℂ), Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have hzr : z.re = R * Real.cos θ := hre_all θ
    have hzi : z.im = R * Real.sin θ := him_all θ
    have hz_bd : (z.re, z.im) ∈ closedBall2 R ∧ z.re ^ 2 + z.im ^ 2 = R ^ 2 := by
      have he : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by rw [hzr, hzi]; nlinarith [Real.cos_sq_add_sin_sq θ]
      exact ⟨he.le, he⟩
    have hgz_gt : 3 * c / 4 < g (z.re, z.im) := by
      have := hbd (z.re, z.im) hz_bd.1 hz_bd.2; linarith
    have hFe := (hF_eq_ω (z.re, z.im) hgz_gt).eq_of_nhds
    let P : ℂ → ℂ := fun w => ⟨poly2Eval pRe (w.re, w.im), poly2Eval pIm (w.re, w.im)⟩
    have hnorm_sq : ‖P z‖ ^ 2 = g (z.re, z.im) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [P, g, u, v]; ring
    have hPz_pos : 0 < ‖P z‖ := by
      by_contra hle; push Not at hle
      have : ‖P z‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [this, zero_pow (by decide : 2 ≠ 0)] at hnorm_sq; linarith
    have hP_d : HasDerivAt (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
        ⟨gradGx u (z.re, z.im) * (-R * Real.sin θ) + gradGy u (z.re, z.im) * (R * Real.cos θ),
         gradGx v (z.re, z.im) * (-R * Real.sin θ) + gradGy v (z.re, z.im) * (R * Real.cos θ)⟩ θ := by
      have hre_d : HasDerivAt (fun t : ℝ => ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re) (-R * Real.sin θ) θ := by
        rw [funext hre_all]; exact ((Real.hasDerivAt_cos θ).const_mul R).congr_deriv (by ring)
      have him_d : HasDerivAt (fun t : ℝ => ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im) (R * Real.cos θ) θ := by
        rw [funext him_all]; exact ((Real.hasDerivAt_sin θ).const_mul R).congr_deriv (by ring)
      have h1 := ((contDiff_poly2Eval pRe).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ (hre_d.prodMk him_d)
      have h2 := ((contDiff_poly2Eval pIm).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ (hre_d.prodMk him_d)
      rw [fderiv_apply_eq_gradG] at h1 h2
      have hPc : (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
          fun t : ℝ => (u (((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re, ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im) : ℂ) +
            (v (((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re, ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im) : ℂ) * Complex.I :=
        funext fun t => Complex.ext (by simp [P, u]) (by simp [P, v])
      rw [hPc]
      exact (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).congr_deriv (Complex.ext
        (by simp [u, z, ← Complex.ofReal_sin, ← Complex.ofReal_cos])
        (by simp [v, z, ← Complex.ofReal_sin, ← Complex.ofReal_cos]))
    have hψ_im : (starRingEnd ℂ (P z / (‖P z‖ : ℂ)) *
        deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
          (‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ).im =
        (starRingEnd ℂ (P z) * deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) θ).im / ‖P z‖ ^ 2 := by
      have hnm_d : DifferentiableAt ℝ (fun t : ℝ => ‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) θ := by
        have hre_p : HasDerivAt (fun t : ℝ => (P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).re) _ θ :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hP_d
        have him_p : HasDerivAt (fun t : ℝ => (P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).im) _ θ :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hP_d
        have hsq_d := (hre_p.pow 2).add (him_p.pow 2)
        have hsq_pos : 0 < (P z).re ^ 2 + (P z).im ^ 2 := by
          have : (P z).re ^ 2 + (P z).im ^ 2 = ‖P z‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [this]; positivity
        have heq : (fun t : ℝ => ‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) =
            fun t : ℝ => Real.sqrt ((P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).re ^ 2 +
              (P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).im ^ 2) :=
          funext fun t => by
            rw [show (P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).re ^ 2 +
                (P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))).im ^ 2 =
                ‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, Real.sqrt_sq (norm_nonneg _)]
        rw [heq]; exact (hsq_d.sqrt hsq_pos.ne').differentiableAt
      have hdiv_d := (hP_d.div (hnm_d.hasDerivAt.ofReal_comp) (Complex.ofReal_ne_zero.mpr hPz_pos.ne')).deriv
      change deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
          (‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ = _ at hdiv_d
      rw [hdiv_d]
      set w := P z
      set w' := deriv (fun t : ℝ => P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) θ
      set nr := deriv (fun t : ℝ => ‖P ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖) θ
      have h1 : starRingEnd ℂ (w / (‖w‖ : ℂ)) * ((w' * (‖w‖ : ℂ) - w * (nr : ℂ)) / ((‖w‖ : ℂ) ^ 2)) =
          (starRingEnd ℂ w * w') / ((‖w‖ ^ 2 : ℝ) : ℂ) -
          (((nr / ‖w‖ : ℝ) : ℂ)) := by
        rw [map_div₀, Complex.conj_ofReal]
        have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPz_pos.ne'
        have hmc : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
        push_cast at hmc ⊢; field_simp [hne]; linear_combination -↑nr * hmc
      have h2 := hP_d.deriv
      change w' = _ at h2
      rw [← h2, h1, Complex.sub_im, Complex.ofReal_im, sub_zero,
        show (starRingEnd ℂ w * w') / ((‖w‖ ^ 2 : ℝ) : ℂ) = (‖w‖ ^ 2)⁻¹ • (starRingEnd ℂ w * w') by
          rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div],
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, inv_mul_eq_div]
    rw [hψ_im, hP_d.deriv, hnorm_sq]
    dsimp [F1c, F2c]; rw [hFe]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, P, u, v, ω1, ω2]
    ring
  -- Combine `hgreen_F`, `hdisc_eq_sub`, `hgd`, `hbdr_eq`, `hgreen_A`!
  have hω_int : ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      (ω1 (γ k s) * (tangG g (γ k s)).1 + ω2 (γ k s) * (tangG g (γ k s)).2) = 2 * Real.pi * (n : ℝ) := by
    rw [← hRHS_F, ← hgreen_F, ← hdisc_eq_sub, hgd, hbdr_eq]
  have htk_cont : ∀ k : Fin m, Continuous (fun s => tangG g (γ k s)) := fun k => by
    have : (fun s => tangG g (γ k s)) = deriv (γ k) := funext fun s => (hγ_der k s).deriv.symm
    rw [this]; exact (hγ_cd k).continuous_deriv (by norm_num)
  have hsub_sum : ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      (((ω1 (γ k s) - a1 (γ k s)) * (tangG g (γ k s)).1) +
        ((ω2 (γ k s) - a2 (γ k s)) * (tangG g (γ k s)).2)) =
      (∑ k : Fin m, ∫ s in (0 : ℝ)..L k, (ω1 (γ k s) * (tangG g (γ k s)).1 + ω2 (γ k s) * (tangG g (γ k s)).2)) -
      (∑ k : Fin m, ∫ s in (0 : ℝ)..L k, (a1 (γ k s) * (tangG g (γ k s)).1 + a2 (γ k s) * (tangG g (γ k s)).2)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi1 : IntervalIntegrable (fun s => ω1 (γ k s) * (tangG g (γ k s)).1 + ω2 (γ k s) * (tangG g (γ k s)).2) volume 0 (L k) := by
      have hc : Continuous (fun s => ω1 (γ k s) * (tangG g (γ k s)).1 + ω2 (γ k s) * (tangG g (γ k s)).2) := by
        have hc1 : Continuous (fun s => ω1 (γ k s)) :=
          continuous_iff_continuousAt.mpr fun s =>
            ((contDiffAt_fst.comp (γ k s) (hω_cd (γ k s) (by have hm : poly2Eval pRe (γ k s) ^ 2 + poly2Eval pIm (γ k s) ^ 2 = c := (hγ_mem k s).2; change 0 < poly2Eval pRe (γ k s) ^ 2 + poly2Eval pIm (γ k s) ^ 2; linarith))).continuousAt.comp (hγ_der k s).continuousAt)
        have hc2 : Continuous (fun s => ω2 (γ k s)) :=
          continuous_iff_continuousAt.mpr fun s =>
            ((contDiffAt_snd.comp (γ k s) (hω_cd (γ k s) (by have hm : poly2Eval pRe (γ k s) ^ 2 + poly2Eval pIm (γ k s) ^ 2 = c := (hγ_mem k s).2; change 0 < poly2Eval pRe (γ k s) ^ 2 + poly2Eval pIm (γ k s) ^ 2; linarith))).continuousAt.comp (hγ_der k s).continuousAt)
        exact (hc1.mul (continuous_fst.comp (htk_cont k))).add (hc2.mul (continuous_snd.comp (htk_cont k)))
      exact hc.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => a1 (γ k s) * (tangG g (γ k s)).1 + a2 (γ k s) * (tangG g (γ k s)).2) volume 0 (L k) :=
      ((((contDiff_fst.comp hA_cd).continuous.comp (hγ_cd k).continuous).mul (continuous_fst.comp (htk_cont k))).add
       (((contDiff_snd.comp hA_cd).continuous.comp (hγ_cd k).continuous).mul (continuous_snd.comp (htk_cont k)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [hsub_sum, hω_int, ← hgreen_A]

/-! ### Pointwise covariant-derivative splitting along `(ν, τ)` on a level set -/

lemma cov_sq_ge_normal_plus_tang {pRe pIm : Polynomial (Polynomial ℝ)} {A1 A2 : ℂ → ℝ}
    {q : ℝ × ℝ} (hpos : 0 < poly2Eval pRe q ^ 2 + poly2Eval pIm q ^ 2)
    (hng : 0 < normGradG (fun r => poly2Eval pRe r ^ 2 + poly2Eval pIm r ^ 2) q) :
    let u := poly2Eval pRe
    let v := poly2Eval pIm
    let g := fun r => u r ^ 2 + v r ^ 2
    let P : ℂ → ℂ := fun z => ⟨u (z.re, z.im), v (z.re, z.im)⟩
    let dxP : ℂ := ⟨gradGx u q, gradGx v q⟩
    let dyP : ℂ := ⟨gradGy u q, gradGy v q⟩
    let Dx : ℂ := dxP - Complex.I * (A1 ⟨q.1, q.2⟩ : ℂ) * P ⟨q.1, q.2⟩
    let Dy : ℂ := dyP - Complex.I * (A2 ⟨q.1, q.2⟩ : ℂ) * P ⟨q.1, q.2⟩
    let ω1 := (u q * gradGx v q - v q * gradGx u q) / g q
    let ω2 := (u q * gradGy v q - v q * gradGy u q) / g q
    let v1 := ω1 - A1 ⟨q.1, q.2⟩
    let v2 := ω2 - A2 ⟨q.1, q.2⟩
    normGradG g q ^ 2 / (4 * g q) + g q * (v1 * (tangG g q).1 + v2 * (tangG g q).2) ^ 2 ≤
      ‖Dx‖ ^ 2 + ‖Dy‖ ^ 2 := by
  intro u v g P dxP dyP Dx Dy ω1 ω2 v1 v2
  have hgx : gradGx g q = 2 * (u q * gradGx u q + v q * gradGx v q) := by
    have h1 : HasDerivAt (fun t : ℝ => u (t, q.2)) (gradGx u q) q.1 := by
      rw [gradGx_poly2Eval]; exact poly2Eval_hasDerivAt_x pRe q.1 q.2
    have h2 : HasDerivAt (fun t : ℝ => v (t, q.2)) (gradGx v q) q.1 := by
      rw [gradGx_poly2Eval]; exact poly2Eval_hasDerivAt_x pIm q.1 q.2
    have hd : HasDerivAt (fun t : ℝ => g (t, q.2)) (2 * (u q * gradGx u q + v q * gradGx v q)) q.1 :=
      ((h1.pow 2).add (h2.pow 2)).congr_deriv (by
        change (2 : ℝ) * u q ^ (2 - 1) * gradGx u q + (2 : ℝ) * v q ^ (2 - 1) * gradGx v q = _
        norm_num; ring)
    have hfg := (((contDiff_poly2Eval pRe).pow 2).add ((contDiff_poly2Eval pIm).pow 2)).differentiable (by norm_num) |>.differentiableAt (x := q) |>.hasFDerivAt
    have hg1 : HasDerivAt (fun t : ℝ => g (t, q.2)) (gradGx g q) q.1 :=
      (hfg.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    exact hg1.unique hd
  have hgy : gradGy g q = 2 * (u q * gradGy u q + v q * gradGy v q) := by
    have h1 : HasDerivAt (fun t : ℝ => u (q.1, t)) (gradGy u q) q.2 := by
      rw [gradGy_poly2Eval]; exact poly2Eval_hasDerivAt_y pRe q.1 q.2
    have h2 : HasDerivAt (fun t : ℝ => v (q.1, t)) (gradGy v q) q.2 := by
      rw [gradGy_poly2Eval]; exact poly2Eval_hasDerivAt_y pIm q.1 q.2
    have hd : HasDerivAt (fun t : ℝ => g (q.1, t)) (2 * (u q * gradGy u q + v q * gradGy v q)) q.2 :=
      ((h1.pow 2).add (h2.pow 2)).congr_deriv (by
        change (2 : ℝ) * u q ^ (2 - 1) * gradGy u q + (2 : ℝ) * v q ^ (2 - 1) * gradGy v q = _
        norm_num; ring)
    have hfg := (((contDiff_poly2Eval pRe).pow 2).add ((contDiff_poly2Eval pIm).pow 2)).differentiable (by norm_num) |>.differentiableAt (x := q) |>.hasFDerivAt
    have hg1 : HasDerivAt (fun t : ℝ => g (q.1, t)) (gradGy g q) q.2 :=
      (hfg.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    exact hg1.unique hd
  -- Exact algebraic identity: `|D_x P|^2 + |D_y P|^2 = |∇g|^2 / (4g) + g (v1^2 + v2^2)`!
  have hDx_sq : ‖Dx‖ ^ 2 = (gradGx g q) ^ 2 / (4 * g q) + g q * v1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Dx, dxP, P, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, v1, ω1, hgx]
    have hne : g q ≠ 0 := hpos.ne'
    dsimp [g] at hne ⊢; field_simp [hne]; ring
  have hDy_sq : ‖Dy‖ ^ 2 = (gradGy g q) ^ 2 / (4 * g q) + g q * v2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Dy, dyP, P, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, v2, ω2, hgy]
    have hne : g q ≠ 0 := hpos.ne'
    dsimp [g] at hne ⊢; field_simp [hne]; ring
  rw [hDx_sq, hDy_sq, show gradGx g q ^ 2 / (4 * g q) + g q * v1 ^ 2 + (gradGy g q ^ 2 / (4 * g q) + g q * v2 ^ 2) =
      (gradGx g q ^ 2 + gradGy g q ^ 2) / (4 * g q) + g q * (v1 ^ 2 + v2 ^ 2) by ring, ← normGradG_sq]
  have hcs : (v1 * (tangG g q).1 + v2 * (tangG g q).2) ^ 2 ≤ v1 ^ 2 + v2 ^ 2 := by
    have ht1 : (tangG g q).1 ^ 2 + (tangG g q).2 ^ 2 = 1 := tangG_euclid_norm hng
    nlinarith [sq_nonneg (v1 * (tangG g q).2 - v2 * (tangG g q).1)]
  nlinarith [hpos.le]

end GeoSmoothTypeOne
