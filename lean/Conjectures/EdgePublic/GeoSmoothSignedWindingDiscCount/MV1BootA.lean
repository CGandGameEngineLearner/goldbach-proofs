import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Compact
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Arzela

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-- Hypothesis bundle for a rescaled radial-gauge minimizer on `ball 0 ρ`. -/
structure MV1FieldHyp (l u C_ψ C_m ρ : ℝ) (W : Field) (b h : ℝ) : Prop where
  ok : okS W
  hb : b ∈ Set.Icc l u
  hh1 : 1 ≤ h
  hnorm : ∀ X ∈ Metric.ball (0 : ℂ) ρ, ‖W.1 X‖ ≤ 1
  hcov : ∀ X ∈ Metric.ball (0 : ℂ) ρ, ‖covX W X‖ ^ 2 + ‖covY W X‖ ^ 2 ≤ C_ψ ^ 2
  hBbd : ∀ X ∈ Metric.ball (0 : ℂ) ρ, |B W X - 1| ≤ C_m / h
  ha1 : ∀ X : ℂ, W.2.1 X = -X.im * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X)
  ha2 : ∀ X : ℂ, W.2.2 X = X.re * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X)
  hdxB : ∀ X ∈ Metric.ball (0 : ℂ) ρ, dx (B W) X = -(starRingEnd ℂ (W.1 X) * covY W X).im / h
  hdyB : ∀ X ∈ Metric.ball (0 : ℂ) ρ, dy (B W) X = (starRingEnd ℂ (W.1 X) * covX W X).im / h
  hpde : ∀ X ∈ Metric.ball (0 : ℂ) ρ, lapc W.1 X =
    2 * Complex.I * ((W.2.1 X : ℂ) * dxc W.1 X + (W.2.2 X : ℂ) * dyc W.1 X) +
    Complex.I * ((dx W.2.1 X + dy W.2.2 X : ℝ) : ℂ) * W.1 X +
    ((W.2.1 X ^ 2 + W.2.2 X ^ 2 : ℝ) : ℂ) * W.1 X -
    ((1 / b * (1 - ‖W.1 X‖ ^ 2) : ℝ) : ℂ) * W.1 X

/-- `dx` commutes with radial integration `X ↦ ∫_0^1 t^k f(tX) dt`. -/
lemma dx_rad_int (k : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (X : ℂ) :
    dx (fun Y => ∫ t in (0 : ℝ)..1, t ^ k * f ((t : ℂ) * Y)) X =
      ∫ t in (0 : ℝ)..1, t ^ (k + 1) * dx f ((t : ℂ) * X) := by
  let F : ℝ → ℝ → ℝ := fun s t => t ^ k * f ((t : ℂ) * (X + (s : ℂ)))
  let F' : ℝ → ℝ → ℝ := fun s t => t ^ (k + 1) * dx f ((t : ℂ) * (X + (s : ℂ)))
  have hF'_cont : Continuous (Function.uncurry F') := by
    dsimp [F', Function.uncurry]
    have harg : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) * (X + (p.1 : ℂ))) := by fun_prop
    exact (continuous_snd.pow (k + 1)).mul ((cont_of_sm (contDiff_dx hf)).comp harg)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) hF'_cont.continuousOn
  have hc_s : ∀ s : ℝ, Continuous (fun t : ℝ => t ^ k * f ((t : ℂ) * (X + (s : ℂ)))) := fun s =>
    (continuous_id.pow k).mul ((cont_of_sm hf).comp (by fun_prop))
  have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (hc_s s).aestronglyMeasurable)
    ((hc_s 0).intervalIntegrable 0 1)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact hM (s, t) ⟨⟨by linarith [abs_lt.mp hs], by linarith [abs_lt.mp hs]⟩, ⟨ht.1.le, ht.2⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ s _ => by
      have h1 := hasDerivAt_x hf ((t : ℂ) * X) (t * s)
      have h2 := h1.comp s ((hasDerivAt_id s).const_mul t)
      have h3 : HasDerivAt (fun u : ℝ => f ((t : ℂ) * (X + (u : ℂ))))
          (t * dx f ((t : ℂ) * (X + (s : ℂ)))) s :=
        (h2.congr_of_eventuallyEq (Eventually.of_forall fun u => by congr 1; push_cast; ring)).congr_deriv
          (by have : (t : ℂ) * X + ((t * s : ℝ) : ℂ) = (t : ℂ) * (X + (s : ℂ)) := by push_cast; ring
              rw [this]; ring)
      exact (h3.const_mul (t ^ k)).congr_deriv (by ring))).2
  simpa [dx, F, F'] using hdiff.deriv

/-- `dy` commutes with radial integration `X ↦ ∫_0^1 t^k f(tX) dt`. -/
lemma dy_rad_int (k : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (X : ℂ) :
    dy (fun Y => ∫ t in (0 : ℝ)..1, t ^ k * f ((t : ℂ) * Y)) X =
      ∫ t in (0 : ℝ)..1, t ^ (k + 1) * dy f ((t : ℂ) * X) := by
  let F : ℝ → ℝ → ℝ := fun s t => t ^ k * f ((t : ℂ) * (X + Complex.I * (s : ℂ)))
  let F' : ℝ → ℝ → ℝ := fun s t => t ^ (k + 1) * dy f ((t : ℂ) * (X + Complex.I * (s : ℂ)))
  have hF'_cont : Continuous (Function.uncurry F') := by
    dsimp [F', Function.uncurry]
    have harg : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) * (X + Complex.I * (p.1 : ℂ))) := by fun_prop
    exact (continuous_snd.pow (k + 1)).mul ((cont_of_sm (contDiff_dy hf)).comp harg)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) hF'_cont.continuousOn
  have hc_s : ∀ s : ℝ, Continuous (fun t : ℝ => t ^ k * f ((t : ℂ) * (X + Complex.I * (s : ℂ)))) := fun s =>
    (continuous_id.pow k).mul ((cont_of_sm hf).comp (by fun_prop))
  have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (hc_s s).aestronglyMeasurable)
    ((hc_s 0).intervalIntegrable 0 1)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact hM (s, t) ⟨⟨by linarith [abs_lt.mp hs], by linarith [abs_lt.mp hs]⟩, ⟨ht.1.le, ht.2⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ s _ => by
      have h1 := hasDerivAt_y hf ((t : ℂ) * X) (t * s)
      have h2 := h1.comp s ((hasDerivAt_id s).const_mul t)
      have h3 : HasDerivAt (fun u : ℝ => f ((t : ℂ) * (X + Complex.I * (u : ℂ))))
          (t * dy f ((t : ℂ) * (X + Complex.I * (s : ℂ)))) s :=
        (h2.congr_of_eventuallyEq (Eventually.of_forall fun u => by congr 1; push_cast; ring)).congr_deriv
          (by have : (t : ℂ) * X + Complex.I * ((t * s : ℝ) : ℂ) =
                (t : ℂ) * (X + Complex.I * (s : ℂ)) := by push_cast; ring
              rw [this]; ring)
      exact (h3.const_mul (t ^ k)).congr_deriv (by ring))).2
  simpa [dy, F, F'] using hdiff.deriv

lemma contDiff_rad_int_pow (k : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    ContDiff ℝ sm (fun X : ℂ => ∫ t in (0 : ℝ)..1, t ^ k * f ((t : ℂ) * X)) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => p.2 ^ k * f ((p.2 : ℂ) * p.1)) :=
    (contDiff_snd.pow k).mul
      (hf.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_fst))
  exact hc.parametric_intervalIntegral

lemma iterD_rad_int (p q k : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    iterD p q (fun X => ∫ t in (0 : ℝ)..1, t ^ k * f ((t : ℂ) * X)) =
      fun X => ∫ t in (0 : ℝ)..1, t ^ (k + p + q) * iterD p q f ((t : ℂ) * X) := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => simp [iterD]
    | succ q ih =>
      funext X; change dy (iterD 0 q _) X = _
      rw [ih, dy_rad_int (k + 0 + q) (contDiff_iterD 0 q hf) X]
      congr 1
  | succ p ih =>
    funext X; change dx (iterD p q _) X = _
    rw [ih q, dx_rad_int (k + p + q) (contDiff_iterD p q hf) X]
    congr 1; ext t; rw [show k + (p + 1) + q = k + p + q + 1 by omega]; rfl

/-- `L²` contraction bound for radial averaging `X ↦ ∫_0^1 t^(k+1) g(tX) dt` on `ball 0 R`. -/
lemma l2Norm_rad_int_le {R : ℝ} (hR : 0 < R) (k : ℕ) {g : ℂ → ℝ} (hg : ContDiff ℝ sm g) :
    l2Norm (Metric.ball (0 : ℂ) R) (fun X => ∫ t in (0 : ℝ)..1, t ^ (k + 1) * g ((t : ℂ) * X)) ≤
      l2Norm (Metric.ball (0 : ℂ) R) g := by
  have hsq_pt : ∀ X : ℂ, (∫ t in (0 : ℝ)..1, t ^ (k + 1) * g ((t : ℂ) * X)) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, t ^ (2 * k + 2) * g ((t : ℂ) * X) ^ 2 := fun X => by
    let h : ℝ → ℝ := fun t => t ^ (k + 1) * g ((t : ℂ) * X)
    have hh_c : Continuous h := (continuous_id.pow (k + 1)).mul ((cont_of_sm hg).comp (by fun_prop))
    set I := ∫ t in (0 : ℝ)..1, h t
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (h t - I) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hexp : (fun t : ℝ => (h t - I) ^ 2) = fun t => h t ^ 2 - 2 * I * h t + I ^ 2 :=
      funext fun _ => by ring
    have hi_sq : IntervalIntegrable (fun t : ℝ => h t ^ 2) volume 0 1 :=
      (hh_c.pow 2).intervalIntegrable 0 1
    have hi_m : IntervalIntegrable (fun t : ℝ => 2 * I * h t) volume 0 1 :=
      (continuous_const.mul hh_c).intervalIntegrable 0 1
    have hi_d : IntervalIntegrable (fun t : ℝ => h t ^ 2 - 2 * I * h t) volume 0 1 :=
      hi_sq.sub hi_m
    rw [hexp, intervalIntegral.integral_add hi_d intervalIntegrable_const,
        intervalIntegral.integral_sub hi_sq hi_m,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hnn
    have hI2 : I ^ 2 ≤ ∫ t in (0 : ℝ)..1, h t ^ 2 := by linarith
    have heq : (fun t : ℝ => h t ^ 2) = fun t : ℝ => t ^ (2 * k + 2) * g ((t : ℂ) * X) ^ 2 :=
      funext fun t => by dsimp [h]; rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
    rwa [heq] at hI2
  have hint_l : IntegrableOn (fun X : ℂ => (∫ t in (0 : ℝ)..1, t ^ (k + 1) * g ((t : ℂ) * X)) ^ 2)
      (Metric.ball 0 R) :=
    (cont_of_sm ((contDiff_rad_int_pow (k + 1) hg).pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall
  have hF_cont : Continuous (fun p : ℂ × ℝ => p.2 ^ (2 * k + 2) * g ((p.2 : ℂ) * p.1) ^ 2) :=
    (continuous_snd.pow (2 * k + 2)).mul (((cont_of_sm hg).comp (by fun_prop)).pow 2)
  have hF_int : IntegrableOn (fun p : ℂ × ℝ => p.2 ^ (2 * k + 2) * g ((p.2 : ℂ) * p.1) ^ 2)
      (Metric.ball (0 : ℂ) R ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
    (hF_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R |>.prod isCompact_Icc)).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Set.Ioc_subset_Icc_self)
  have hstep_t : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∫ X in Metric.ball (0 : ℂ) R, t ^ (2 * k + 2) * g ((t : ℂ) * X) ^ 2 ≤
      ∫ Y in Metric.ball (0 : ℂ) R, g Y ^ 2 := fun t ht => by
    rw [integral_const_mul]
    have hch : ∫ X in Metric.ball (0 : ℂ) R, g ((t : ℂ) * X) ^ 2 =
        t⁻¹ ^ 2 * ∫ Y in Metric.ball (0 : ℂ) (t * R), g Y ^ 2 := by
      -- Use real 2D scaling via `Measure.integral_comp_smul`
      have hpre : (fun X : ℂ => (t : ℂ) * X) ⁻¹' Metric.ball 0 (t * R) = Metric.ball 0 R := by
        ext X; simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact ⟨fun h => lt_of_mul_lt_mul_left h ht.1.le, fun h => mul_lt_mul_of_pos_left h ht.1⟩
      have hsm := Measure.integral_comp_smul (volume : Measure ℂ)
        ((Metric.ball (0 : ℂ) (t * R)).indicator (fun Z => g Z ^ 2)) t
      rw [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (pow_pos ht.1 2)), ← inv_pow,
          smul_eq_mul, integral_indicator measurableSet_ball] at hsm
      have hl : ∫ X : ℂ, (Metric.ball 0 (t * R)).indicator (fun Z => g Z ^ 2) (t • X) =
          ∫ X in Metric.ball (0 : ℂ) R, g ((t : ℂ) * X) ^ 2 := by
        rw [← integral_indicator measurableSet_ball]; congr 1; ext X
        have hmem : t • X ∈ Metric.ball (0 : ℂ) (t * R) ↔ X ∈ Metric.ball (0 : ℂ) R := by
          rw [show t • X = (t : ℂ) * X from Complex.real_smul]
          exact Set.ext_iff.mp hpre X
        by_cases hX : X ∈ Metric.ball (0 : ℂ) R
        · rw [Set.indicator_of_mem (hmem.mpr hX), Set.indicator_of_mem hX, Complex.real_smul]
        · rw [Set.indicator_of_notMem (mt hmem.mp hX), Set.indicator_of_notMem hX]
      rwa [hl] at hsm
    rw [hch]
    have hpow : t ^ (2 * k + 2) * t⁻¹ ^ 2 = t ^ (2 * k) := by
      have htne : t ≠ 0 := ht.1.ne'
      rw [show 2 * k + 2 = 2 * k + 2 from rfl, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ htne,
          one_pow, mul_one]
    have hle1 : t ^ (2 * k) ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hmono : ∫ Y in Metric.ball (0 : ℂ) (t * R), g Y ^ 2 ≤ ∫ Y in Metric.ball (0 : ℂ) R, g Y ^ 2 :=
      setIntegral_mono_set
        (((cont_of_sm hg).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
          |>.mono_set Metric.ball_subset_closedBall)
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => Metric.ball_subset_ball (by nlinarith [ht.2]) h)
    rw [← mul_assoc, hpow]
    calc t ^ (2 * k) * ∫ Y in Metric.ball (0 : ℂ) (t * R), g Y ^ 2
        ≤ 1 * ∫ Y in Metric.ball (0 : ℂ) (t * R), g Y ^ 2 :=
          mul_le_mul_of_nonneg_right hle1 (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
      _ = ∫ Y in Metric.ball (0 : ℂ) (t * R), g Y ^ 2 := one_mul _
      _ ≤ ∫ Y in Metric.ball (0 : ℂ) R, g Y ^ 2 := hmono
  have hint_sq : ∫ X in Metric.ball (0 : ℂ) R, (∫ t in (0 : ℝ)..1, t ^ (k + 1) * g ((t : ℂ) * X)) ^ 2 ≤
      ∫ Y in Metric.ball (0 : ℂ) R, g Y ^ 2 := by
    have hF_int' : Integrable (fun p : ℂ × ℝ => p.2 ^ (2 * k + 2) * g ((p.2 : ℂ) * p.1) ^ 2)
        ((volume.restrict (Metric.ball (0 : ℂ) R)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      rwa [Measure.prod_restrict]
    have h1 : ∫ X in Metric.ball (0 : ℂ) R, (∫ t in (0 : ℝ)..1, t ^ (k + 1) * g ((t : ℂ) * X)) ^ 2 ≤
        ∫ X in Metric.ball (0 : ℂ) R, ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (2 * k + 2) * g ((t : ℂ) * X) ^ 2 := by
      refine setIntegral_mono_on hint_l hF_int'.integral_prod_left measurableSet_ball fun X _ => by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact hsq_pt X
    have hfub : ∫ X in Metric.ball (0 : ℂ) R, ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (2 * k + 2) * g ((t : ℂ) * X) ^ 2 =
        ∫ t in Set.Ioc (0 : ℝ) 1, ∫ X in Metric.ball (0 : ℂ) R, t ^ (2 * k + 2) * g ((t : ℂ) * X) ^ 2 :=
      integral_integral_swap hF_int'
    have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, ∫ X in Metric.ball (0 : ℂ) R, t ^ (2 * k + 2) * g ((t : ℂ) * X) ^ 2 ≤
        ∫ _ in Set.Ioc (0 : ℝ) 1, ∫ Y in Metric.ball (0 : ℂ) R, g Y ^ 2 :=
      setIntegral_mono_on hF_int'.integral_prod_right
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        measurableSet_Ioc hstep_t
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul] at h2
    linarith
  unfold l2Norm; exact Real.sqrt_le_sqrt hint_sq

/-- `L²` bound on `iterD p q (f * g)` via asymmetric `L²`/`L^∞` splitting: works whenever `k ≤ sf + sg + 1`. -/
lemma l2Norm_iterD_mul_le {R : ℝ} (_hR : 0 < R) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    {kf kg sf sg : ℕ} {Cf Cg Sf Sg : ℝ}
    (_hCf : 0 ≤ Cf) (_hCg : 0 ≤ Cg) (hSf : 0 ≤ Sf) (hSg : 0 ≤ Sg)
    (hf_l2 : ∀ p q, p + q ≤ kf → l2Norm (Metric.ball (0 : ℂ) R) (iterD p q f) ≤ Cf)
    (hg_l2 : ∀ p q, p + q ≤ kg → l2Norm (Metric.ball (0 : ℂ) R) (iterD p q g) ≤ Cg)
    (hf_sup : ∀ p q, p + q ≤ sf → ∀ z ∈ Metric.ball (0 : ℂ) R, |iterD p q f z| ≤ Sf)
    (hg_sup : ∀ p q, p + q ≤ sg → ∀ z ∈ Metric.ball (0 : ℂ) R, |iterD p q g z| ≤ Sg)
    {p q : ℕ} (hpq_f : p + q ≤ kf) (hpq_g : p + q ≤ kg) (hsplit : p + q ≤ sf + sg + 1) :
    l2Norm (Metric.ball (0 : ℂ) R) (iterD p q (fun z => f z * g z)) ≤ (2 : ℝ) ^ (p + q) * (Sf * Cg + Sg * Cf) := by
  have heq : iterD p q (fun z => f z * g z) = fun z =>
      ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        ((p.choose i * q.choose j : ℕ) : ℝ) * (iterD i j f z * iterD (p - i) (q - j) g z) :=
    funext fun z => by
      simpa only [Nat.cast_mul, mul_assoc] using iterD_mul p q hf hg z
  rw [heq]
  have hterm : ∀ i ∈ Finset.range (p + 1), ∀ j ∈ Finset.range (q + 1),
      l2Norm (Metric.ball (0 : ℂ) R) (fun z => ((p.choose i * q.choose j : ℕ) : ℝ) *
        (iterD i j f z * iterD (p - i) (q - j) g z)) ≤
      ((p.choose i * q.choose j : ℕ) : ℝ) * (Sf * Cg + Sg * Cf) := fun i hi j hj => by
    have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    by_cases h1 : i + j ≤ sf
    · have hcomm : (fun z => iterD i j f z * iterD (p - i) (q - j) g z) =
          fun z => iterD (p - i) (q - j) g z * iterD i j f z := funext fun _ => mul_comm _ _
      rw [hcomm]
      calc l2Norm (Metric.ball (0 : ℂ) R) (fun z => iterD (p - i) (q - j) g z * iterD i j f z)
          ≤ Sf * l2Norm (Metric.ball (0 : ℂ) R) (iterD (p - i) (q - j) g) :=
            l2Norm_mul_le_sup hSf (contDiff_iterD (p - i) (q - j) hg)
              (contDiff_iterD i j hf) (hf_sup i j h1)
        _ ≤ Sf * Cg := mul_le_mul_of_nonneg_left (hg_l2 (p - i) (q - j) (by omega)) hSf
        _ ≤ Sf * Cg + Sg * Cf := by nlinarith
    · have h2 : (p - i) + (q - j) ≤ sg := by omega
      calc l2Norm (Metric.ball (0 : ℂ) R) (fun z => iterD i j f z * iterD (p - i) (q - j) g z)
          ≤ Sg * l2Norm (Metric.ball (0 : ℂ) R) (iterD i j f) :=
            l2Norm_mul_le_sup hSg (contDiff_iterD i j hf)
              (contDiff_iterD (p - i) (q - j) hg) (hg_sup (p - i) (q - j) h2)
        _ ≤ Sg * Cf := mul_le_mul_of_nonneg_left (hf_l2 i j (by omega)) hSg
        _ ≤ Sf * Cg + Sg * Cf := by nlinarith
  have hsum_bd : l2Norm (Metric.ball (0 : ℂ) R) (fun z =>
      ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        ((p.choose i * q.choose j : ℕ) : ℝ) * (iterD i j f z * iterD (p - i) (q - j) g z)) ≤
      ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        ((p.choose i * q.choose j : ℕ) : ℝ) * (Sf * Cg + Sg * Cf) := by
    refine (l2Norm_sum_le (Finset.range (p + 1)) (fun i z =>
      ∑ j ∈ Finset.range (q + 1),
        ((p.choose i * q.choose j : ℕ) : ℝ) * (iterD i j f z * iterD (p - i) (q - j) g z))
      (fun i _ => ContDiff.sum fun j _ =>
        contDiff_const.mul ((contDiff_iterD i j hf).mul
          (contDiff_iterD (p - i) (q - j) hg)))).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    exact (l2Norm_sum_le (Finset.range (q + 1)) (fun j z =>
        ((p.choose i * q.choose j : ℕ) : ℝ) * (iterD i j f z * iterD (p - i) (q - j) g z))
      (fun j _ => contDiff_const.mul ((contDiff_iterD i j hf).mul
        (contDiff_iterD (p - i) (q - j) hg)))).trans
      (Finset.sum_le_sum fun j hj => hterm i hi j hj)
  have hbin : ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
      ((p.choose i * q.choose j : ℕ) : ℝ) = (2 : ℝ) ^ (p + q) := by
    have hp : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) = (2 : ℝ) ^ p := by
      exact_mod_cast Nat.sum_range_choose p
    have hq : ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) = (2 : ℝ) ^ q := by
      exact_mod_cast Nat.sum_range_choose q
    simp_rw [Nat.cast_mul, ← Finset.mul_sum, hq, ← Finset.sum_mul, hp, pow_add]
  calc _ ≤ ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          ((p.choose i * q.choose j : ℕ) : ℝ) * (Sf * Cg + Sg * Cf) := hsum_bd
    _ = (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          ((p.choose i * q.choose j : ℕ) : ℝ)) * (Sf * Cg + Sg * Cf) := by
        simp_rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ (p + q) * (Sf * Cg + Sg * Cf) := by rw [hbin]

/-- Helper: `L²` bound on `l2Norm (ball 0 R) g` from `L^∞` bound `M` on `ball 0 R`. -/
lemma l2Norm_le_of_sup {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {g : ℂ → ℝ} (hg : Continuous g)
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ) R, |g z| ≤ M) :
    l2Norm (Metric.ball (0 : ℂ) R) g ≤ M * Real.sqrt (Real.pi * R ^ 2) := by
  unfold l2Norm
  have hint : ∫ z in Metric.ball (0 : ℂ) R, g z ^ 2 ≤ ∫ _ in Metric.ball (0 : ℂ) R, M ^ 2 :=
    setIntegral_mono_on
      ((hg.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
        |>.mono_set Metric.ball_subset_closedBall)
      (integrableOn_const (by
        rw [Complex.volume_ball]
        exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne))
      measurableSet_ball fun z hz => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd z hz) 2
  rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.coe_toReal, show (NNReal.pi : ℝ) = Real.pi from rfl] at hint
  calc Real.sqrt (∫ z in Metric.ball (0 : ℂ) R, g z ^ 2)
      ≤ Real.sqrt (R ^ 2 * Real.pi * M ^ 2) := Real.sqrt_le_sqrt hint
    _ = M * Real.sqrt (Real.pi * R ^ 2) := by
        rw [show R ^ 2 * Real.pi * M ^ 2 = M ^ 2 * (Real.pi * R ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

/-- Monotonicity of `MV1FieldHyp` in the ball radius `ρ`. -/
lemma MV1FieldHyp.mono {l u C_ψ C_m r ρ : ℝ} {W : Field} {b h : ℝ}
    (H : MV1FieldHyp l u C_ψ C_m ρ W b h) (hle : r ≤ ρ) :
    MV1FieldHyp l u C_ψ C_m r W b h where
  ok := H.ok
  hb := H.hb
  hh1 := H.hh1
  hnorm := fun X hX => H.hnorm X (Metric.ball_subset_ball hle hX)
  hcov := fun X hX => H.hcov X (Metric.ball_subset_ball hle hX)
  hBbd := fun X hX => H.hBbd X (Metric.ball_subset_ball hle hX)
  ha1 := H.ha1
  ha2 := H.ha2
  hdxB := fun X hX => H.hdxB X (Metric.ball_subset_ball hle hX)
  hdyB := fun X hX => H.hdyB X (Metric.ball_subset_ball hle hX)
  hpde := fun X hX => H.hpde X (Metric.ball_subset_ball hle hX)

private lemma iterD_congr_ball {r : ℝ} {f g : ℂ → ℝ} (hfg : ∀ w ∈ Metric.ball (0 : ℂ) r, f w = g w) :
    ∀ p q : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, iterD p q f w = iterD p q g w := by
  intro p q
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => exact hfg
    | succ q ih =>
      intro w hw
      have hev : iterD 0 q f =ᶠ[𝓝 w] iterD 0 q g :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) ih
      change dy (iterD 0 q f) w = dy (iterD 0 q g) w
      unfold dy
      have hline : (fun t : ℝ => iterD 0 q f (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0]
          (fun t : ℝ => iterD 0 q g (w + Complex.I * (t : ℂ))) :=
        hev.comp_tendsto (by
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
            ((by fun_prop : Continuous fun t : ℝ => w + Complex.I * (t : ℂ)).continuousAt (x := 0)).tendsto)
      exact hline.deriv_eq
  | succ p ih =>
    intro w hw
    have hev : iterD p q f =ᶠ[𝓝 w] iterD p q g :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) (ih q)
    change dx (iterD p q f) w = dx (iterD p q g) w
    unfold dx
    have hline : (fun t : ℝ => iterD p q f (w + (t : ℂ))) =ᶠ[𝓝 0]
        (fun t : ℝ => iterD p q g (w + (t : ℂ))) :=
      hev.comp_tendsto (by
        simpa only [Complex.ofReal_zero, add_zero] using
          ((by fun_prop : Continuous fun t : ℝ => w + (t : ℂ)).continuousAt (x := 0)).tendsto)
    exact hline.deriv_eq

private lemma l2Norm_congr_ball {r : ℝ} {f g : ℂ → ℝ}
    (hfg : ∀ w ∈ Metric.ball (0 : ℂ) r, f w = g w) :
    l2Norm (Metric.ball (0 : ℂ) r) f = l2Norm (Metric.ball (0 : ℂ) r) g := by
  unfold l2Norm; congr 1
  exact setIntegral_congr_fun measurableSet_ball fun w hw => by rw [hfg w hw]

private lemma iterD_zero_fn (p q : ℕ) : iterD p q (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih => funext w; change dy (iterD 0 q _) w = 0; rw [ih]; simp [dy, deriv_const]
  | succ p ih => funext w; change dx (iterD p q _) w = 0; rw [ih q]; simp [dx, deriv_const]

private lemma iterD_const_zero (c : ℝ) {p q : ℕ} (h : p ≠ 0 ∨ q ≠ 0) :
    iterD p q (fun _ : ℂ => c) = fun _ => 0 := by
  cases p with
  | zero =>
    have hq : q ≠ 0 := h.resolve_left (by simp)
    cases q with
    | zero => exact absurd rfl hq
    | succ q' =>
      have h1 : iterD 0 1 (fun _ : ℂ => c) = fun _ => 0 :=
        funext fun _ => by simp [iterD, dy, deriv_const]
      induction q' with
      | zero => exact h1
      | succ q'' ih =>
        funext w; change dy (iterD 0 (q'' + 1) _) w = 0
        rw [ih (Or.inr (Nat.succ_ne_zero _)) (Nat.succ_ne_zero _)]; simp [dy, deriv_const]
  | succ p' =>
    have h1 : ∀ s : ℕ, iterD 1 s (fun _ : ℂ => c) = fun _ => 0 := fun s => by
      rw [iterD_dx_comm 0 s contDiff_const,
          show dx (fun _ : ℂ => c) = fun _ => 0 from funext fun _ => by simp [dx, deriv_const]]
      exact iterD_zero_fn 0 s
    induction p' with
    | zero => exact h1 q
    | succ p'' ih =>
      funext w; change dx (iterD (p'' + 1) q _) w = 0
      rw [ih (Or.inl (Nat.succ_ne_zero _))]; simp [dx, deriv_const]

private lemma l2Norm_iterD_add_le {r : ℝ} {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    {p q : ℕ} {Cf Cg : ℝ}
    (hCf : l2Norm (Metric.ball (0 : ℂ) r) (iterD p q f) ≤ Cf)
    (hCg : l2Norm (Metric.ball (0 : ℂ) r) (iterD p q g) ≤ Cg) :
    l2Norm (Metric.ball (0 : ℂ) r) (iterD p q (fun w => f w + g w)) ≤ Cf + Cg := by
  rw [iterD_add p q hf hg]
  exact (l2Norm_add_le (contDiff_iterD p q hf) (contDiff_iterD p q hg)).trans (add_le_add hCf hCg)

private lemma l2Norm_iterD_sub_le {r : ℝ} {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    {p q : ℕ} {Cf Cg : ℝ}
    (hCf : l2Norm (Metric.ball (0 : ℂ) r) (iterD p q f) ≤ Cf)
    (hCg : l2Norm (Metric.ball (0 : ℂ) r) (iterD p q g) ≤ Cg) :
    l2Norm (Metric.ball (0 : ℂ) r) (iterD p q (fun w => f w - g w)) ≤ Cf + Cg := by
  rw [iterD_sub p q hf hg]
  exact (l2Norm_sub_le (contDiff_iterD p q hf) (contDiff_iterD p q hg)).trans (add_le_add hCf hCg)

private lemma l2Norm_iterD_cmul_le {r : ℝ} (c : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    {p q : ℕ} {Cf : ℝ} (hCf : l2Norm (Metric.ball (0 : ℂ) r) (iterD p q f) ≤ Cf) :
    l2Norm (Metric.ball (0 : ℂ) r) (iterD p q (fun w => c * f w)) ≤ |c| * Cf := by
  rw [iterD_const_mul p q c hf, l2Norm_const_mul]
  exact mul_le_mul_of_nonneg_left hCf (abs_nonneg c)

private lemma l2Norm_ball_mono {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    l2Norm (Metric.ball (0 : ℂ) r₁) f ≤ l2Norm (Metric.ball (0 : ℂ) r₂) f :=
  l2Norm_mono_set hle hf

private lemma sup_prod_iterD {r₂ S : ℝ} (hS : 0 ≤ S) {s : ℕ} {f g : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    (hfS : ∀ i j, i + j ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) r₂, |iterD i j f z| ≤ S)
    (hgS : ∀ i j, i + j ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) r₂, |iterD i j g z| ≤ S)
    {i j : ℕ} (hij : i + j ≤ s) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r₂) :
    |iterD i j (fun w => f w * g w) z| ≤ (2 : ℝ) ^ s * S ^ 2 := by
  rw [iterD_mul i j hf hg z]
  have h1 : |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      (i.choose a : ℝ) * (j.choose b : ℝ) * iterD a b f z * iterD (i - a) (j - b) g z| ≤
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        ((i.choose a * j.choose b : ℕ) : ℝ) * (|iterD a b f z| * |iterD (i - a) (j - b) g z|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
        Nat.cast_mul]; ring_nf; rfl
  calc
    _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          ((i.choose a * j.choose b : ℕ) : ℝ) * (|iterD a b f z| * |iterD (i - a) (j - b) g z|) := h1
    _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          ((i.choose a * j.choose b : ℕ) : ℝ) * S ^ 2 := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
      have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      nlinarith [hfS a b (by omega) z hz, hgS (i - a) (j - b) (by omega) z hz,
        abs_nonneg (iterD a b f z)]
    _ = (2 : ℝ) ^ (i + j) * S ^ 2 := by
      simp_rw [← Finset.sum_mul, Nat.cast_mul, ← Finset.mul_sum]
      have hp : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = (2 : ℝ) ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      have hq : ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) = (2 : ℝ) ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [hq, ← Finset.sum_mul, hp, pow_add]
    _ ≤ (2 : ℝ) ^ s * S ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (sq_nonneg _)

private lemma iterD_neg_im (i j : ℕ) :
    iterD i j (fun z : ℂ => -z.im) =
      if i = 0 ∧ j = 0 then (fun z => -z.im)
      else if i = 0 ∧ j = 1 then (fun _ => -1) else (fun _ => 0) := by
  cases i with
  | zero => cases j with
    | zero => rfl
    | succ j' => cases j' with
      | zero => funext z; simp [iterD, dy, Complex.add_im, Complex.mul_im]
      | succ j'' =>
        have h1 : iterD 0 1 (fun z : ℂ => -z.im) = fun _ => -1 :=
          funext fun z => by simp [iterD, dy, Complex.add_im, Complex.mul_im]
        have : ∀ r : ℕ, iterD 0 (r + 2) (fun z : ℂ => -z.im) = fun _ => 0 := fun r => by
          induction r with
          | zero => funext z; change dy (iterD 0 1 (fun w : ℂ => -w.im)) z = 0; rw [h1]; simp [dy, deriv_const]
          | succ r ih => funext z; change dy (iterD 0 (r + 2) (fun w : ℂ => -w.im)) z = 0; rw [ih]; simp [dy, deriv_const]
        simpa using this j''
  | succ i' =>
    have h1 : ∀ s : ℕ, iterD 1 s (fun z : ℂ => -z.im) = fun _ => 0 := fun s => by
      change iterD (0 + 1) s (fun z : ℂ => -Complex.imCLM z) = fun _ => 0
      rw [iterD_dx_comm 0 s Complex.imCLM.contDiff.neg,
          show dx (fun z : ℂ => -Complex.imCLM z) = fun _ => 0 from funext fun _ => by
            simp [dx, Complex.add_im, deriv_const]]
      exact iterD_zero_fn 0 s
    have : ∀ r s : ℕ, iterD (r + 1) s (fun z : ℂ => -z.im) = fun _ => 0 := fun r s => by
      induction r with
      | zero => exact h1 s
      | succ r ih => funext z; change dx (iterD (r + 1) s (fun w : ℂ => -w.im)) z = 0; rw [ih]; simp [dx, deriv_const]
    simpa using this i' j

private lemma iterD_re_coord (i j : ℕ) :
    iterD i j (fun z : ℂ => z.re) =
      if i = 0 ∧ j = 0 then (fun z => z.re)
      else if i = 1 ∧ j = 0 then (fun _ => 1) else (fun _ => 0) := by
  cases i with
  | zero => cases j with
    | zero => rfl
    | succ j' =>
      have h0 : ∀ r : ℕ, iterD 0 (r + 1) (fun z : ℂ => z.re) = fun _ => 0 := fun r => by
        induction r with
        | zero => funext z; simp [iterD, dy, Complex.add_re, Complex.mul_re, deriv_const]
        | succ r ih => funext z; change dy (iterD 0 (r + 1) (fun w : ℂ => w.re)) z = 0; rw [ih]; simp [dy, deriv_const]
      simpa using h0 j'
  | succ i' =>
    have hdx1 : dx (fun z : ℂ => z.re) = fun _ => 1 := funext fun _ => by simp [dx, Complex.add_re]
    have h1 : ∀ s : ℕ, iterD 1 s (fun z : ℂ => z.re) =
        if s = 0 then (fun _ => 1) else (fun _ => 0) := fun s => by
      change iterD (0 + 1) s Complex.reCLM = _
      rw [iterD_dx_comm 0 s Complex.reCLM.contDiff]
      change iterD 0 s (dx (fun z : ℂ => z.re)) = _
      rw [hdx1]
      cases s with
      | zero => rfl
      | succ s' => simp [iterD_const_zero 1 (Or.inr (Nat.succ_ne_zero s'))]
    cases i' with
    | zero => simpa using h1 j
    | succ i'' =>
      have : ∀ r s : ℕ, iterD (r + 2) s (fun z : ℂ => z.re) = fun _ => 0 := fun r s => by
        induction r with
        | zero =>
          change dx (iterD 1 s (fun z : ℂ => z.re)) = fun _ => 0
          rw [h1 s]; split_ifs <;> funext _ <;> simp [dx, deriv_const]
        | succ r ih => funext w; change dx (iterD (r + 2) s (fun y : ℂ => y.re)) w = 0; rw [ih]; simp [dx, deriv_const]
      simpa using this i'' j

private lemma mv1_ha_of_B {m : ℕ} {R C_B : ℝ} (hR : 0 < R) (_hCB : 0 < C_B)
    {W : Field} (hW : okS W)
    (ha1 : ∀ X, W.2.1 X = -X.im * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X))
    (ha2 : ∀ X, W.2.2 X = X.re * ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X))
    (hB : ∀ p q, p + q ≤ m → l2Norm (Metric.ball (0 : ℂ) R) (iterD p q (fun z => B W z - 1)) ≤ C_B) :
    ∀ p q, p + q ≤ m →
      l2Norm (Metric.ball (0 : ℂ) R) (iterD p q W.2.1) ≤ (R + m) * (C_B + Real.sqrt (Real.pi * R ^ 2)) ∧
      l2Norm (Metric.ball (0 : ℂ) R) (iterD p q W.2.2) ≤ (R + m) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by
  intro p q hpq
  let I : ℂ → ℝ := fun X => ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X)
  have hI_cd : ContDiff ℝ sm I := by simpa [I] using contDiff_rad_int_pow 1 (contDiff_B hW)
  have hI_bd : ∀ i j : ℕ, i + j ≤ m →
      l2Norm (Metric.ball (0 : ℂ) R) (iterD i j I) ≤ C_B + Real.sqrt (Real.pi * R ^ 2) := fun i j hij => by
    have heq := iterD_rad_int i j 1 (contDiff_B hW)
    have hI_eq : iterD i j I = fun X => ∫ t in (0 : ℝ)..1, t ^ (i + j + 1) * iterD i j (B W) ((t : ℂ) * X) := by
      simpa [I, pow_one, add_assoc, add_comm, add_left_comm] using heq
    rw [hI_eq]
    refine (l2Norm_rad_int_le hR (i + j) (contDiff_iterD i j (contDiff_B hW))).trans ?_
    have hrew : B W = fun z => (B W z - 1) + 1 := funext fun _ => by ring
    rw [hrew, iterD_add i j ((contDiff_B hW).sub contDiff_const) contDiff_const]
    refine (l2Norm_add_le (contDiff_iterD i j ((contDiff_B hW).sub contDiff_const))
      (contDiff_iterD i j contDiff_const)).trans (add_le_add (hB i j hij) ?_)
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simpa [iterD] using l2Norm_le_of_sup hR zero_le_one continuous_const (fun _ _ => by simp)
    · rw [iterD_const_zero 1 (by omega)]; unfold l2Norm; simp
  have hmul_im : l2Norm (Metric.ball (0 : ℂ) R) (iterD p q W.2.1) ≤
      (R + m) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by
    have hw1 : W.2.1 = fun X => (-X.im) * I X := funext ha1
    rw [hw1]
    have hterm : iterD p q (fun X => (-X.im) * I X) = fun X =>
        (-X.im) * iterD p q I X - (q : ℝ) * (if q = 0 then 0 else iterD p (q - 1) I X) := by
      funext X
      change iterD p q (fun w => (-Complex.imCLM w) * I w) X = _
      rw [iterD_mul p q Complex.imCLM.contDiff.neg hI_cd X]
      change ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        (p.choose i : ℝ) * (q.choose j : ℝ) * iterD i j (fun z : ℂ => -z.im) X * iterD (p - i) (q - j) I X = _
      simp_rw [iterD_neg_im]
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, true_and]
        cases q with
        | zero => simp
        | succ q' =>
          have hsub : ∑ j ∈ Finset.range (q' + 2),
              ((q' + 1).choose j : ℝ) * (if j = 0 then -X.im else if j = 1 then -1 else 0) *
                iterD p (q' + 1 - j) I X =
              ((q' + 1).choose 0 : ℝ) * (-X.im) * iterD p (q' + 1) I X +
              ((q' + 1).choose 1 : ℝ) * (-1) * iterD p q' I X := by
            rw [Finset.sum_eq_add 0 1 (by norm_num)]
            · simp
            · intro j _ hj0; simp [hj0.1, hj0.2]
            · intro h; simp at h
            · intro h; simp at h
          calc _ = ∑ j ∈ Finset.range (q' + 2),
                ((q' + 1).choose j : ℝ) * (if j = 0 then -X.im else if j = 1 then -1 else 0) *
                  iterD p (q' + 1 - j) I X := Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            _ = _ := hsub
            _ = _ := by simp; ring
      · intro i _ hi0; simp [hi0]
      · intro h; simp at h
    rw [hterm]
    have h1 : l2Norm (Metric.ball (0 : ℂ) R) (fun X => iterD p q I X * (-X.im)) ≤
        R * l2Norm (Metric.ball (0 : ℂ) R) (iterD p q I) :=
      l2Norm_mul_le_sup hR.le (contDiff_iterD p q hI_cd) Complex.imCLM.contDiff.neg fun z hz => by
        rw [abs_neg]
        exact (Complex.abs_im_le_norm z).trans (by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le)
    have h1' : l2Norm (Metric.ball (0 : ℂ) R) (fun X => (-X.im) * iterD p q I X) ≤
        R * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by
      rw [show (fun X => (-X.im) * iterD p q I X) = fun X => iterD p q I X * (-X.im) from
        funext fun _ => mul_comm _ _]
      exact h1.trans (mul_le_mul_of_nonneg_left (hI_bd p q hpq) hR.le)
    have h2 : l2Norm (Metric.ball (0 : ℂ) R) (fun X => (q : ℝ) * (if q = 0 then 0 else iterD p (q - 1) I X)) ≤
        (m : ℝ) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by
      rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      cases q with
      | zero => simp; positivity
      | succ q' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact mul_le_mul (Nat.cast_le.mpr (by omega)) (hI_bd p q' (by omega))
          (l2Norm_nonneg _ _) (by positivity)
    have hcd2 : ContDiff ℝ sm (fun X : ℂ => (q : ℝ) * (if q = 0 then 0 else iterD p (q - 1) I X)) := by
      cases q with
      | zero => exact contDiff_const
      | succ q' => exact contDiff_const.mul (contDiff_iterD p q' hI_cd)
    calc _ ≤ l2Norm (Metric.ball (0 : ℂ) R) (fun X => (-X.im) * iterD p q I X) +
            l2Norm (Metric.ball (0 : ℂ) R) (fun X => (q : ℝ) * (if q = 0 then 0 else iterD p (q - 1) I X)) :=
          l2Norm_sub_le (Complex.imCLM.contDiff.neg.mul (contDiff_iterD p q hI_cd)) hcd2
      _ ≤ R * (C_B + Real.sqrt (Real.pi * R ^ 2)) + (m : ℝ) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := add_le_add h1' h2
      _ = (R + m) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by ring
  have hmul_re : l2Norm (Metric.ball (0 : ℂ) R) (iterD p q W.2.2) ≤
      (R + m) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by
    have hw2 : W.2.2 = fun X => X.re * I X := funext ha2
    rw [hw2]
    have hterm : iterD p q (fun X => X.re * I X) = fun X =>
        X.re * iterD p q I X + (p : ℝ) * (if p = 0 then 0 else iterD (p - 1) q I X) := by
      funext X
      change iterD p q (fun w => Complex.reCLM w * I w) X = _
      rw [iterD_mul p q Complex.reCLM.contDiff hI_cd X]
      change ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        (p.choose i : ℝ) * (q.choose j : ℝ) * iterD i j (fun z : ℂ => z.re) X * iterD (p - i) (q - j) I X = _
      simp_rw [iterD_re_coord]
      cases p with
      | zero =>
        rw [Finset.range_one, Finset.sum_singleton]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0; simp [hj0]
        · intro h; simp at h
      | succ p' =>
        rw [Finset.sum_eq_add 0 1 (by norm_num)]
        · simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, Nat.sub_zero,
            Nat.add_sub_cancel, true_and, one_ne_zero, false_and, ↓reduceIte]
          rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro j _ hj0; simp [hj0]
            · intro h; simp at h
          · intro j _ hj0; simp [hj0]
          · intro h; simp at h
        · intro i _ hi0
          refine Finset.sum_eq_zero fun j _ => ?_; simp [hi0.1, hi0.2]
        · intro h; simp at h
        · intro h; simp at h
    rw [hterm]
    have h1 : l2Norm (Metric.ball (0 : ℂ) R) (fun X => iterD p q I X * X.re) ≤
        R * l2Norm (Metric.ball (0 : ℂ) R) (iterD p q I) :=
      l2Norm_mul_le_sup hR.le (contDiff_iterD p q hI_cd) Complex.reCLM.contDiff fun z hz =>
        (Complex.abs_re_le_norm z).trans (by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le)
    have h1' : l2Norm (Metric.ball (0 : ℂ) R) (fun X => X.re * iterD p q I X) ≤
        R * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by
      rw [show (fun X => X.re * iterD p q I X) = fun X => iterD p q I X * X.re from
        funext fun _ => mul_comm _ _]
      exact h1.trans (mul_le_mul_of_nonneg_left (hI_bd p q hpq) hR.le)
    have h2 : l2Norm (Metric.ball (0 : ℂ) R) (fun X => (p : ℝ) * (if p = 0 then 0 else iterD (p - 1) q I X)) ≤
        (m : ℝ) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by
      rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      cases p with
      | zero => simp; positivity
      | succ p' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact mul_le_mul (Nat.cast_le.mpr (by omega)) (hI_bd p' q (by omega))
          (l2Norm_nonneg _ _) (by positivity)
    have hcd2 : ContDiff ℝ sm (fun X : ℂ => (p : ℝ) * (if p = 0 then 0 else iterD (p - 1) q I X)) := by
      cases p with
      | zero => exact contDiff_const
      | succ p' => exact contDiff_const.mul (contDiff_iterD p' q hI_cd)
    calc _ ≤ l2Norm (Metric.ball (0 : ℂ) R) (fun X => X.re * iterD p q I X) +
            l2Norm (Metric.ball (0 : ℂ) R) (fun X => (p : ℝ) * (if p = 0 then 0 else iterD (p - 1) q I X)) :=
          l2Norm_add_le (Complex.reCLM.contDiff.mul (contDiff_iterD p q hI_cd)) hcd2
      _ ≤ R * (C_B + Real.sqrt (Real.pi * R ^ 2)) + (m : ℝ) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := add_le_add h1' h2
      _ = (R + m) * (C_B + Real.sqrt (Real.pi * R ^ 2)) := by ring
  exact ⟨hmul_im, hmul_re⟩

private lemma iterD_dy_eq (p q : ℕ) (f : ℂ → ℝ) :
    iterD p q (dy f) = iterD p (q + 1) f := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih => exact congrArg dy ih
  | succ p ih => exact congrArg dx (ih q)

/-- `L^∞` bounds on order `≤ 1` directly from `MV1FieldHyp`. -/
private lemma mv1_hC1_sup {l u C_ψ C_m : ℝ} (hCψ : 0 < C_ψ) (hCm : 0 < C_m)
    (r : ℝ) (hr : 0 < r) : ∃ S : ℝ, 0 < S ∧
    ∀ {W : Field} {b h : ℝ}, MV1FieldHyp l u C_ψ C_m r W b h →
    ∀ p q : ℕ, p + q ≤ 1 → ∀ z ∈ Metric.ball (0 : ℂ) r,
      |iterD p q (fun w => (W.1 w).re) z| ≤ S ∧
      |iterD p q (fun w => (W.1 w).im) z| ≤ S ∧
      |iterD p q (fun w => B W w - 1) z| ≤ S ∧
      |iterD p q W.2.1 z| ≤ S ∧
      |iterD p q W.2.2 z| ≤ S := by
  set S := 1 + C_m + C_ψ + r * (1 + C_m + C_ψ) + 1
  refine ⟨S, by dsimp [S]; positivity, fun {W b h} H p q hpq z hz => ?_⟩
  have hzn : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hB_sup : ∀ w ∈ Metric.ball (0 : ℂ) r, |B W w| ≤ 1 + C_m := fun w hw => by
    have h1 := H.hBbd w hw
    have h2 : C_m / h ≤ C_m := div_le_self hCm.le H.hh1
    linarith [abs_sub_abs_le_abs_sub (B W w) 1, (by norm_num : |(1 : ℝ)| = 1)]
  have hdxB_sup : ∀ w ∈ Metric.ball (0 : ℂ) r, |dx (B W) w| ≤ C_ψ := fun w hw => by
    rw [H.hdxB w hw, abs_div, abs_neg, show |h| = h from abs_of_pos (by linarith [H.hh1])]
    refine (div_le_self (abs_nonneg _) H.hh1).trans ?_
    have hcy : ‖covY W w‖ ≤ C_ψ := by
      have := H.hcov w hw; nlinarith [sq_nonneg ‖covX W w‖, norm_nonneg (covY W w)]
    calc |(starRingEnd ℂ (W.1 w) * covY W w).im|
        ≤ ‖starRingEnd ℂ (W.1 w) * covY W w‖ := Complex.abs_im_le_norm _
      _ = ‖W.1 w‖ * ‖covY W w‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 * C_ψ := mul_le_mul (H.hnorm w hw) hcy (norm_nonneg _) zero_le_one
      _ = C_ψ := one_mul _
  have hdyB_sup : ∀ w ∈ Metric.ball (0 : ℂ) r, |dy (B W) w| ≤ C_ψ := fun w hw => by
    rw [H.hdyB w hw, abs_div, show |h| = h from abs_of_pos (by linarith [H.hh1])]
    refine (div_le_self (abs_nonneg _) H.hh1).trans ?_
    have hcx : ‖covX W w‖ ≤ C_ψ := by
      have := H.hcov w hw; nlinarith [sq_nonneg ‖covY W w‖, norm_nonneg (covX W w)]
    calc |(starRingEnd ℂ (W.1 w) * covX W w).im|
        ≤ ‖starRingEnd ℂ (W.1 w) * covX W w‖ := Complex.abs_im_le_norm _
      _ = ‖W.1 w‖ * ‖covX W w‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 * C_ψ := mul_le_mul (H.hnorm w hw) hcx (norm_nonneg _) zero_le_one
      _ = C_ψ := one_mul _
  let I : ℂ → ℝ := fun X => ∫ t in (0 : ℝ)..1, t * B W ((t : ℂ) * X)
  have hI_sup : |I z| ≤ 1 + C_m := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => t * B W ((t : ℂ) * z)) (C := 1 + C_m)
      fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have ht_in : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          nlinarith [ht.1, ht.2, hzn, norm_nonneg z]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
        exact (mul_le_mul_of_nonneg_left (hB_sup _ ht_in) ht.1.le).trans (by nlinarith [ht.1, ht.2, hCm])
    simpa [I, Real.norm_eq_abs] using this
  have hdxI_sup : |dx I z| ≤ C_ψ := by
    have heq : dx I z = ∫ t in (0 : ℝ)..1, t ^ 2 * dx (B W) ((t : ℂ) * z) := by
      simpa [I, pow_one] using dx_rad_int 1 (contDiff_B H.ok) z
    rw [heq]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => t ^ 2 * dx (B W) ((t : ℂ) * z)) (C := C_ψ)
      fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have ht_in : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          nlinarith [ht.1, ht.2, hzn, norm_nonneg z]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos ht.1)]
        exact (mul_le_mul_of_nonneg_left (hdxB_sup _ ht_in) (sq_nonneg _)).trans
          (mul_le_of_le_one_left hCψ.le (by nlinarith [ht.1, ht.2]))
    simpa [Real.norm_eq_abs] using this
  have hdyI_sup : |dy I z| ≤ C_ψ := by
    have heq : dy I z = ∫ t in (0 : ℝ)..1, t ^ 2 * dy (B W) ((t : ℂ) * z) := by
      simpa [I, pow_one] using dy_rad_int 1 (contDiff_B H.ok) z
    rw [heq]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => t ^ 2 * dy (B W) ((t : ℂ) * z)) (C := C_ψ)
      fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have ht_in : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          nlinarith [ht.1, ht.2, hzn, norm_nonneg z]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos ht.1)]
        exact (mul_le_mul_of_nonneg_left (hdyB_sup _ ht_in) (sq_nonneg _)).trans
          (mul_le_of_le_one_left hCψ.le (by nlinarith [ht.1, ht.2]))
    simpa [Real.norm_eq_abs] using this
  have ha1_sup : |W.2.1 z| ≤ r * (1 + C_m) := by
    rw [H.ha1 z, abs_mul, abs_neg]
    exact mul_le_mul ((Complex.abs_im_le_norm z).trans hzn.le) hI_sup (abs_nonneg _) hr.le
  have ha2_sup : |W.2.2 z| ≤ r * (1 + C_m) := by
    rw [H.ha2 z, abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm z).trans hzn.le) hI_sup (abs_nonneg _) hr.le
  have hdxc_sup : ‖dxc W.1 z‖ ≤ C_ψ + r * (1 + C_m) := by
    have hcx : ‖covX W z‖ ≤ C_ψ := by
      have := H.hcov z hz; nlinarith [sq_nonneg ‖covY W z‖, norm_nonneg (covX W z)]
    have heq : dxc W.1 z = covX W z + Complex.I * (W.2.1 z : ℂ) * W.1 z := by
      unfold covX dxc; ring
    rw [heq]
    calc _ ≤ ‖covX W z‖ + ‖Complex.I * (W.2.1 z : ℂ) * W.1 z‖ := norm_add_le _ _
      _ = ‖covX W z‖ + |W.2.1 z| * ‖W.1 z‖ := by
          simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C_ψ + r * (1 + C_m) * 1 := add_le_add hcx
          (mul_le_mul ha1_sup (H.hnorm z hz) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hdyc_sup : ‖dyc W.1 z‖ ≤ C_ψ + r * (1 + C_m) := by
    have hcy : ‖covY W z‖ ≤ C_ψ := by
      have := H.hcov z hz; nlinarith [sq_nonneg ‖covX W z‖, norm_nonneg (covY W z)]
    have heq : dyc W.1 z = covY W z + Complex.I * (W.2.2 z : ℂ) * W.1 z := by
      unfold covY dyc; ring
    rw [heq]
    calc _ ≤ ‖covY W z‖ + ‖Complex.I * (W.2.2 z : ℂ) * W.1 z‖ := norm_add_le _ _
      _ = ‖covY W z‖ + |W.2.2 z| * ‖W.1 z‖ := by
          simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C_ψ + r * (1 + C_m) * 1 := add_le_add hcy
          (mul_le_mul ha2_sup (H.hnorm z hz) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hI_cd : ContDiff ℝ sm I := by simpa [I] using contDiff_rad_int_pow 1 (contDiff_B H.ok)
  have hdx_a1 : |dx W.2.1 z| ≤ r * C_ψ := by
    have heq : W.2.1 = fun X => (-Complex.imCLM X) * I X := funext H.ha1
    rw [heq, dx_mul' Complex.imCLM.contDiff.neg hI_cd z,
        show dx (fun w : ℂ => -Complex.imCLM w) z = 0 by simp [dx, Complex.add_im, deriv_const], zero_mul, zero_add]
    change |-z.im * dx I z| ≤ r * C_ψ; rw [abs_mul, abs_neg]
    exact mul_le_mul ((Complex.abs_im_le_norm z).trans hzn.le) hdxI_sup (abs_nonneg _) hr.le
  have hdy_a1 : |dy W.2.1 z| ≤ (1 + C_m) + r * C_ψ := by
    have heq : W.2.1 = fun X => (-Complex.imCLM X) * I X := funext H.ha1
    rw [heq, dy_mul' Complex.imCLM.contDiff.neg hI_cd z,
        show dy (fun w : ℂ => -Complex.imCLM w) z = -1 by simp [dy, Complex.add_im, Complex.mul_im]]
    change |(-1) * I z + (-z.im) * dy I z| ≤ (1 + C_m) + r * C_ψ
    have h1 := abs_add_le ((-1) * I z) ((-z.im) * dy I z)
    rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_neg] at h1
    exact h1.trans (add_le_add hI_sup (mul_le_mul ((Complex.abs_im_le_norm z).trans hzn.le) hdyI_sup (abs_nonneg _) hr.le))
  have hdx_a2 : |dx W.2.2 z| ≤ (1 + C_m) + r * C_ψ := by
    have heq : W.2.2 = fun X => Complex.reCLM X * I X := funext H.ha2
    rw [heq, dx_mul' Complex.reCLM.contDiff hI_cd z,
        show dx (fun w : ℂ => Complex.reCLM w) z = 1 by simp [dx, Complex.add_re], one_mul]
    change |I z + z.re * dx I z| ≤ (1 + C_m) + r * C_ψ
    have h1 := abs_add_le (I z) (z.re * dx I z)
    rw [abs_mul] at h1
    exact h1.trans (add_le_add hI_sup (mul_le_mul ((Complex.abs_re_le_norm z).trans hzn.le) hdxI_sup (abs_nonneg _) hr.le))
  have hdy_a2 : |dy W.2.2 z| ≤ r * C_ψ := by
    have heq : W.2.2 = fun X => Complex.reCLM X * I X := funext H.ha2
    rw [heq, dy_mul' Complex.reCLM.contDiff hI_cd z,
        show dy (fun w : ℂ => Complex.reCLM w) z = 0 by simp [dy, Complex.add_re, Complex.mul_re, deriv_const], zero_mul, zero_add]
    change |z.re * dy I z| ≤ r * C_ψ; rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm z).trans hzn.le) hdyI_sup (abs_nonneg _) hr.le
  have hp_cases : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
  rcases hp_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨(Complex.abs_re_le_norm _).trans ((H.hnorm z hz).trans (by dsimp [S]; nlinarith)),
            (Complex.abs_im_le_norm _).trans ((H.hnorm z hz).trans (by dsimp [S]; nlinarith)),
            (H.hBbd z hz).trans ((div_le_self hCm.le H.hh1).trans (by dsimp [S]; nlinarith)),
            ha1_sup.trans (by dsimp [S]; nlinarith),
            ha2_sup.trans (by dsimp [S]; nlinarith)⟩
  · refine ⟨(by change |dx (fun w => (W.1 w).re) z| ≤ S; rw [dx_re H.ok.1 z]; exact (Complex.abs_re_le_norm _).trans (hdxc_sup.trans (by dsimp [S]; nlinarith))),
            (by change |dx (fun w => (W.1 w).im) z| ≤ S; rw [dx_im H.ok.1 z]; exact (Complex.abs_im_le_norm _).trans (hdxc_sup.trans (by dsimp [S]; nlinarith))),
            (by change |dx (fun w => B W w - 1) z| ≤ S; rw [show dx (fun w => B W w - 1) z = dx (B W) z from by simp [dx, deriv_sub_const]]; exact (hdxB_sup z hz).trans (by dsimp [S]; nlinarith)),
            hdx_a1.trans (by dsimp [S]; nlinarith),
            hdx_a2.trans (by dsimp [S]; nlinarith)⟩
  · refine ⟨(by change |dy (fun w => (W.1 w).re) z| ≤ S; rw [dy_re H.ok.1 z]; exact (Complex.abs_re_le_norm _).trans (hdyc_sup.trans (by dsimp [S]; nlinarith))),
            (by change |dy (fun w => (W.1 w).im) z| ≤ S; rw [dy_im H.ok.1 z]; exact (Complex.abs_im_le_norm _).trans (hdyc_sup.trans (by dsimp [S]; nlinarith))),
            (by change |dy (fun w => B W w - 1) z| ≤ S; rw [show dy (fun w => B W w - 1) z = dy (B W) z from by simp [dy, deriv_sub_const]]; exact (hdyB_sup z hz).trans (by dsimp [S]; nlinarith)),
            hdy_a1.trans (by dsimp [S]; nlinarith),
            hdy_a2.trans (by dsimp [S]; nlinarith)⟩

/-- `H²` elliptic step boosting `ψ` from order `k + 1` to `k + 2` on a slightly smaller ball. -/
private lemma mv1_hstep_psi {l u C_ψ C_m K_c : ℝ} (hl : 0 < l) (hKc : 1 ≤ K_c)
    (hcacc : ∀ (z₀ : ℂ) {ρ R : ℝ}, 0 ≤ ρ → ρ < R → ∀ (v : ℂ → ℝ), ContDiff ℝ sm v →
      (∫ z in Metric.ball z₀ ρ, dx v z ^ 2 + dy v z ^ 2) ≤
        (R - ρ) ^ 2 * (∫ z in Metric.ball z₀ R, lap v z ^ 2) +
          K_c / (R - ρ) ^ 2 * (∫ z in Metric.ball z₀ R, v z ^ 2) ∧
      (∫ z in Metric.ball z₀ ρ, dx (dx v) z ^ 2 + 2 * dx (dy v) z ^ 2 + dy (dy v) z ^ 2) ≤
        4 * (∫ z in Metric.ball z₀ R, lap v z ^ 2) +
          K_c / (R - ρ) ^ 2 * (∫ z in Metric.ball z₀ R, dx v z ^ 2 + dy v z ^ 2) +
          K_c / (R - ρ) ^ 4 * (∫ z in Metric.ball z₀ R, v z ^ 2))
    (k : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    {C_prev S_prev : ℝ} (hCp : 0 < C_prev) (hSp : 0 < S_prev)
    {s : ℕ} (hsk : k ≤ s + s + 1) (hsk1 : k ≤ (s - 1) + s + 1) (hs1 : 1 ≤ s) :
    ∃ C_new : ℝ, 0 < C_new ∧ ∀ {W : Field} {b h : ℝ}, MV1FieldHyp l u C_ψ C_m r₂ W b h →
      (∀ p q, p + q ≤ k + 1 →
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD p q (fun z => (W.1 z).re)) ≤ C_prev ∧
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD p q (fun z => (W.1 z).im)) ≤ C_prev ∧
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD p q (fun z => B W z - 1)) ≤ C_prev ∧
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD p q W.2.1) ≤ C_prev ∧
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD p q W.2.2) ≤ C_prev) →
      (∀ p q, p + q ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) r₂,
        |iterD p q (fun w => (W.1 w).re) z| ≤ S_prev ∧
        |iterD p q (fun w => (W.1 w).im) z| ≤ S_prev ∧
        |iterD p q (fun w => B W w - 1) z| ≤ S_prev ∧
        |iterD p q W.2.1 z| ≤ S_prev ∧
        |iterD p q W.2.2 z| ≤ S_prev) →
      ∀ p q, p + q ≤ k + 2 →
        l2Norm (Metric.ball (0 : ℂ) r₁) (iterD p q (fun z => (W.1 z).re)) ≤ C_new ∧
        l2Norm (Metric.ball (0 : ℂ) r₁) (iterD p q (fun z => (W.1 z).im)) ≤ C_new := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hlt
  have hδ : 0 < r₂ - r₁ := sub_pos.mpr hlt
  set A_bd := (2 : ℝ) ^ k * (2 * S_prev * C_prev)
  set T_bd := (2 : ℝ) ^ k * ((2 : ℝ) ^ s * S_prev ^ 2 * C_prev + S_prev * A_bd)
  set M_rhs := 6 * A_bd + 2 * T_bd + (1 / l) * (C_prev + 2 * T_bd)
  set C_new := max C_prev (2 * M_rhs + 2 * K_c / (r₂ - r₁) * C_prev + K_c / (r₂ - r₁) ^ 2 * C_prev) + 1
  refine ⟨C_new, by dsimp [C_new]; positivity, fun {W b h} H hL2 hSup => ?_⟩
  set ur : ℂ → ℝ := fun z => (W.1 z).re
  set ui : ℂ → ℝ := fun z => (W.1 z).im
  set a1 : ℂ → ℝ := W.2.1
  set a2 : ℂ → ℝ := W.2.2
  have hur : ContDiff ℝ sm ur := Complex.reCLM.contDiff.comp H.ok.1
  have hui : ContDiff ℝ sm ui := Complex.imCLM.contDiff.comp H.ok.1
  have ha1 : ContDiff ℝ sm a1 := H.ok.2.1
  have ha2 : ContDiff ℝ sm a2 := H.ok.2.2
  have hlap_re : ∀ z ∈ Metric.ball (0 : ℂ) r₂,
      lap ur z =
        (-2 * (a1 z * dx ui z + a2 z * dy ui z) - (dx a1 z * ui z + dy a2 z * ui z)) +
        ((a1 z * a1 z) * ur z + (a2 z * a2 z) * ur z) -
        (1 / b) * (ur z - ((ur z * ur z) * ur z + (ui z * ui z) * ur z)) := fun z hz => by
    have hp := congrArg Complex.re (H.hpde z hz)
    rw [← lap_re H.ok.1 z] at hp
    have hns : ‖W.1 z‖ ^ 2 = ur z * ur z + ui z * ui z := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      hns, Complex.re_ofNat, Complex.im_ofNat] at hp
    rw [dx_im H.ok.1 z, dy_im H.ok.1 z]
    dsimp only [ur, ui, a1, a2] at hp ⊢; linarith
  have hlap_im : ∀ z ∈ Metric.ball (0 : ℂ) r₂,
      lap ui z =
        (2 * (a1 z * dx ur z + a2 z * dy ur z) + (dx a1 z * ur z + dy a2 z * ur z)) +
        ((a1 z * a1 z) * ui z + (a2 z * a2 z) * ui z) -
        (1 / b) * (ui z - ((ur z * ur z) * ui z + (ui z * ui z) * ui z)) := fun z hz => by
    have hp := congrArg Complex.im (H.hpde z hz)
    rw [← lap_im H.ok.1 z] at hp
    have hns : ‖W.1 z‖ ^ 2 = ur z * ur z + ui z * ui z := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_im, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      hns, Complex.re_ofNat, Complex.im_ofNat] at hp
    rw [dx_re H.ok.1 z, dy_re H.ok.1 z]
    dsimp only [ur, ui, a1, a2] at hp ⊢; linarith
  have hlap_bd : ∀ α β : ℕ, α + β ≤ k →
      l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (lap ur)) ≤ M_rhs ∧
      l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (lap ui)) ≤ M_rhs := by
    intro α β hαβ
    have hb_pos : 0 < b := lt_of_lt_of_le hl H.hb.1
    have h1b : |1 / b| ≤ 1 / l := by
      rw [abs_of_pos (one_div_pos.mpr hb_pos)]
      exact div_le_div_of_nonneg_left zero_le_one hl H.hb.1
    have hbd_ad : ∀ {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g),
        (∀ i j, i + j ≤ k + 1 → l2Norm (Metric.ball (0 : ℂ) r₂) (iterD i j f) ≤ C_prev) →
        (∀ i j, i + j ≤ k + 1 → l2Norm (Metric.ball (0 : ℂ) r₂) (iterD i j g) ≤ C_prev) →
        (∀ i j, i + j ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) r₂, |iterD i j f z| ≤ S_prev) →
        (∀ i j, i + j ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) r₂, |iterD i j g z| ≤ S_prev) →
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (fun z => f z * dx g z)) ≤ A_bd ∧
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (fun z => f z * dy g z)) ≤ A_bd := by
      intro f g hf hg hfL hgL hfS hgS
      have hp2 : (2 : ℝ) ^ (α + β) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hαβ
      have hx := l2Norm_iterD_mul_le hr₂ hf (contDiff_dx hg) hCp.le hCp.le hSp.le hSp.le
        (fun i j hij => hfL i j (by omega))
        (fun i j hij => by rw [← iterD_dx_comm i j hg]; exact hgL (i + 1) j (by omega))
        hfS (fun i j hij z hz => by rw [← iterD_dx_comm i j hg]; exact hgS (i + 1) j (by omega) z hz)
        (kf := k) (kg := k) (sf := s) (sg := s - 1) hαβ hαβ (by omega)
      have hy := l2Norm_iterD_mul_le hr₂ hf (contDiff_dy hg) hCp.le hCp.le hSp.le hSp.le
        (fun i j hij => hfL i j (by omega))
        (fun i j hij => by rw [iterD_dy_eq i j g]; exact hgL i (j + 1) (by omega))
        hfS (fun i j hij z hz => by rw [iterD_dy_eq i j g]; exact hgS i (j + 1) (by omega) z hz)
        (kf := k) (kg := k) (sf := s) (sg := s - 1) hαβ hαβ (by omega)
      have heq_sc : S_prev * C_prev + S_prev * C_prev = 2 * S_prev * C_prev := by ring
      rw [heq_sc] at hx hy
      exact ⟨hx.trans (mul_le_mul_of_nonneg_right hp2 (by positivity)),
             hy.trans (mul_le_mul_of_nonneg_right hp2 (by positivity))⟩
    have hbd_trip : ∀ {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g),
        (∀ i j, i + j ≤ k + 1 → l2Norm (Metric.ball (0 : ℂ) r₂) (iterD i j f) ≤ C_prev) →
        (∀ i j, i + j ≤ k + 1 → l2Norm (Metric.ball (0 : ℂ) r₂) (iterD i j g) ≤ C_prev) →
        (∀ i j, i + j ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) r₂, |iterD i j f z| ≤ S_prev) →
        (∀ i j, i + j ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) r₂, |iterD i j g z| ≤ S_prev) →
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (fun z => (f z * f z) * g z)) ≤ T_bd := by
      intro f g hf hg hfL hgL hfS hgS
      have hp2 : (2 : ℝ) ^ (α + β) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hαβ
      have hsq : ∀ i j, i + j ≤ k → l2Norm (Metric.ball (0 : ℂ) r₂) (iterD i j (fun z => f z * f z)) ≤ A_bd := by
        intro i j hij
        have h1 := l2Norm_iterD_mul_le hr₂ hf hf hCp.le hCp.le hSp.le hSp.le
          (fun a b hab => hfL a b (by omega)) (fun a b hab => hfL a b (by omega))
          hfS hfS (kf := k) (kg := k) (sf := s) (sg := s) hij hij (by omega)
        have hpi : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hij
        rw [show S_prev * C_prev + S_prev * C_prev = 2 * S_prev * C_prev by ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hpi (by positivity))
      have h1 := l2Norm_iterD_mul_le hr₂ (hf.mul hf) hg
        (by dsimp [A_bd]; positivity) hCp.le (by positivity) hSp.le
        hsq (fun i j hij => hgL i j (by omega))
        (fun i j hij z hz => sup_prod_iterD hSp.le hf hf hfS hfS hij hz) hgS
        (kf := k) (kg := k) (sf := s) (sg := s) hαβ hαβ (by omega)
      have hnn : 0 ≤ (2 : ℝ) ^ s * S_prev ^ 2 * C_prev + S_prev * A_bd := by
        dsimp [A_bd]; positivity
      calc _ ≤ (2 : ℝ) ^ (α + β) * ((2 : ℝ) ^ s * S_prev ^ 2 * C_prev + S_prev * A_bd) := h1
        _ ≤ T_bd := mul_le_mul_of_nonneg_right hp2 hnn
    have hre_bd : l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (lap ur)) ≤ M_rhs := by
      rw [l2Norm_congr_ball (iterD_congr_ball hlap_re α β)]
      have h1 := (hbd_ad ha1 hui (fun i j h => (hL2 i j h).2.2.2.1) (fun i j h => (hL2 i j h).2.1)
        (fun i j h z hz => (hSup i j h z hz).2.2.2.1) (fun i j h z hz => (hSup i j h z hz).2.1)).1
      have h2 := (hbd_ad ha2 hui (fun i j h => (hL2 i j h).2.2.2.2) (fun i j h => (hL2 i j h).2.1)
        (fun i j h z hz => (hSup i j h z hz).2.2.2.2) (fun i j h z hz => (hSup i j h z hz).2.1)).2
      have h3 := (hbd_ad hui ha1 (fun i j h => (hL2 i j h).2.1) (fun i j h => (hL2 i j h).2.2.2.1)
        (fun i j h z hz => (hSup i j h z hz).2.1) (fun i j h z hz => (hSup i j h z hz).2.2.2.1)).1
      have h4 := (hbd_ad hui ha2 (fun i j h => (hL2 i j h).2.1) (fun i j h => (hL2 i j h).2.2.2.2)
        (fun i j h z hz => (hSup i j h z hz).2.1) (fun i j h z hz => (hSup i j h z hz).2.2.2.2)).2
      have h5 := hbd_trip ha1 hur (fun i j h => (hL2 i j h).2.2.2.1) (fun i j h => (hL2 i j h).1)
        (fun i j h z hz => (hSup i j h z hz).2.2.2.1) (fun i j h z hz => (hSup i j h z hz).1)
      have h6 := hbd_trip ha2 hur (fun i j h => (hL2 i j h).2.2.2.2) (fun i j h => (hL2 i j h).1)
        (fun i j h z hz => (hSup i j h z hz).2.2.2.2) (fun i j h z hz => (hSup i j h z hz).1)
      have h7 := hbd_trip hur hur (fun i j h => (hL2 i j h).1) (fun i j h => (hL2 i j h).1)
        (fun i j h z hz => (hSup i j h z hz).1) (fun i j h z hz => (hSup i j h z hz).1)
      have h8 := hbd_trip hui hur (fun i j h => (hL2 i j h).2.1) (fun i j h => (hL2 i j h).1)
        (fun i j h z hz => (hSup i j h z hz).2.1) (fun i j h z hz => (hSup i j h z hz).1)
      have hc3 : (fun z => dx a1 z * ui z) = fun z => ui z * dx a1 z := funext fun _ => mul_comm _ _
      have hc4 : (fun z => dy a2 z * ui z) = fun z => ui z * dy a2 z := funext fun _ => mul_comm _ _
      have h3' : l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (fun z => dx a1 z * ui z)) ≤ A_bd := hc3.symm ▸ h3
      have h4' : l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (fun z => dy a2 z * ui z)) ≤ A_bd := hc4.symm ▸ h4
      have hA1 := l2Norm_iterD_cmul_le (-2) ((ha1.mul (contDiff_dx hui)).add (ha2.mul (contDiff_dy hui)))
        (l2Norm_iterD_add_le (ha1.mul (contDiff_dx hui)) (ha2.mul (contDiff_dy hui)) h1 h2)
      have hA2 := l2Norm_iterD_add_le ((contDiff_dx ha1).mul hui) ((contDiff_dy ha2).mul hui) h3' h4'
      have hA12 := l2Norm_iterD_sub_le (contDiff_const.mul ((ha1.mul (contDiff_dx hui)).add (ha2.mul (contDiff_dy hui))))
        (((contDiff_dx ha1).mul hui).add ((contDiff_dy ha2).mul hui)) hA1 hA2
      have hB := l2Norm_iterD_add_le ((ha1.mul ha1).mul hur) ((ha2.mul ha2).mul hur) h5 h6
      have hC := l2Norm_iterD_cmul_le (1 / b) (hur.sub (((hur.mul hur).mul hur).add ((hui.mul hui).mul hur)))
        (l2Norm_iterD_sub_le hur (((hur.mul hur).mul hur).add ((hui.mul hui).mul hur))
          (hL2 α β (by omega)).1 (l2Norm_iterD_add_le ((hur.mul hur).mul hur) ((hui.mul hui).mul hur) h7 h8))
      have hC' : l2Norm (Metric.ball (0 : ℂ) r₂)
          (iterD α β (fun w => (1 / b) * (ur w - ((ur w * ur w) * ur w + (ui w * ui w) * ur w)))) ≤
          (1 / l) * (C_prev + 2 * T_bd) :=
        hC.trans (by
          have hnn : 0 ≤ C_prev + (T_bd + T_bd) := by dsimp [T_bd, A_bd]; positivity
          have := mul_le_mul_of_nonneg_right h1b hnn; linarith)
      have hAll := l2Norm_iterD_sub_le
        (((contDiff_const.mul ((ha1.mul (contDiff_dx hui)).add (ha2.mul (contDiff_dy hui)))).sub
          (((contDiff_dx ha1).mul hui).add ((contDiff_dy ha2).mul hui))).add
         (((ha1.mul ha1).mul hur).add ((ha2.mul ha2).mul hur)))
        (contDiff_const.mul (hur.sub (((hur.mul hur).mul hur).add ((hui.mul hui).mul hur))))
        (l2Norm_iterD_add_le
          ((contDiff_const.mul ((ha1.mul (contDiff_dx hui)).add (ha2.mul (contDiff_dy hui)))).sub
            (((contDiff_dx ha1).mul hui).add ((contDiff_dy ha2).mul hui)))
          (((ha1.mul ha1).mul hur).add ((ha2.mul ha2).mul hur)) hA12 hB) hC'
      have habs2 : |(-2 : ℝ)| = 2 := by norm_num
      rw [habs2] at hAll
      dsimp [M_rhs]; linarith
    have him_bd : l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (lap ui)) ≤ M_rhs := by
      rw [l2Norm_congr_ball (iterD_congr_ball hlap_im α β)]
      have h1 := (hbd_ad ha1 hur (fun i j h => (hL2 i j h).2.2.2.1) (fun i j h => (hL2 i j h).1)
        (fun i j h z hz => (hSup i j h z hz).2.2.2.1) (fun i j h z hz => (hSup i j h z hz).1)).1
      have h2 := (hbd_ad ha2 hur (fun i j h => (hL2 i j h).2.2.2.2) (fun i j h => (hL2 i j h).1)
        (fun i j h z hz => (hSup i j h z hz).2.2.2.2) (fun i j h z hz => (hSup i j h z hz).1)).2
      have h3 := (hbd_ad hur ha1 (fun i j h => (hL2 i j h).1) (fun i j h => (hL2 i j h).2.2.2.1)
        (fun i j h z hz => (hSup i j h z hz).1) (fun i j h z hz => (hSup i j h z hz).2.2.2.1)).1
      have h4 := (hbd_ad hur ha2 (fun i j h => (hL2 i j h).1) (fun i j h => (hL2 i j h).2.2.2.2)
        (fun i j h z hz => (hSup i j h z hz).1) (fun i j h z hz => (hSup i j h z hz).2.2.2.2)).2
      have h5 := hbd_trip ha1 hui (fun i j h => (hL2 i j h).2.2.2.1) (fun i j h => (hL2 i j h).2.1)
        (fun i j h z hz => (hSup i j h z hz).2.2.2.1) (fun i j h z hz => (hSup i j h z hz).2.1)
      have h6 := hbd_trip ha2 hui (fun i j h => (hL2 i j h).2.2.2.2) (fun i j h => (hL2 i j h).2.1)
        (fun i j h z hz => (hSup i j h z hz).2.2.2.2) (fun i j h z hz => (hSup i j h z hz).2.1)
      have h7 := hbd_trip hur hui (fun i j h => (hL2 i j h).1) (fun i j h => (hL2 i j h).2.1)
        (fun i j h z hz => (hSup i j h z hz).1) (fun i j h z hz => (hSup i j h z hz).2.1)
      have h8 := hbd_trip hui hui (fun i j h => (hL2 i j h).2.1) (fun i j h => (hL2 i j h).2.1)
        (fun i j h z hz => (hSup i j h z hz).2.1) (fun i j h z hz => (hSup i j h z hz).2.1)
      have hc3 : (fun z => dx a1 z * ur z) = fun z => ur z * dx a1 z := funext fun _ => mul_comm _ _
      have hc4 : (fun z => dy a2 z * ur z) = fun z => ur z * dy a2 z := funext fun _ => mul_comm _ _
      have h3' : l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (fun z => dx a1 z * ur z)) ≤ A_bd := hc3.symm ▸ h3
      have h4' : l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (fun z => dy a2 z * ur z)) ≤ A_bd := hc4.symm ▸ h4
      have hA1 := l2Norm_iterD_cmul_le 2 ((ha1.mul (contDiff_dx hur)).add (ha2.mul (contDiff_dy hur)))
        (l2Norm_iterD_add_le (ha1.mul (contDiff_dx hur)) (ha2.mul (contDiff_dy hur)) h1 h2)
      have hA2 := l2Norm_iterD_add_le ((contDiff_dx ha1).mul hur) ((contDiff_dy ha2).mul hur) h3' h4'
      have hA12 := l2Norm_iterD_add_le (contDiff_const.mul ((ha1.mul (contDiff_dx hur)).add (ha2.mul (contDiff_dy hur))))
        (((contDiff_dx ha1).mul hur).add ((contDiff_dy ha2).mul hur)) hA1 hA2
      have hB := l2Norm_iterD_add_le ((ha1.mul ha1).mul hui) ((ha2.mul ha2).mul hui) h5 h6
      have hC := l2Norm_iterD_cmul_le (1 / b) (hui.sub (((hur.mul hur).mul hui).add ((hui.mul hui).mul hui)))
        (l2Norm_iterD_sub_le hui (((hur.mul hur).mul hui).add ((hui.mul hui).mul hui))
          (hL2 α β (by omega)).2.1 (l2Norm_iterD_add_le ((hur.mul hur).mul hui) ((hui.mul hui).mul hui) h7 h8))
      have hC' : l2Norm (Metric.ball (0 : ℂ) r₂)
          (iterD α β (fun w => (1 / b) * (ui w - ((ur w * ur w) * ui w + (ui w * ui w) * ui w)))) ≤
          (1 / l) * (C_prev + 2 * T_bd) :=
        hC.trans (by
          have hnn : 0 ≤ C_prev + (T_bd + T_bd) := by dsimp [T_bd, A_bd]; positivity
          have := mul_le_mul_of_nonneg_right h1b hnn; linarith)
      have hAll := l2Norm_iterD_sub_le
        (((contDiff_const.mul ((ha1.mul (contDiff_dx hur)).add (ha2.mul (contDiff_dy hur)))).add
          (((contDiff_dx ha1).mul hur).add ((contDiff_dy ha2).mul hur))).add
         (((ha1.mul ha1).mul hui).add ((ha2.mul ha2).mul hui)))
        (contDiff_const.mul (hui.sub (((hur.mul hur).mul hui).add ((hui.mul hui).mul hui))))
        (l2Norm_iterD_add_le
          ((contDiff_const.mul ((ha1.mul (contDiff_dx hur)).add (ha2.mul (contDiff_dy hur)))).add
            (((contDiff_dx ha1).mul hur).add ((contDiff_dy ha2).mul hur)))
          (((ha1.mul ha1).mul hui).add ((ha2.mul ha2).mul hui)) hA12 hB) hC'
      have habs2 : |(2 : ℝ)| = 2 := by norm_num
      rw [habs2] at hAll
      dsimp [M_rhs]; linarith
    exact ⟨hre_bd, him_bd⟩
  intro p q hpq
  by_cases hle : p + q ≤ k + 1
  · exact ⟨(l2Norm_ball_mono hlt.le (contDiff_iterD p q hur)).trans
            ((hL2 p q hle).1.trans (by dsimp [C_new]; linarith [le_max_left C_prev (2 * M_rhs + 2 * K_c / (r₂ - r₁) * C_prev + K_c / (r₂ - r₁) ^ 2 * C_prev)])),
           (l2Norm_ball_mono hlt.le (contDiff_iterD p q hui)).trans
            ((hL2 p q hle).2.1.trans (by dsimp [C_new]; linarith [le_max_left C_prev (2 * M_rhs + 2 * K_c / (r₂ - r₁) * C_prev + K_c / (r₂ - r₁) ^ 2 * C_prev)]))⟩
  · obtain ⟨α, β, hαβ, hcase⟩ : ∃ α β : ℕ, α + β = k ∧
        ((p = α + 2 ∧ q = β) ∨ (p = α + 1 ∧ q = β + 1) ∨ (p = α ∧ q = β + 2)) := by
      by_cases hp2 : 2 ≤ p
      · exact ⟨p - 2, q, by omega, Or.inl ⟨by omega, rfl⟩⟩
      · by_cases hp1 : 1 ≤ p
        · exact ⟨p - 1, q - 1, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        · exact ⟨0, q - 2, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    have happly : ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ sm f),
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β f) ≤ C_prev →
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD (α + 1) β f) ≤ C_prev →
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α (β + 1) f) ≤ C_prev →
        l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β (lap f)) ≤ M_rhs →
        l2Norm (Metric.ball (0 : ℂ) r₁) (iterD p q f) ≤ C_new := fun f hf h0 hx hy hl' => by
      have hc := l2Norm_cacc_H2 hKc hcacc (z₀ := 0) hr₁.le hlt (contDiff_iterD α β hf)
      have hdx_eq : dx (iterD α β f) = iterD (α + 1) β f := rfl
      have hdy_eq : dy (iterD α β f) = iterD α (β + 1) f := iterD_dy_comm α β hf
      have hxx_eq : dx (dx (iterD α β f)) = iterD (α + 2) β f := rfl
      have hxy_eq : dx (dy (iterD α β f)) = iterD (α + 1) (β + 1) f := by rw [hdy_eq]; rfl
      have hyy_eq : dy (dy (iterD α β f)) = iterD α (β + 2) f := by rw [hdy_eq, iterD_dy_comm α (β + 1) hf]
      have hlap_eq : lap (iterD α β f) = iterD α β (lap f) := iterD_lap_comm α β hf
      have hT_le : 2 * l2Norm (Metric.ball (0 : ℂ) r₂) (lap (iterD α β f)) +
          K_c / (r₂ - r₁) * (l2Norm (Metric.ball (0 : ℂ) r₂) (dx (iterD α β f)) +
            l2Norm (Metric.ball (0 : ℂ) r₂) (dy (iterD α β f))) +
          K_c / (r₂ - r₁) ^ 2 * l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β f) ≤ C_new := by
        rw [hlap_eq, hdx_eq, hdy_eq]
        have h1 : K_c / (r₂ - r₁) * (l2Norm (Metric.ball (0 : ℂ) r₂) (iterD (α + 1) β f) +
            l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α (β + 1) f)) ≤ 2 * K_c / (r₂ - r₁) * C_prev := by
          have := mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity : 0 ≤ K_c / (r₂ - r₁))
          linarith [show K_c / (r₂ - r₁) * (C_prev + C_prev) = 2 * K_c / (r₂ - r₁) * C_prev by ring]
        have h2 : K_c / (r₂ - r₁) ^ 2 * l2Norm (Metric.ball (0 : ℂ) r₂) (iterD α β f) ≤
            K_c / (r₂ - r₁) ^ 2 * C_prev :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
        dsimp [C_new]
        linarith [le_max_right C_prev (2 * M_rhs + 2 * K_c / (r₂ - r₁) * C_prev + K_c / (r₂ - r₁) ^ 2 * C_prev)]
      rcases hcase with ⟨hp_e, hq_e⟩ | ⟨hp_e, hq_e⟩ | ⟨hp_e, hq_e⟩
      · rw [hp_e, hq_e, ← hxx_eq]; exact hc.1.trans hT_le
      · rw [hp_e, hq_e, ← hxy_eq]; exact hc.2.1.trans hT_le
      · rw [hp_e, hq_e, ← hyy_eq]; exact hc.2.2.trans hT_le
    exact ⟨happly ur hur (hL2 α β (by omega)).1 (hL2 (α + 1) β (by omega)).1 (hL2 α (β + 1) (by omega)).1 (hlap_bd α β (by omega)).1,
           happly ui hui (hL2 α β (by omega)).2.1 (hL2 (α + 1) β (by omega)).2.1 (hL2 α (β + 1) (by omega)).2.1 (hlap_bd α β (by omega)).2⟩

/-- First-order `∇B` step boosting `B - 1` from order `k` to `k + 1` on `ball 0 r` with NO radius loss. -/
private lemma mv1_hstep_B {l u C_ψ C_m : ℝ} (k : ℕ) {r : ℝ} (hr : 0 < r)
    {C_ψB S_ψ S_a : ℝ} (hC : 0 < C_ψB) (hSψ : 0 < S_ψ) (hSa : 0 < S_a)
    {s_ψ s_a : ℕ} (hsψ1 : 1 ≤ s_ψ) (h1 : k ≤ s_ψ + (s_ψ - 1) + 1) (h2 : k ≤ s_ψ + s_a + 1) (h3 : k ≤ s_ψ + s_ψ + 1) :
    ∃ C_new : ℝ, 0 < C_new ∧ ∀ {W : Field} {b h : ℝ}, MV1FieldHyp l u C_ψ C_m r W b h →
      (∀ p q, p + q ≤ k + 1 →
        l2Norm (Metric.ball (0 : ℂ) r) (iterD p q (fun z => (W.1 z).re)) ≤ C_ψB ∧
        l2Norm (Metric.ball (0 : ℂ) r) (iterD p q (fun z => (W.1 z).im)) ≤ C_ψB) →
      (∀ p q, p + q ≤ k →
        l2Norm (Metric.ball (0 : ℂ) r) (iterD p q (fun z => B W z - 1)) ≤ C_ψB ∧
        l2Norm (Metric.ball (0 : ℂ) r) (iterD p q W.2.1) ≤ C_ψB ∧
        l2Norm (Metric.ball (0 : ℂ) r) (iterD p q W.2.2) ≤ C_ψB) →
      (∀ p q, p + q ≤ s_ψ → ∀ z ∈ Metric.ball (0 : ℂ) r,
        |iterD p q (fun w => (W.1 w).re) z| ≤ S_ψ ∧
        |iterD p q (fun w => (W.1 w).im) z| ≤ S_ψ) →
      (∀ p q, p + q ≤ s_a → ∀ z ∈ Metric.ball (0 : ℂ) r,
        |iterD p q W.2.1 z| ≤ S_a ∧
        |iterD p q W.2.2 z| ≤ S_a) →
      ∀ p q, p + q ≤ k + 1 →
        l2Norm (Metric.ball (0 : ℂ) r) (iterD p q (fun z => B W z - 1)) ≤ C_new := by
  set A_bd := (2 : ℝ) ^ k * (2 * S_ψ * C_ψB)
  set T_bd := (2 : ℝ) ^ k * ((2 : ℝ) ^ s_ψ * S_ψ ^ 2 * C_ψB + S_a * A_bd)
  set C_new := max C_ψB (2 * A_bd + 2 * T_bd) + 1
  refine ⟨C_new, by dsimp [C_new]; positivity, fun {W b h} H hψL haBL hψS haS p q hpq => ?_⟩
  by_cases hle : p + q ≤ k
  · exact (haBL p q hle).1.trans (by dsimp [C_new]; linarith [le_max_left C_ψB (2 * A_bd + 2 * T_bd)])
  · set ur : ℂ → ℝ := fun z => (W.1 z).re
    set ui : ℂ → ℝ := fun z => (W.1 z).im
    set a1 : ℂ → ℝ := W.2.1
    set a2 : ℂ → ℝ := W.2.2
    have hur : ContDiff ℝ sm ur := Complex.reCLM.contDiff.comp H.ok.1
    have hui : ContDiff ℝ sm ui := Complex.imCLM.contDiff.comp H.ok.1
    have ha1 : ContDiff ℝ sm a1 := H.ok.2.1
    have ha2 : ContDiff ℝ sm a2 := H.ok.2.2
    have hB_cd : ContDiff ℝ sm (fun z => B W z - 1) := (contDiff_B H.ok).sub contDiff_const
    have hbd_sq_a : ∀ {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
        {α β : ℕ} (hαβ : α + β ≤ k),
        (∀ i j, i + j ≤ k + 1 → l2Norm (Metric.ball (0 : ℂ) r) (iterD i j f) ≤ C_ψB) →
        (∀ i j, i + j ≤ k → l2Norm (Metric.ball (0 : ℂ) r) (iterD i j g) ≤ C_ψB) →
        (∀ i j, i + j ≤ s_ψ → ∀ z ∈ Metric.ball (0 : ℂ) r, |iterD i j f z| ≤ S_ψ) →
        (∀ i j, i + j ≤ s_a → ∀ z ∈ Metric.ball (0 : ℂ) r, |iterD i j g z| ≤ S_a) →
        l2Norm (Metric.ball (0 : ℂ) r) (iterD α β (fun z => (f z * f z) * g z)) ≤ T_bd := by
      intro f g hf hg α β hαβ hfL hgL hfS hgS
      have hp2 : (2 : ℝ) ^ (α + β) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hαβ
      have hsq : ∀ i j, i + j ≤ k → l2Norm (Metric.ball (0 : ℂ) r) (iterD i j (fun z => f z * f z)) ≤ A_bd := by
        intro i j hij
        have hh := l2Norm_iterD_mul_le hr hf hf hC.le hC.le hSψ.le hSψ.le
          (fun a b hab => hfL a b (by omega)) (fun a b hab => hfL a b (by omega))
          hfS hfS (kf := k) (kg := k) (sf := s_ψ) (sg := s_ψ) hij hij (by omega)
        have hpi : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hij
        rw [show S_ψ * C_ψB + S_ψ * C_ψB = 2 * S_ψ * C_ψB by ring] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right hpi (by positivity))
      have hh := l2Norm_iterD_mul_le hr (hf.mul hf) hg
        (by dsimp [A_bd]; positivity) hC.le (by positivity) hSa.le
        hsq hgL (fun i j hij z hz => sup_prod_iterD hSψ.le hf hf hfS hfS hij hz) hgS
        (kf := k) (kg := k) (sf := s_ψ) (sg := s_a) hαβ hαβ (by omega)
      have hnn : 0 ≤ (2 : ℝ) ^ s_ψ * S_ψ ^ 2 * C_ψB + S_a * A_bd := by dsimp [A_bd]; positivity
      exact hh.trans (mul_le_mul_of_nonneg_right hp2 hnn)
    have hbd_pd : ∀ {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
        {α β : ℕ} (hαβ : α + β ≤ k),
        (∀ i j, i + j ≤ k + 1 → l2Norm (Metric.ball (0 : ℂ) r) (iterD i j f) ≤ C_ψB) →
        (∀ i j, i + j ≤ k + 1 → l2Norm (Metric.ball (0 : ℂ) r) (iterD i j g) ≤ C_ψB) →
        (∀ i j, i + j ≤ s_ψ → ∀ z ∈ Metric.ball (0 : ℂ) r, |iterD i j f z| ≤ S_ψ) →
        (∀ i j, i + j ≤ s_ψ → ∀ z ∈ Metric.ball (0 : ℂ) r, |iterD i j g z| ≤ S_ψ) →
        l2Norm (Metric.ball (0 : ℂ) r) (iterD α β (fun z => f z * dx g z)) ≤ A_bd ∧
        l2Norm (Metric.ball (0 : ℂ) r) (iterD α β (fun z => f z * dy g z)) ≤ A_bd := by
      intro f g hf hg α β hαβ hfL hgL hfS hgS
      have hp2 : (2 : ℝ) ^ (α + β) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hαβ
      have hx := l2Norm_iterD_mul_le hr hf (contDiff_dx hg) hC.le hC.le hSψ.le hSψ.le
        (fun i j hij => hfL i j (by omega))
        (fun i j hij => by rw [← iterD_dx_comm i j hg]; exact hgL (i + 1) j (by omega))
        hfS (fun i j hij z hz => by rw [← iterD_dx_comm i j hg]; exact hgS (i + 1) j (by omega) z hz)
        (kf := k) (kg := k) (sf := s_ψ) (sg := s_ψ - 1) hαβ hαβ (by omega)
      have hy := l2Norm_iterD_mul_le hr hf (contDiff_dy hg) hC.le hC.le hSψ.le hSψ.le
        (fun i j hij => hfL i j (by omega))
        (fun i j hij => by rw [iterD_dy_eq i j g]; exact hgL i (j + 1) (by omega))
        hfS (fun i j hij z hz => by rw [iterD_dy_eq i j g]; exact hgS i (j + 1) (by omega) z hz)
        (kf := k) (kg := k) (sf := s_ψ) (sg := s_ψ - 1) hαβ hαβ (by omega)
      have heq_sc : S_ψ * C_ψB + S_ψ * C_ψB = 2 * S_ψ * C_ψB := by ring
      rw [heq_sc] at hx hy
      exact ⟨hx.trans (mul_le_mul_of_nonneg_right hp2 (by positivity)),
             hy.trans (mul_le_mul_of_nonneg_right hp2 (by positivity))⟩
    have h1h : |1 / h| ≤ 1 := by
      rw [abs_of_pos (one_div_pos.mpr (by linarith [H.hh1]))]
      exact div_le_one_of_le₀ H.hh1 (by linarith [H.hh1])
    by_cases hp1 : 1 ≤ p
    · set α := p - 1
      have hαq : α + q ≤ k := by omega
      have hrew : iterD p q (fun z => B W z - 1) = iterD α q (dx (fun z => B W z - 1)) := by
        rw [← iterD_dx_comm α q hB_cd, show α + 1 = p by omega]
      rw [hrew]
      have hdx_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, dx (fun w => B W w - 1) z =
          (-1 / h) * ((ur z * dy ui z - ui z * dy ur z) - ((ur z * ur z) * a2 z + (ui z * ui z) * a2 z)) := fun z hz => by
        have hsub : dx (fun w => B W w - 1) z = dx (B W) z := by dsimp [dx]; exact deriv_sub_const 1
        rw [hsub, H.hdxB z hz]
        dsimp only [ur, ui, a2]
        rw [dy_re H.ok.1 z, dy_im H.ok.1 z]
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          covY, dyc]
        ring
      rw [l2Norm_congr_ball (iterD_congr_ball hdx_eq α q)]
      have hp1' := (hbd_pd hur hui hαq (fun i j h => (hψL i j h).1) (fun i j h => (hψL i j h).2)
        (fun i j h z hz => (hψS i j h z hz).1) (fun i j h z hz => (hψS i j h z hz).2)).2
      have hp2' := (hbd_pd hui hur hαq (fun i j h => (hψL i j h).2) (fun i j h => (hψL i j h).1)
        (fun i j h z hz => (hψS i j h z hz).2) (fun i j h z hz => (hψS i j h z hz).1)).2
      have ht1 := hbd_sq_a hur ha2 hαq (fun i j h => (hψL i j h).1) (fun i j h => (haBL i j h).2.2)
        (fun i j h z hz => (hψS i j h z hz).1) (fun i j h z hz => (haS i j h z hz).2)
      have ht2 := hbd_sq_a hui ha2 hαq (fun i j h => (hψL i j h).2) (fun i j h => (haBL i j h).2.2)
        (fun i j h z hz => (hψS i j h z hz).2) (fun i j h z hz => (haS i j h z hz).2)
      have htot := l2Norm_iterD_cmul_le (-1 / h)
        ((hur.mul (contDiff_dy hui)).sub (hui.mul (contDiff_dy hur)) |>.sub
          (((hur.mul hur).mul ha2).add ((hui.mul hui).mul ha2)))
        (l2Norm_iterD_sub_le ((hur.mul (contDiff_dy hui)).sub (hui.mul (contDiff_dy hur)))
          (((hur.mul hur).mul ha2).add ((hui.mul hui).mul ha2))
          (l2Norm_iterD_sub_le (hur.mul (contDiff_dy hui)) (hui.mul (contDiff_dy hur)) hp1' hp2')
          (l2Norm_iterD_add_le ((hur.mul hur).mul ha2) ((hui.mul hui).mul ha2) ht1 ht2))
      have h1hn : |-1 / h| ≤ 1 := by simpa [neg_div, abs_neg] using h1h
      have hnn : 0 ≤ A_bd + A_bd + (T_bd + T_bd) := by dsimp [T_bd, A_bd]; positivity
      calc _ ≤ |-1 / h| * (A_bd + A_bd + (T_bd + T_bd)) := htot
        _ ≤ 1 * (A_bd + A_bd + (T_bd + T_bd)) := mul_le_mul_of_nonneg_right h1hn hnn
        _ ≤ C_new := by dsimp [C_new]; linarith [le_max_right C_ψB (2 * A_bd + 2 * T_bd)]
    · set β := q - 1
      have hpβ : p + β ≤ k := by omega
      have hrew : iterD p q (fun z => B W z - 1) = iterD p β (dy (fun z => B W z - 1)) := by
        rw [iterD_dy_eq p β, show β + 1 = q by omega]
      rw [hrew]
      have hdy_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, dy (fun w => B W w - 1) z =
          (1 / h) * ((ur z * dx ui z - ui z * dx ur z) - ((ur z * ur z) * a1 z + (ui z * ui z) * a1 z)) := fun z hz => by
        have hsub : dy (fun w => B W w - 1) z = dy (B W) z := by dsimp [dy]; exact deriv_sub_const 1
        rw [hsub, H.hdyB z hz]
        dsimp only [ur, ui, a1]
        rw [dx_re H.ok.1 z, dx_im H.ok.1 z]
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          covX, dxc]
        ring
      rw [l2Norm_congr_ball (iterD_congr_ball hdy_eq p β)]
      have hp1' := (hbd_pd hur hui hpβ (fun i j h => (hψL i j h).1) (fun i j h => (hψL i j h).2)
        (fun i j h z hz => (hψS i j h z hz).1) (fun i j h z hz => (hψS i j h z hz).2)).1
      have hp2' := (hbd_pd hui hur hpβ (fun i j h => (hψL i j h).2) (fun i j h => (hψL i j h).1)
        (fun i j h z hz => (hψS i j h z hz).2) (fun i j h z hz => (hψS i j h z hz).1)).1
      have ht1 := hbd_sq_a hur ha1 hpβ (fun i j h => (hψL i j h).1) (fun i j h => (haBL i j h).2.1)
        (fun i j h z hz => (hψS i j h z hz).1) (fun i j h z hz => (haS i j h z hz).1)
      have ht2 := hbd_sq_a hui ha1 hpβ (fun i j h => (hψL i j h).2) (fun i j h => (haBL i j h).2.1)
        (fun i j h z hz => (hψS i j h z hz).2) (fun i j h z hz => (haS i j h z hz).1)
      have htot := l2Norm_iterD_cmul_le (1 / h)
        ((hur.mul (contDiff_dx hui)).sub (hui.mul (contDiff_dx hur)) |>.sub
          (((hur.mul hur).mul ha1).add ((hui.mul hui).mul ha1)))
        (l2Norm_iterD_sub_le ((hur.mul (contDiff_dx hui)).sub (hui.mul (contDiff_dx hur)))
          (((hur.mul hur).mul ha1).add ((hui.mul hui).mul ha1))
          (l2Norm_iterD_sub_le (hur.mul (contDiff_dx hui)) (hui.mul (contDiff_dx hur)) hp1' hp2')
          (l2Norm_iterD_add_le ((hur.mul hur).mul ha1) ((hui.mul hui).mul ha1) ht1 ht2))
      have hnn : 0 ≤ A_bd + A_bd + (T_bd + T_bd) := by dsimp [T_bd, A_bd]; positivity
      calc _ ≤ |1 / h| * (A_bd + A_bd + (T_bd + T_bd)) := htot
        _ ≤ 1 * (A_bd + A_bd + (T_bd + T_bd)) := mul_le_mul_of_nonneg_right h1h hnn
        _ ≤ C_new := by dsimp [C_new]; linarith [le_max_right C_ψB (2 * A_bd + 2 * T_bd)]

/-- Uniform `H^m` elliptic bootstrap bounds for `MV1FieldHyp` on every `ball 0 R`. -/
theorem mv1_L2_bounds {l u C_ψ C_m : ℝ} (hl : 0 < l) (_hlu : l ≤ u) (hCψ : 0 < C_ψ) (hCm : 0 < C_m) :
    ∀ (m : ℕ) (R ρ : ℝ), 0 < R → R < ρ →
      ∃ C : ℝ, 0 < C ∧ ∀ {W : Field} {b h : ℝ}, MV1FieldHyp l u C_ψ C_m ρ W b h →
        ∀ p q : ℕ, p + q ≤ m →
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q (fun z => (W.1 z).re)) ≤ C ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q (fun z => (W.1 z).im)) ≤ C ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q (fun z => B W z - 1)) ≤ C ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q W.2.1) ≤ C ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q W.2.2) ≤ C := by
  have ha_of_B := @mv1_ha_of_B
  have hC1_sup := @mv1_hC1_sup l u C_ψ C_m hCψ hCm
  obtain ⟨K_c, hKc, hcacc⟩ := exists_cacc_constants
  have hstep_psi := @mv1_hstep_psi l u C_ψ C_m K_c hl hKc hcacc
  have hstep_B := @mv1_hstep_B l u C_ψ C_m
  -- Helper 5: Sobolev `L² → L^∞` dropping 2 orders.
  have hsob_drop : ∀ {r₁ r₂ C : ℝ} (hlt : r₁ < r₂) (hC : 0 ≤ C) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
      {p q : ℕ},
      l2Norm (Metric.ball (0 : ℂ) r₂) (iterD p q f) ≤ C →
      l2Norm (Metric.ball (0 : ℂ) r₂) (iterD (p + 1) q f) ≤ C →
      l2Norm (Metric.ball (0 : ℂ) r₂) (iterD p (q + 1) f) ≤ C →
      l2Norm (Metric.ball (0 : ℂ) r₂) (iterD (p + 1) (q + 1) f) ≤ C →
      ∀ z ∈ Metric.ball (0 : ℂ) r₁, |iterD p q f z| ≤ (2 / (r₂ - r₁) + 4 + (r₂ - r₁)) * C := by
    intro r₁ r₂ C hlt _ f hf p q h0 hx hy hxy z hz
    have hs := abs_le_of_disc_sobolev hlt (contDiff_iterD p q hf) z hz
    have hdy_eq : dy (iterD p q f) = iterD p (q + 1) f := iterD_dy_comm p q hf
    have hdxy_eq : dx (dy (iterD p q f)) = iterD (p + 1) (q + 1) f := by rw [hdy_eq]; rfl
    rw [show dx (iterD p q f) = iterD (p + 1) q f from rfl, hdy_eq,
        show dx (iterD p (q + 1) f) = iterD (p + 1) (q + 1) f from rfl] at hs
    have hd : 0 < r₂ - r₁ := sub_pos.mpr hlt
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hd]
  -- Induction on `m`!
  have hbase1 : ∀ (R ρ : ℝ), 0 < R → R < ρ →
      ∃ C : ℝ, 0 < C ∧ ∀ {W : Field} {b h : ℝ}, MV1FieldHyp l u C_ψ C_m ρ W b h →
        ∀ p q : ℕ, p + q ≤ 1 →
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q (fun z => (W.1 z).re)) ≤ C ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q (fun z => (W.1 z).im)) ≤ C ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q (fun z => B W z - 1)) ≤ C ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q W.2.1) ≤ C ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD p q W.2.2) ≤ C := by
    intro R ρ hR hlt
    obtain ⟨S, hS_pos, hS⟩ := hC1_sup R hR
    refine ⟨S * Real.sqrt (Real.pi * R ^ 2) + 1, by positivity, fun {W b h} H p q hpq => ?_⟩
    have HR := H.mono hlt.le
    have hbd : ∀ g : ℂ → ℝ, ContDiff ℝ sm g → (∀ z ∈ Metric.ball (0 : ℂ) R, |g z| ≤ S) →
        l2Norm (Metric.ball (0 : ℂ) R) g ≤ S * Real.sqrt (Real.pi * R ^ 2) + 1 := fun g hg hgb =>
      (l2Norm_le_of_sup hR hS_pos.le (cont_of_sm hg) hgb).trans (by linarith)
    exact ⟨hbd _ (contDiff_iterD p q (Complex.reCLM.contDiff.comp H.ok.1)) (fun z hz => (hS HR p q hpq z hz).1),
           hbd _ (contDiff_iterD p q (Complex.imCLM.contDiff.comp H.ok.1)) (fun z hz => (hS HR p q hpq z hz).2.1),
           hbd _ (contDiff_iterD p q ((contDiff_B H.ok).sub contDiff_const)) (fun z hz => (hS HR p q hpq z hz).2.2.1),
           hbd _ (contDiff_iterD p q H.ok.2.1) (fun z hz => (hS HR p q hpq z hz).2.2.2.1),
           hbd _ (contDiff_iterD p q H.ok.2.2) (fun z hz => (hS HR p q hpq z hz).2.2.2.2)⟩
  intro m
  induction m with
  | zero =>
    intro R ρ hR hlt
    obtain ⟨C, hC, hb⟩ := hbase1 R ρ hR hlt
    exact ⟨C, hC, fun H p q hpq => hb H p q (by omega)⟩
  | succ m ih =>
    intro R ρ hR hlt
    by_cases hm0 : m = 0
    · subst hm0; exact hbase1 R ρ hR hlt
    · -- `m ≥ 1`: boost from `m` to `m + 1`!
      set r_mid := (R + ρ) / 2
      set r_mid2 := (R + r_mid) / 2
      have hR_m2 : R < r_mid2 := by dsimp [r_mid2, r_mid]; linarith
      have hm2_m : r_mid2 < r_mid := by dsimp [r_mid2, r_mid]; linarith
      have hm_ρ : r_mid < ρ := by dsimp [r_mid]; linarith
      have hr_mid : 0 < r_mid := lt_trans hR (lt_trans hR_m2 hm2_m)
      have hr_mid2 : 0 < r_mid2 := lt_trans hR hR_m2
      obtain ⟨C_m', hCm'_pos, hL2_m⟩ := ih r_mid ρ hr_mid hm_ρ
      -- `L^∞` bound of order `s := max 1 (m - 2)` on `ball 0 r_mid`.
      set s := max 1 (m - 2)
      obtain ⟨S_m, hSm_pos, hSup_m⟩ : ∃ S_m : ℝ, 0 < S_m ∧
          ∀ {W : Field} {b h : ℝ}, MV1FieldHyp l u C_ψ C_m ρ W b h →
          ∀ p q, p + q ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) r_mid,
            |iterD p q (fun w => (W.1 w).re) z| ≤ S_m ∧
            |iterD p q (fun w => (W.1 w).im) z| ≤ S_m ∧
            |iterD p q (fun w => B W w - 1) z| ≤ S_m ∧
            |iterD p q W.2.1 z| ≤ S_m ∧
            |iterD p q W.2.2 z| ≤ S_m := by
        by_cases hle2 : m ≤ 2
        · have hs1 : s = 1 := by dsimp [s]; omega
          rw [hs1]; obtain ⟨S, hS, hSbd⟩ := hC1_sup r_mid hr_mid
          exact ⟨S, hS, fun H => hSbd (H.mono hm_ρ.le)⟩
        · set r_mid3 := (r_mid + ρ) / 2
          have hm_m3 : r_mid < r_mid3 := by dsimp [r_mid3]; linarith
          have hm3_ρ : r_mid3 < ρ := by dsimp [r_mid3]; linarith
          obtain ⟨C3, hC3, hL2_3⟩ := ih r_mid3 ρ (lt_trans hr_mid hm_m3) hm3_ρ
          set S3 := (2 / (r_mid3 - r_mid) + 4 + (r_mid3 - r_mid)) * C3 + 1
          refine ⟨S3, by dsimp [S3]; have := sub_pos.mpr hm_m3; positivity, fun {W b h} H p q hpq z hz => ?_⟩
          have hs_eq : s = m - 2 := by dsimp [s]; omega
          have hbd_f : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
              (∀ i j, i + j ≤ m → l2Norm (Metric.ball (0 : ℂ) r_mid3) (iterD i j g) ≤ C3) →
              |iterD p q g z| ≤ S3 := fun g hg hgl =>
            (hsob_drop hm_m3 hC3.le hg (hgl p q (by omega)) (hgl (p + 1) q (by omega))
              (hgl p (q + 1) (by omega)) (hgl (p + 1) (q + 1) (by omega)) z hz).trans
              (by dsimp [S3]; linarith)
          exact ⟨hbd_f _ (Complex.reCLM.contDiff.comp H.ok.1) (fun i j h => (hL2_3 H i j h).1),
                 hbd_f _ (Complex.imCLM.contDiff.comp H.ok.1) (fun i j h => (hL2_3 H i j h).2.1),
                 hbd_f _ ((contDiff_B H.ok).sub contDiff_const) (fun i j h => (hL2_3 H i j h).2.2.1),
                 hbd_f _ H.ok.2.1 (fun i j h => (hL2_3 H i j h).2.2.2.1),
                 hbd_f _ H.ok.2.2 (fun i j h => (hL2_3 H i j h).2.2.2.2)⟩
      -- Step 1: boost `ψ` to order `m + 1` on `ball 0 r_mid2`.
      obtain ⟨C_ψ1, hCψ1_pos, hψ_boost⟩ := hstep_psi (m - 1) hr_mid2 hm2_m hCm'_pos hSm_pos
        (s := s) (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega)
      -- `L^∞` bound on `ψ` of order `s_ψ := max 1 (m - 1)` on `ball 0 R`.
      set s_ψ := max 1 (m - 1)
      set S_ψ1 := max S_m ((2 / (r_mid2 - R) + 4 + (r_mid2 - R)) * C_ψ1) + 1
      -- Step 2: boost `B - 1` to order `m + 1` on `ball 0 R`.
      set C_ψB := max C_ψ1 C_m'
      obtain ⟨C_B1, hCB1_pos, hB_boost⟩ := hstep_B m hR (C_ψB := C_ψB) (S_ψ := S_ψ1) (S_a := S_m)
        (by dsimp [C_ψB]; positivity) (by dsimp [S_ψ1]; have := sub_pos.mpr hR_m2; positivity) hSm_pos
        (s_ψ := s_ψ) (s_a := s) (by dsimp [s_ψ]; omega) (by dsimp [s_ψ]; omega)
        (by dsimp [s_ψ, s]; omega) (by dsimp [s_ψ]; omega)
      set C_a1 := (R + (m + 1 : ℕ)) * (C_B1 + Real.sqrt (Real.pi * R ^ 2))
      set C_tot := max (max C_ψ1 C_B1) C_a1 + 1
      refine ⟨C_tot, by dsimp [C_tot]; positivity, fun {W b h} H p q hpq => ?_⟩
      have hψ_m2 : ∀ i j, i + j ≤ m + 1 →
          l2Norm (Metric.ball (0 : ℂ) r_mid2) (iterD i j (fun z => (W.1 z).re)) ≤ C_ψ1 ∧
          l2Norm (Metric.ball (0 : ℂ) r_mid2) (iterD i j (fun z => (W.1 z).im)) ≤ C_ψ1 := fun i j hij =>
        hψ_boost (H.mono hm_ρ.le) (fun i j h => hL2_m H i j (by omega)) (hSup_m H) i j (by omega)
      have hur : ContDiff ℝ sm (fun z => (W.1 z).re) := Complex.reCLM.contDiff.comp H.ok.1
      have hui : ContDiff ℝ sm (fun z => (W.1 z).im) := Complex.imCLM.contDiff.comp H.ok.1
      have hψ_R : ∀ i j, i + j ≤ m + 1 →
          l2Norm (Metric.ball (0 : ℂ) R) (iterD i j (fun z => (W.1 z).re)) ≤ C_ψB ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD i j (fun z => (W.1 z).im)) ≤ C_ψB := fun i j hij =>
        ⟨(l2Norm_ball_mono hR_m2.le (contDiff_iterD i j hur)).trans ((hψ_m2 i j hij).1.trans (le_max_left _ _)),
         (l2Norm_ball_mono hR_m2.le (contDiff_iterD i j hui)).trans ((hψ_m2 i j hij).2.trans (le_max_left _ _))⟩
      have haB_R : ∀ i j, i + j ≤ m →
          l2Norm (Metric.ball (0 : ℂ) R) (iterD i j (fun z => B W z - 1)) ≤ C_ψB ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD i j W.2.1) ≤ C_ψB ∧
          l2Norm (Metric.ball (0 : ℂ) R) (iterD i j W.2.2) ≤ C_ψB := fun i j hij =>
        ⟨(l2Norm_ball_mono (lt_trans hR_m2 hm2_m).le (contDiff_iterD i j ((contDiff_B H.ok).sub contDiff_const))).trans
          ((hL2_m H i j hij).2.2.1.trans (le_max_right _ _)),
         (l2Norm_ball_mono (lt_trans hR_m2 hm2_m).le (contDiff_iterD i j H.ok.2.1)).trans
          ((hL2_m H i j hij).2.2.2.1.trans (le_max_right _ _)),
         (l2Norm_ball_mono (lt_trans hR_m2 hm2_m).le (contDiff_iterD i j H.ok.2.2)).trans
          ((hL2_m H i j hij).2.2.2.2.trans (le_max_right _ _))⟩
      have hψS_R : ∀ i j, i + j ≤ s_ψ → ∀ z ∈ Metric.ball (0 : ℂ) R,
          |iterD i j (fun w => (W.1 w).re) z| ≤ S_ψ1 ∧
          |iterD i j (fun w => (W.1 w).im) z| ≤ S_ψ1 := fun i j hij z hz => by
        by_cases hle1 : m ≤ 2
        · have hs1 : s_ψ = 1 := by dsimp [s_ψ]; omega
          have hs_eq : s = 1 := by dsimp [s]; omega
          have hmem := hSup_m H i j (by omega) z (Metric.ball_subset_ball (lt_trans hR_m2 hm2_m).le hz)
          exact ⟨hmem.1.trans (by dsimp [S_ψ1]; linarith [le_max_left S_m ((2 / (r_mid2 - R) + 4 + (r_mid2 - R)) * C_ψ1)]),
                 hmem.2.1.trans (by dsimp [S_ψ1]; linarith [le_max_left S_m ((2 / (r_mid2 - R) + 4 + (r_mid2 - R)) * C_ψ1)])⟩
        · have hle_m : i + j + 2 ≤ m + 1 := by dsimp [s_ψ] at hij; omega
          exact ⟨(hsob_drop hR_m2 hCψ1_pos.le hur (hψ_m2 i j (by omega)).1 (hψ_m2 (i + 1) j (by omega)).1
                    (hψ_m2 i (j + 1) (by omega)).1 (hψ_m2 (i + 1) (j + 1) (by omega)).1 z hz).trans
                  (by dsimp [S_ψ1]; linarith [le_max_right S_m ((2 / (r_mid2 - R) + 4 + (r_mid2 - R)) * C_ψ1)]),
                 (hsob_drop hR_m2 hCψ1_pos.le hui (hψ_m2 i j (by omega)).2 (hψ_m2 (i + 1) j (by omega)).2
                    (hψ_m2 i (j + 1) (by omega)).2 (hψ_m2 (i + 1) (j + 1) (by omega)).2 z hz).trans
                  (by dsimp [S_ψ1]; linarith [le_max_right S_m ((2 / (r_mid2 - R) + 4 + (r_mid2 - R)) * C_ψ1)])⟩
      have haS_R : ∀ i j, i + j ≤ s → ∀ z ∈ Metric.ball (0 : ℂ) R,
          |iterD i j W.2.1 z| ≤ S_m ∧ |iterD i j W.2.2 z| ≤ S_m := fun i j hij z hz => by
        have hm := hSup_m H i j hij z (Metric.ball_subset_ball (lt_trans hR_m2 hm2_m).le hz)
        exact ⟨hm.2.2.2.1, hm.2.2.2.2⟩
      have hB_all : ∀ i j, i + j ≤ m + 1 →
          l2Norm (Metric.ball (0 : ℂ) R) (iterD i j (fun z => B W z - 1)) ≤ C_B1 :=
        hB_boost (H.mono (lt_trans (lt_trans hR_m2 hm2_m) hm_ρ).le) hψ_R haB_R hψS_R haS_R
      have ha_all := ha_of_B (m := m + 1) hR hCB1_pos H.ok H.ha1 H.ha2 hB_all p q hpq
      exact ⟨(l2Norm_ball_mono hR_m2.le (contDiff_iterD p q hur)).trans
              ((hψ_m2 p q hpq).1.trans (by dsimp [C_tot]; linarith [le_max_left C_ψ1 C_B1, le_max_left (max C_ψ1 C_B1) C_a1])),
             (l2Norm_ball_mono hR_m2.le (contDiff_iterD p q hui)).trans
              ((hψ_m2 p q hpq).2.trans (by dsimp [C_tot]; linarith [le_max_left C_ψ1 C_B1, le_max_left (max C_ψ1 C_B1) C_a1])),
             (hB_all p q hpq).trans
              (by dsimp [C_tot]; linarith [le_max_right C_ψ1 C_B1, le_max_left (max C_ψ1 C_B1) C_a1]),
             ha_all.1.trans (by dsimp [C_tot]; linarith [le_max_right (max C_ψ1 C_B1) C_a1]),
             ha_all.2.trans (by dsimp [C_tot]; linarith [le_max_right (max C_ψ1 C_B1) C_a1])⟩


end GeoMV1
