import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreen
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenBase

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

private lemma measEmb_sub_left (z : ℂ) : MeasurableEmbedding (fun u : ℂ => z - u) := by
  have heq : (fun u : ℂ => z - u) = (Homeomorph.neg ℂ).trans (Homeomorph.addLeft z) := by
    funext u; simp [sub_eq_add_neg]
  rw [heq]
  exact ((Homeomorph.neg ℂ).trans (Homeomorph.addLeft z)).measurableEmbedding

private lemma tendsto_add_ofReal (z : ℂ) : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
  simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z

private lemma tendsto_add_mul_I (z : ℂ) : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
  simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z

private lemma dx_const_mul' (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    dx (fun ζ => c * f ζ) z = c * dx f z := by
  unfold dx; exact deriv_const_mul_field c

private lemma dy_const_mul' (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    dy (fun ζ => c * f ζ) z = c * dy f z := by
  unfold dy; exact deriv_const_mul_field c

private lemma dx_congr_nhds {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dx f z = dx g z := by
  have ht : (fun t : ℝ => f (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => g (z + (t : ℂ)) :=
    (tendsto_add_ofReal z).eventually h
  exact ht.deriv_eq

private lemma dy_congr_nhds {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dy f z = dy g z := by
  have ht : (fun t : ℝ => f (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0]
      fun t : ℝ => g (z + Complex.I * (t : ℂ)) := (tendsto_add_mul_I z).eventually h
  exact ht.deriv_eq

private noncomputable def mkGrad (a b : ℝ) : ℂ →L[ℝ] ℝ :=
  a • Complex.reCLM + b • Complex.imCLM

private lemma mkGrad_apply (a b : ℝ) (v : ℂ) : mkGrad a b v = a * v.re + b * v.im := by
  simp [mkGrad, smul_eq_mul]

private lemma mkGrad_norm_le (a b : ℝ) : ‖mkGrad a b‖ ≤ |a| + |b| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [mkGrad_apply, Real.norm_eq_abs]
    calc |a * v.re + b * v.im| ≤ |a * v.re| + |b * v.im| := abs_add_le _ _
      _ = |a| * |v.re| + |b| * |v.im| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * ‖v‖ + |b| * ‖v‖ := add_le_add
            (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (abs_nonneg b))
      _ = (|a| + |b|) * ‖v‖ := by ring

private lemma hasFDerivAt_div_real {f g : ℂ → ℝ} {f' g' : ℂ →L[ℝ] ℝ} {ζ : ℂ}
    (hf : HasFDerivAt f f' ζ) (hg : HasFDerivAt g g' ζ) (hg0 : g ζ ≠ 0) :
    HasFDerivAt (fun ξ => f ξ / g ξ)
      ((g ζ)⁻¹ • f' - (f ζ / (g ζ) ^ 2) • g') ζ := by
  have hinv : HasFDerivAt (fun ξ => (g ξ)⁻¹) (-(g ζ ^ 2)⁻¹ • g') ζ :=
    ((hasFDerivAt_inv hg0).comp ζ hg).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hm : HasFDerivAt (fun ξ => f ξ * (g ξ)⁻¹)
      ((g ζ)⁻¹ • f' - (f ζ / (g ζ) ^ 2) • g') ζ :=
    (hf.mul hinv).congr_fderiv (by
      ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hg0]; ring)
  exact hm.congr_of_eventuallyEq (Eventually.of_forall fun ξ => div_eq_mul_inv (f ξ) (g ξ))

private lemma hasFDerivAt_param_scalar {z₀ : ℂ} {rb : ℝ} {F : ℂ → ℂ → ℝ} {q : ℂ → ℝ} {T : Set ℂ}
    {a b : ℂ × ℂ → ℝ}
    (hTm : MeasurableSet T) (hTsub : T ⊆ unitDisk)
    (hqc : ContinuousOn q (closure unitDisk))
    (hFc : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (closedBall z₀ rb ×ˢ closure T))
    (ha : ContinuousOn a (closedBall z₀ rb ×ˢ closure T))
    (hb : ContinuousOn b (closedBall z₀ rb ×ˢ closure T))
    (hFd : ∀ z ∈ ball z₀ rb, ∀ w ∈ T,
      HasFDerivAt (fun ζ => F ζ w) (mkGrad (a (z, w)) (b (z, w))) z)
    {z : ℂ} (hz : z ∈ ball z₀ rb) :
    HasFDerivAt (fun ζ => ∫ w in T, F ζ w * q w)
      (mkGrad (∫ w in T, a (z, w) * q w) (∫ w in T, b (z, w) * q w)) z := by
  have hcompT : IsCompact (closure T) :=
    unitDisk_isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hTsub)
  have hcompP : IsCompact (closedBall z₀ rb ×ˢ closure T) := (isCompact_closedBall z₀ rb).prod hcompT
  have hfinT : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (hTsub.trans subset_closure))
          unitDisk_isCompact_closure.measure_lt_top⟩
  obtain ⟨Mq0, hMq0⟩ := hcompT.exists_bound_of_continuousOn (hqc.mono (closure_mono hTsub))
  obtain ⟨MF0, hMF0⟩ := hcompP.exists_bound_of_continuousOn hFc
  obtain ⟨Ma0, hMa0⟩ := hcompP.exists_bound_of_continuousOn ha
  obtain ⟨Mb0, hMb0⟩ := hcompP.exists_bound_of_continuousOn hb
  set Mq := max 0 Mq0; set MF := max 0 MF0; set Ma := max 0 Ma0; set Mb := max 0 Mb0
  have hMq_le : ∀ w ∈ T, |q w| ≤ Mq := fun w hw =>
    (by simpa [Real.norm_eq_abs] using hMq0 w (subset_closure hw) : |q w| ≤ Mq0).trans (le_max_right _ _)
  have ha_le : ∀ ζ ∈ ball z₀ rb, ∀ w ∈ T, |a (ζ, w)| ≤ Ma := fun ζ hζ w hw =>
    (by simpa [Real.norm_eq_abs] using
      hMa0 (ζ, w) ⟨ball_subset_closedBall hζ, subset_closure hw⟩ : |a (ζ, w)| ≤ Ma0).trans (le_max_right _ _)
  have hb_le : ∀ ζ ∈ ball z₀ rb, ∀ w ∈ T, |b (ζ, w)| ≤ Mb := fun ζ hζ w hw =>
    (by simpa [Real.norm_eq_abs] using
      hMb0 (ζ, w) ⟨ball_subset_closedBall hζ, subset_closure hw⟩ : |b (ζ, w)| ≤ Mb0).trans (le_max_right _ _)
  have hF_aesm : ∀ ζ ∈ ball z₀ rb, AEStronglyMeasurable (fun w => F ζ w) (volume.restrict T) :=
    fun ζ hζ =>
      ((hFc.comp (continuousOn_const.prodMk continuousOn_id)
        (fun w hw => ⟨ball_subset_closedBall hζ, hw⟩)).mono subset_closure).aestronglyMeasurable hTm
  have ha_aesm : AEStronglyMeasurable (fun w => a (z, w)) (volume.restrict T) :=
    ((ha.comp (continuousOn_const.prodMk continuousOn_id)
      (fun w hw => ⟨ball_subset_closedBall hz, hw⟩)).mono subset_closure).aestronglyMeasurable hTm
  have hb_aesm : AEStronglyMeasurable (fun w => b (z, w)) (volume.restrict T) :=
    ((hb.comp (continuousOn_const.prodMk continuousOn_id)
      (fun w hw => ⟨ball_subset_closedBall hz, hw⟩)).mono subset_closure).aestronglyMeasurable hTm
  have hq_aesm : AEStronglyMeasurable q (volume.restrict T) :=
    (hqc.mono (hTsub.trans subset_closure)).aestronglyMeasurable hTm
  have hMq0_nn : 0 ≤ Mq := le_max_left _ _
  have hMF0_nn : 0 ≤ MF := le_max_left _ _
  have hMa0_nn : 0 ≤ Ma := le_max_left _ _
  have hMb0_nn : 0 ≤ Mb := le_max_left _ _
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z₀ rb) (isOpen_ball.mem_nhds hz)
    (F := fun ζ w => F ζ w * q w)
    (F' := fun ζ w => mkGrad (a (ζ, w) * q w) (b (ζ, w) * q w))
    (bound := fun _ => Mq * (Ma + Mb))
    (by filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ; exact (hF_aesm ζ hζ).mul hq_aesm)
    (by exact (integrable_const (MF * Mq)).mono' ((hF_aesm z hz).mul hq_aesm)
          (by filter_upwards [ae_restrict_mem hTm] with w hw
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul
                ((by simpa [Real.norm_eq_abs] using
                  hMF0 (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩ : |F z w| ≤ MF0).trans (le_max_right _ _))
                (hMq_le w hw) (abs_nonneg _) hMF0_nn))
    (((ha_aesm.mul hq_aesm).smul_const Complex.reCLM).add ((hb_aesm.mul hq_aesm).smul_const Complex.imCLM))
    (by filter_upwards [ae_restrict_mem hTm] with w hw ζ hζ
        refine (mkGrad_norm_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc |a (ζ, w)| * |q w| + |b (ζ, w)| * |q w|
            ≤ Ma * Mq + Mb * Mq := add_le_add
                (mul_le_mul (ha_le ζ hζ w hw) (hMq_le w hw) (abs_nonneg _) hMa0_nn)
                (mul_le_mul (hb_le ζ hζ w hw) (hMq_le w hw) (abs_nonneg _) hMb0_nn)
          _ = Mq * (Ma + Mb) := by ring)
    (integrable_const _)
    (by filter_upwards [ae_restrict_mem hTm] with w hw ζ hζ
        exact ((hFd ζ hζ w hw).mul_const (q w)).congr_fderiv (by ext v; simp [mkGrad_apply, smul_eq_mul]; ring))
  have hi_a : IntegrableOn (fun w => a (z, w) * q w) T volume :=
    (integrable_const (Ma * Mq)).mono' (ha_aesm.mul hq_aesm)
      (by filter_upwards [ae_restrict_mem hTm] with w hw
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (ha_le z hz w hw) (hMq_le w hw) (abs_nonneg _) hMa0_nn)
  have hi_b : IntegrableOn (fun w => b (z, w) * q w) T volume :=
    (integrable_const (Mb * Mq)).mono' (hb_aesm.mul hq_aesm)
      (by filter_upwards [ae_restrict_mem hTm] with w hw
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb_le z hz w hw) (hMq_le w hw) (abs_nonneg _) hMb0_nn)
  have hi_g : IntegrableOn (fun w => mkGrad (a (z, w) * q w) (b (z, w) * q w)) T volume :=
    (hi_a.smul_const Complex.reCLM).add (hi_b.smul_const Complex.imCLM)
  refine hres.congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.integral_apply hi_g v, mkGrad_apply]
  simp_rw [mkGrad_apply]
  rw [integral_add (hi_a.mul_const v.re) (hi_b.mul_const v.im), integral_mul_const, integral_mul_const]

private lemma continuousOn_param_scalar {z₀ : ℂ} {rb : ℝ} {F : ℂ → ℂ → ℝ} {q : ℂ → ℝ} {T : Set ℂ}
    (hTm : MeasurableSet T) (hTsub : T ⊆ unitDisk)
    (hqc : ContinuousOn q (closure unitDisk))
    (hFc : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (closedBall z₀ rb ×ˢ closure T)) :
    ContinuousOn (fun z => ∫ w in T, F z w * q w) (ball z₀ rb) := by
  have hcompT : IsCompact (closure T) :=
    unitDisk_isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hTsub)
  have hcompP : IsCompact (closedBall z₀ rb ×ˢ closure T) := (isCompact_closedBall z₀ rb).prod hcompT
  have hfinT : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (hTsub.trans subset_closure))
          unitDisk_isCompact_closure.measure_lt_top⟩
  obtain ⟨Mq0, hMq0⟩ := hcompT.exists_bound_of_continuousOn (hqc.mono (closure_mono hTsub))
  obtain ⟨MF0, hMF0⟩ := hcompP.exists_bound_of_continuousOn hFc
  set Mq := max 0 Mq0; set MF := max 0 MF0
  have hq_aesm : AEStronglyMeasurable q (volume.restrict T) :=
    (hqc.mono (hTsub.trans subset_closure)).aestronglyMeasurable hTm
  intro z hz
  refine (continuousAt_of_dominated (bound := fun _ => MF * Mq) ?_ ?_ (integrable_const _) ?_).continuousWithinAt
  · filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    exact (((hFc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun w hw => ⟨ball_subset_closedBall hζ, hw⟩)).mono subset_closure).aestronglyMeasurable hTm).mul hq_aesm
  · filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    filter_upwards [ae_restrict_mem hTm] with w hw
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      ((by simpa [Real.norm_eq_abs] using
        hMF0 (ζ, w) ⟨ball_subset_closedBall hζ, subset_closure hw⟩ : |F ζ w| ≤ MF0).trans (le_max_right _ _))
      ((by simpa [Real.norm_eq_abs] using hMq0 w (subset_closure hw) : |q w| ≤ Mq0).trans (le_max_right _ _))
      (abs_nonneg _) (le_max_left _ _)
  · filter_upwards [ae_restrict_mem hTm] with w hw
    have hc_w := (hFc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun ζ hζ => ⟨hζ, subset_closure hw⟩)).continuousAt (closedBall_mem_nhds_of_mem hz)
    exact hc_w.mul continuousAt_const

private lemma param_harm_c2_pde {z₀ : ℂ} {rb : ℝ} {K : ℂ → ℂ → ℝ} {q : ℂ → ℝ} {T : Set ℂ}
    {a b c00 c01 c11 : ℂ × ℂ → ℝ}
    (hTm : MeasurableSet T) (hTsub : T ⊆ unitDisk)
    (hqc : ContinuousOn q (closure unitDisk))
    (hKc : ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (closedBall z₀ rb ×ˢ closure T))
    (ha : ContinuousOn a (closedBall z₀ rb ×ˢ closure T))
    (hb : ContinuousOn b (closedBall z₀ rb ×ˢ closure T))
    (hc00 : ContinuousOn c00 (closedBall z₀ rb ×ˢ closure T))
    (hc01 : ContinuousOn c01 (closedBall z₀ rb ×ˢ closure T))
    (hc11 : ContinuousOn c11 (closedBall z₀ rb ×ˢ closure T))
    (hKd : ∀ z ∈ ball z₀ rb, ∀ w ∈ T,
      HasFDerivAt (fun ζ => K ζ w) (mkGrad (a (z, w)) (b (z, w))) z)
    (had : ∀ z ∈ ball z₀ rb, ∀ w ∈ T,
      HasFDerivAt (fun ζ => a (ζ, w)) (mkGrad (c00 (z, w)) (c01 (z, w))) z)
    (hbd : ∀ z ∈ ball z₀ rb, ∀ w ∈ T,
      HasFDerivAt (fun ζ => b (ζ, w)) (mkGrad (c01 (z, w)) (c11 (z, w))) z)
    (hharm : ∀ z ∈ ball z₀ rb, ∀ w ∈ T, c00 (z, w) + c11 (z, w) = 0) :
    ContDiffOn ℝ 2 (fun z => ∫ w in T, K z w * q w) (ball z₀ rb) ∧
    (∀ z ∈ ball z₀ rb, dx (fun ζ => ∫ w in T, K ζ w * q w) z = ∫ w in T, a (z, w) * q w) ∧
    (∀ z ∈ ball z₀ rb, dy (fun ζ => ∫ w in T, K ζ w * q w) z = ∫ w in T, b (z, w) * q w) ∧
    (∀ z ∈ ball z₀ rb, dx (dx (fun ζ => ∫ w in T, K ζ w * q w)) z +
      dy (dy (fun ζ => ∫ w in T, K ζ w * q w)) z = 0) := by
  set P : ℂ → ℝ := fun z => ∫ w in T, K z w * q w
  set Px : ℂ → ℝ := fun z => ∫ w in T, a (z, w) * q w
  set Py : ℂ → ℝ := fun z => ∫ w in T, b (z, w) * q w
  have hP_fd : ∀ z ∈ ball z₀ rb, HasFDerivAt P (mkGrad (Px z) (Py z)) z := fun z hz =>
    hasFDerivAt_param_scalar hTm hTsub hqc hKc ha hb hKd hz
  have hPx_fd : ∀ z ∈ ball z₀ rb,
      HasFDerivAt Px (mkGrad (∫ w in T, c00 (z, w) * q w) (∫ w in T, c01 (z, w) * q w)) z := fun z hz =>
    hasFDerivAt_param_scalar hTm hTsub hqc ha hc00 hc01 had hz
  have hPy_fd : ∀ z ∈ ball z₀ rb,
      HasFDerivAt Py (mkGrad (∫ w in T, c01 (z, w) * q w) (∫ w in T, c11 (z, w) * q w)) z := fun z hz =>
    hasFDerivAt_param_scalar hTm hTsub hqc hb hc01 hc11 hbd hz
  have hPx_cd1 : ContDiffOn ℝ 1 Px (ball z₀ rb) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun z hz => (hPx_fd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    have h0c := continuousOn_param_scalar (F := fun z w => c00 (z, w)) hTm hTsub hqc hc00
    have h1c := continuousOn_param_scalar (F := fun z w => c01 (z, w)) hTm hTsub hqc hc01
    exact ((h0c.smul continuousOn_const).add (h1c.smul continuousOn_const)).congr
      fun z hz => (hPx_fd z hz).fderiv
  have hPy_cd1 : ContDiffOn ℝ 1 Py (ball z₀ rb) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun z hz => (hPy_fd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    have h1c := continuousOn_param_scalar (F := fun z w => c01 (z, w)) hTm hTsub hqc hc01
    have h2c := continuousOn_param_scalar (F := fun z w => c11 (z, w)) hTm hTsub hqc hc11
    exact ((h1c.smul continuousOn_const).add (h2c.smul continuousOn_const)).congr
      fun z hz => (hPy_fd z hz).fderiv
  have hP_cd2 : ContDiffOn ℝ 2 P (ball z₀ rb) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun z hz => (hP_fd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hPx_cd1.smul contDiffOn_const).add (hPy_cd1.smul contDiffOn_const)).congr
      fun z hz => (hP_fd z hz).fderiv
  have hdx_P : ∀ z ∈ ball z₀ rb, dx P z = Px z := fun z hz => by
    rw [dx_eq_fderiv (hP_fd z hz).differentiableAt, (hP_fd z hz).fderiv, mkGrad_apply]; simp
  have hdy_P : ∀ z ∈ ball z₀ rb, dy P z = Py z := fun z hz => by
    rw [dy_eq_fderiv (hP_fd z hz).differentiableAt, (hP_fd z hz).fderiv, mkGrad_apply]; simp
  have hlap_P : ∀ z ∈ ball z₀ rb, dx (dx P) z + dy (dy P) z = 0 := fun z hz => by
    have hevx : dx P =ᶠ[𝓝 z] Px := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdx_P
    have hevy : dy P =ᶠ[𝓝 z] Py := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdy_P
    rw [dx_congr_nhds hevx, dy_congr_nhds hevy,
        dx_eq_fderiv (hPx_fd z hz).differentiableAt, (hPx_fd z hz).fderiv, mkGrad_apply,
        dy_eq_fderiv (hPy_fd z hz).differentiableAt, (hPy_fd z hz).fderiv, mkGrad_apply]
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    have hcompT : IsCompact (closure T) :=
      unitDisk_isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hTsub)
    have hfinT : IsFiniteMeasure (volume.restrict T) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono (hTsub.trans subset_closure))
            unitDisk_isCompact_closure.measure_lt_top⟩
    obtain ⟨Mq, hMq⟩ := hcompT.exists_bound_of_continuousOn (hqc.mono (closure_mono hTsub))
    obtain ⟨M0, hM0⟩ := hcompT.exists_bound_of_continuousOn
      (hc00.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨ball_subset_closedBall hz, hw⟩)
    obtain ⟨M2, hM2⟩ := hcompT.exists_bound_of_continuousOn
      (hc11.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨ball_subset_closedBall hz, hw⟩)
    have hq_m : AEStronglyMeasurable q (volume.restrict T) := (hqc.mono (hTsub.trans subset_closure)).aestronglyMeasurable hTm
    have hi0 : IntegrableOn (fun w => c00 (z, w) * q w) T volume :=
      (integrable_const (max 0 M0 * max 0 Mq)).mono'
        (((hc00.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨ball_subset_closedBall hz, hw⟩).mono subset_closure).aestronglyMeasurable hTm |>.mul hq_m)
        (by filter_upwards [ae_restrict_mem hTm] with w hw; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hM0 w (subset_closure hw) : |c00 (z, w)| ≤ M0).trans (le_max_right _ _))
              ((by simpa [Real.norm_eq_abs] using hMq w (subset_closure hw) : |q w| ≤ Mq).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _))
    have hi2 : IntegrableOn (fun w => c11 (z, w) * q w) T volume :=
      (integrable_const (max 0 M2 * max 0 Mq)).mono'
        (((hc11.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨ball_subset_closedBall hz, hw⟩).mono subset_closure).aestronglyMeasurable hTm |>.mul hq_m)
        (by filter_upwards [ae_restrict_mem hTm] with w hw; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hM2 w (subset_closure hw) : |c11 (z, w)| ≤ M2).trans (le_max_right _ _))
              ((by simpa [Real.norm_eq_abs] using hMq w (subset_closure hw) : |q w| ≤ Mq).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _))
    rw [← integral_add hi0 hi2]
    rw [setIntegral_congr_fun hTm fun w hw => by rw [← add_mul, hharm z hz w hw, zero_mul]]
    simp
  exact ⟨hP_cd2, hdx_P, hdy_P, hlap_P⟩

private lemma log_norm_sub_hasFDerivAt {ζ w : ℂ} (hne : ζ ≠ w) :
    HasFDerivAt (fun ξ => Real.log ‖ξ - w‖)
      (mkGrad ((ζ - w).re / ‖ζ - w‖ ^ 2) ((ζ - w).im / ‖ζ - w‖ ^ 2)) ζ := by
  have hp : 0 < ‖ζ - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hre : HasFDerivAt (fun ξ : ℂ => ξ.re - w.re) Complex.reCLM ζ :=
    Complex.reCLM.hasFDerivAt.sub_const w.re
  have him : HasFDerivAt (fun ξ : ℂ => ξ.im - w.im) Complex.imCLM ζ :=
    Complex.imCLM.hasFDerivAt.sub_const w.im
  have hsq : HasFDerivAt (fun ξ : ℂ => (ξ.re - w.re) ^ 2 + (ξ.im - w.im) ^ 2)
      ((2 * (ζ - w).re) • Complex.reCLM + (2 * (ζ - w).im) • Complex.imCLM) ζ :=
    ((hre.pow 2).add (him.pow 2)).congr_fderiv (by ext v; simp [smul_eq_mul])
  have hlog := (hsq.log (by rw [show (ζ.re - w.re) ^ 2 + (ζ.im - w.im) ^ 2 = ‖ζ - w‖ ^ 2 by rw [norm_sq_eq_re_im]; simp]; exact hp.ne')).const_mul (1 / 2 : ℝ)
  have heq : (fun ξ : ℂ => Real.log ‖ξ - w‖) = fun ξ => (1 / 2 : ℝ) * Real.log ((ξ.re - w.re) ^ 2 + (ξ.im - w.im) ^ 2) :=
    funext fun ξ => by rw [show (ξ.re - w.re) ^ 2 + (ξ.im - w.im) ^ 2 = ‖ξ - w‖ ^ 2 by rw [norm_sq_eq_re_im]; simp, Real.log_pow]; ring
  rw [heq]
  refine hlog.congr_fderiv ?_
  ext v
  rw [show (ζ.re - w.re) ^ 2 + (ζ.im - w.im) ^ 2 = ‖ζ - w‖ ^ 2 by rw [norm_sq_eq_re_im]; simp]
  simp [mkGrad_apply, smul_eq_mul]; field_simp [hp.ne']

private lemma log_norm_sub_grad_hasFDerivAt {ζ w : ℂ} (hne : ζ ≠ w) :
    HasFDerivAt (fun ξ => (ξ - w).re / ‖ξ - w‖ ^ 2)
      (mkGrad ((‖ζ - w‖ ^ 2 - 2 * (ζ - w).re ^ 2) / ‖ζ - w‖ ^ 4)
        ((-2 * (ζ - w).re * (ζ - w).im) / ‖ζ - w‖ ^ 4)) ζ ∧
    HasFDerivAt (fun ξ => (ξ - w).im / ‖ξ - w‖ ^ 2)
      (mkGrad ((-2 * (ζ - w).re * (ζ - w).im) / ‖ζ - w‖ ^ 4)
        ((‖ζ - w‖ ^ 2 - 2 * (ζ - w).im ^ 2) / ‖ζ - w‖ ^ 4)) ζ := by
  have hp : 0 < ‖ζ - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hre : HasFDerivAt (fun ξ : ℂ => (ξ - w).re) Complex.reCLM ζ :=
    (Complex.reCLM.hasFDerivAt.sub_const w.re).congr_of_eventuallyEq (Eventually.of_forall fun ξ => by simp)
  have him : HasFDerivAt (fun ξ : ℂ => (ξ - w).im) Complex.imCLM ζ :=
    (Complex.imCLM.hasFDerivAt.sub_const w.im).congr_of_eventuallyEq (Eventually.of_forall fun ξ => by simp)
  have hsq : HasFDerivAt (fun ξ : ℂ => ‖ξ - w‖ ^ 2)
      ((2 * (ζ - w).re) • Complex.reCLM + (2 * (ζ - w).im) • Complex.imCLM) ζ :=
    (((hre.pow 2).add (him.pow 2)).congr_fderiv (by ext v; simp [smul_eq_mul])).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ => show ‖ξ - w‖ ^ 2 = (ξ - w).re ^ 2 + (ξ - w).im ^ 2 from norm_sq_eq_re_im (ξ - w))
  refine ⟨(hasFDerivAt_div_real hre hsq hp.ne').congr_fderiv ?_,
          (hasFDerivAt_div_real him hsq hp.ne').congr_fderiv ?_⟩
  · ext v; simp [mkGrad_apply, smul_eq_mul]; field_simp [hp.ne']; ring
  · ext v; simp [mkGrad_apply, smul_eq_mul]; field_simp [hp.ne']; ring

private lemma mobius_log_ev_eq {ζ w : ℂ} (hw0 : w ≠ 0) (hm : 1 - starRingEnd ℂ w * ζ ≠ 0) :
    (fun ξ : ℂ => Real.log ‖1 - starRingEnd ℂ w * ξ‖) =ᶠ[𝓝 ζ]
      fun ξ => Real.log ‖w‖ + Real.log ‖ξ - (1 / starRingEnd ℂ w)‖ := by
  have hcw : starRingEnd ℂ w ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hw0
  set w' : ℂ := 1 / starRingEnd ℂ w
  have hne : ζ ≠ w' := fun h => hm (by rw [h]; unfold w'; field_simp [hcw]; ring)
  filter_upwards [isOpen_ne.mem_nhds hne] with ξ hξ
  rw [show 1 - starRingEnd ℂ w * ξ = (-starRingEnd ℂ w) * (ξ - w') by
        unfold w'; field_simp [hcw]; ring,
      norm_mul, norm_neg, Complex.norm_conj,
      Real.log_mul (norm_pos_iff.2 hw0).ne' (norm_pos_iff.2 (sub_ne_zero.2 hξ)).ne']

private lemma mobius_log_hasFDerivAt {ζ w : ℂ} (hm : 1 - starRingEnd ℂ w * ζ ≠ 0) :
    HasFDerivAt (fun ξ => Real.log ‖1 - starRingEnd ℂ w * ξ‖)
      (mkGrad (-((1 - starRingEnd ℂ w * ζ) * w).re / ‖1 - starRingEnd ℂ w * ζ‖ ^ 2)
        (((1 - starRingEnd ℂ w * ζ) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * ζ‖ ^ 2)) ζ := by
  by_cases hw0 : w = 0
  · subst hw0
    exact (hasFDerivAt_const (0 : ℝ) ζ).congr_fderiv (by ext v; simp [mkGrad_apply])
      |>.congr_of_eventuallyEq (Eventually.of_forall fun ξ => by simp)
  have hcw : starRingEnd ℂ w ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hw0
  set w' : ℂ := 1 / starRingEnd ℂ w
  have hne : ζ ≠ w' := fun h => hm (by rw [h]; unfold w'; field_simp [hcw]; ring)
  have h1 := ((hasFDerivAt_const (Real.log ‖w‖) ζ).add (log_norm_sub_hasFDerivAt hne)).congr_of_eventuallyEq
    (mobius_log_ev_eq hw0 hm)
  refine h1.congr_fderiv ?_
  have hfac : 1 - starRingEnd ℂ w * ζ = (-starRingEnd ℂ w) * (ζ - w') := by unfold w'; field_simp [hcw]; ring
  have hnorm : ‖1 - starRingEnd ℂ w * ζ‖ ^ 2 = ‖w‖ ^ 2 * ‖ζ - w'‖ ^ 2 := by
    rw [hfac, norm_mul, norm_neg, Complex.norm_conj, mul_pow]
  have hnw : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 hw0)).ne'
  have hnd : ‖ζ - w'‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))).ne'
  have hprod : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hnum1 : -((1 - starRingEnd ℂ w * ζ) * w).re = ‖w‖ ^ 2 * (ζ - w').re := by
    rw [hfac, show (-starRingEnd ℂ w * (ζ - w')) * w = -((starRingEnd ℂ w * w) * (ζ - w')) by ring,
        hprod, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hnum2 : ((1 - starRingEnd ℂ w * ζ) * (Complex.I * w)).re = ‖w‖ ^ 2 * (ζ - w').im := by
    rw [hfac, show (-starRingEnd ℂ w * (ζ - w')) * (Complex.I * w) =
          -(Complex.I * ((starRingEnd ℂ w * w) * (ζ - w'))) by ring,
        hprod, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  ext v; simp only [zero_add, mkGrad_apply]; rw [hnum1, hnum2, hnorm]; field_simp [hnw, hnd]

private lemma mobius_log_grad_hasFDerivAt {ζ w : ℂ} (hm : 1 - starRingEnd ℂ w * ζ ≠ 0) :
    let u := fun ξ : ℂ => 1 - starRingEnd ℂ w * ξ
    let a := fun ξ : ℂ => -((u ξ) * w).re / ‖u ξ‖ ^ 2
    let b := fun ξ : ℂ => ((u ξ) * (Complex.I * w)).re / ‖u ξ‖ ^ 2
    let c00 := (‖u ζ‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) - 2 * ((u ζ) * w).re ^ 2) / ‖u ζ‖ ^ 4
    let c01 := (2 * ((u ζ) * w).re * ((u ζ) * (Complex.I * w)).re) / ‖u ζ‖ ^ 4
    let c11 := (‖u ζ‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) - 2 * ((u ζ) * (Complex.I * w)).re ^ 2) / ‖u ζ‖ ^ 4
    HasFDerivAt a (mkGrad c00 c01) ζ ∧ HasFDerivAt b (mkGrad c01 c11) ζ := by
  intro u a b c00 c01 c11
  have hp : 0 < ‖u ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hm)
  have hu_fd : ∀ c : ℂ, HasFDerivAt (fun ξ : ℂ => u ξ * c)
      (ContinuousLinearMap.mul ℝ ℂ (-(starRingEnd ℂ w * c))) ζ := fun c => by
    have h1 : HasFDerivAt (fun ξ : ℂ => c - (starRingEnd ℂ w * c) * ξ)
        ((0 : ℂ →L[ℝ] ℂ) - ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ w * c)) ζ :=
      (hasFDerivAt_const c ζ).sub (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ w * c)).hasFDerivAt
    exact (h1.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq (Eventually.of_forall fun ξ => by dsimp only [u]; ring)
  have hw_re_fd : HasFDerivAt (fun ξ : ℂ => ((u ξ) * w).re)
      (mkGrad (-(w.re ^ 2 + w.im ^ 2)) 0) ζ := by
    refine (Complex.reCLM.hasFDerivAt.comp ζ (hu_fd w)).congr_fderiv ?_
    ext v; simp [mkGrad_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hw_im_fd : HasFDerivAt (fun ξ : ℂ => ((u ξ) * (Complex.I * w)).re)
      (mkGrad 0 (w.re ^ 2 + w.im ^ 2)) ζ := by
    refine (Complex.reCLM.hasFDerivAt.comp ζ (hu_fd (Complex.I * w))).congr_fderiv ?_
    ext v; simp [mkGrad_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hsq_fd : HasFDerivAt (fun ξ : ℂ => ‖u ξ‖ ^ 2)
      (mkGrad (-2 * ((u ζ) * w).re) (2 * ((u ζ) * (Complex.I * w)).re)) ζ := by
    have hur : HasFDerivAt (fun ξ : ℂ => (u ξ).re) (mkGrad (-w.re) (-w.im)) ζ := by
      have h1 : HasFDerivAt u (ContinuousLinearMap.mul ℝ ℂ (-starRingEnd ℂ w)) ζ := by
        simpa using (hu_fd 1).congr_fderiv (by ext v; simp)
      refine (Complex.reCLM.hasFDerivAt.comp ζ h1).congr_fderiv ?_
      ext v; simp [mkGrad_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hui : HasFDerivAt (fun ξ : ℂ => (u ξ).im) (mkGrad w.im (-w.re)) ζ := by
      have h1 : HasFDerivAt u (ContinuousLinearMap.mul ℝ ℂ (-starRingEnd ℂ w)) ζ := by
        simpa using (hu_fd 1).congr_fderiv (by ext v; simp)
      refine (Complex.imCLM.hasFDerivAt.comp ζ h1).congr_fderiv ?_
      ext v; simp [mkGrad_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    refine (((hur.pow 2).add (hui.pow 2)).congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ => show ‖u ξ‖ ^ 2 = (u ξ).re ^ 2 + (u ξ).im ^ 2 from norm_sq_eq_re_im (u ξ))
    ext v; simp [mkGrad_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul]; ring
  refine ⟨(hasFDerivAt_div_real hw_re_fd.neg hsq_fd hp.ne').congr_fderiv ?_,
          (hasFDerivAt_div_real hw_im_fd hsq_fd hp.ne').congr_fderiv ?_⟩
  · ext v; simp only [c00, c01, mkGrad_apply, sub_apply, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul]
    field_simp [hp.ne']; ring
  · ext v; simp only [c01, c11, mkGrad_apply, sub_apply, smul_apply, smul_eq_mul]
    field_simp [hp.ne']; ring

private lemma greenPsi_split_loc {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z₀ : ℂ) :
    let r₀ := (1 - ‖z₀‖) / 4
    let η : ℂ → ℝ := bumpC2 z₀ r₀
    let g : ℂ → ℝ := fun w => η w * f w
    ∀ z ∈ unitDisk,
      greenPsi f z =
        (1 / (2 * Real.pi)) * (∫ w in unitDisk, Real.log ‖z - w‖ * g w) +
        (1 / (2 * Real.pi)) * (∫ w in unitDisk, Real.log ‖z - w‖ * ((1 - η w) * f w)) +
        -(1 / (2 * Real.pi)) * (∫ w in unitDisk, Real.log ‖1 - starRingEnd ℂ w * z‖ * f w) := by
  intro r₀ η g z hz
  have hη_c2 : ContDiff ℝ 2 η := bumpC2_contDiff z₀ r₀
  have hz1 : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
  have hfin : IsFiniteMeasure (volume.restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) unitDisk_isCompact_closure.measure_lt_top⟩
  have hlog_sub_int : IntegrableOn (fun w => Real.log ‖z - w‖) unitDisk volume := by
    have hsub : unitDisk ⊆ ball z 2 := fun w hw => by
      rw [mem_ball, dist_eq_norm]
      have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
      calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
        _ < 2 := by linarith
    refine ((integrable_const (Real.log 2)).add
      (((integral_inv_norm_ball z (by norm_num : (0 : ℝ) ≤ 2)).1.mono_set hsub).const_mul 2)).mono'
      (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable ?_
    have hne : ∀ᵐ w ∂(volume.restrict unitDisk), w ≠ z := by
      refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
    filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet, hne] with w hw hne'
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    have hd : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
    have h2 : ‖w - z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, norm_sub_rev z w]
    dsimp only [Pi.add_apply]
    by_cases h1 : ‖w - z‖ ≤ 1
    · linarith [abs_log_le_two_inv hd h1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · push Not at h1
      rw [abs_of_nonneg (Real.log_nonneg h1.le)]
      linarith [Real.log_le_log hd h2, inv_nonneg.2 hd.le]
  obtain ⟨Mf0, hMf0⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
  set Mf := max 0 Mf0
  have hMf : ∀ w ∈ closure unitDisk, |f w| ≤ Mf := fun w hw =>
    (by simpa [Real.norm_eq_abs] using hMf0 w hw : |f w| ≤ Mf0).trans (le_max_right _ _)
  obtain ⟨Mη0, hMη0⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hη_c2.continuous.continuousOn
  set Mη := max 0 Mη0
  have hMη : ∀ w ∈ closure unitDisk, |η w| ≤ Mη := fun w hw =>
    (by simpa [Real.norm_eq_abs] using hMη0 w hw : |η w| ≤ Mη0).trans (le_max_right _ _)
  have hi_g : IntegrableOn (fun w => Real.log ‖z - w‖ * g w) unitDisk volume :=
    (hlog_sub_int.norm.mul_const (Mη * Mf)).mono'
      (hlog_sub_int.aestronglyMeasurable.mul (hη_c2.continuous.mul hf.continuous).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with w hw
          rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_mul]; exact mul_le_mul (hMη w (subset_closure hw)) (hMf w (subset_closure hw))
            (abs_nonneg _) (le_max_left _ _))
  have hi_rest : IntegrableOn (fun w => Real.log ‖z - w‖ * ((1 - η w) * f w)) unitDisk volume :=
    (hlog_sub_int.norm.mul_const ((1 + Mη) * Mf)).mono'
      (hlog_sub_int.aestronglyMeasurable.mul
        ((continuous_const.sub hη_c2.continuous).mul hf.continuous).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with w hw
          rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_mul]; refine mul_le_mul ?_ (hMf w (subset_closure hw)) (abs_nonneg _) (by positivity)
          have h1 : |1 - η w| ≤ |1| + |η w| := abs_sub (1 : ℝ) (η w)
          rw [abs_one] at h1; linarith [hMη w (subset_closure hw)])
  have hi_mob : IntegrableOn (fun w => Real.log ‖1 - starRingEnd ℂ w * z‖ * f w) unitDisk volume := by
    have hcont_m : ContinuousOn (fun w => Real.log ‖1 - starRingEnd ℂ w * z‖ * f w)
        (closure unitDisk) := fun w hw => by
      have hw1 : ‖w‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hw
      have hmul : ‖w‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg w, norm_nonneg z]
      have hpos : 0 < ‖1 - starRingEnd ℂ w * z‖ := by
        have := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * z)
        simp only [norm_one, norm_mul, Complex.norm_conj] at this; linarith
      exact (((continuousAt_const.sub (Complex.continuous_conj.continuousAt.mul
        continuousAt_const)).norm.log hpos.ne').mul hf.continuous.continuousAt).continuousWithinAt
    exact (hcont_m.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
  unfold greenPsi greenKernel
  rw [show (fun w => (Real.log ‖z - w‖ - Real.log ‖1 - starRingEnd ℂ w * z‖) * f w) =
      fun w => (Real.log ‖z - w‖ * g w + Real.log ‖z - w‖ * ((1 - η w) * f w)) -
        Real.log ‖1 - starRingEnd ℂ w * z‖ * f w from funext fun w => by dsimp only [g]; ring,
      integral_sub (f := fun w => Real.log ‖z - w‖ * g w + Real.log ‖z - w‖ * ((1 - η w) * f w))
        (g := fun w => Real.log ‖1 - starRingEnd ℂ w * z‖ * f w) (hi_g.add hi_rest) hi_mob,
      integral_add (f := fun w => Real.log ‖z - w‖ * g w)
        (g := fun w => Real.log ‖z - w‖ * ((1 - η w) * f w)) hi_g hi_rest]
  ring

private lemma log_sub_far_coeff_cont {z₀ : ℂ} {r₀ rb : ℝ} (_hr₀ : 0 < r₀) (hrb : 0 < rb) (hrel : 2 * rb = r₀) :
    let T : Set ℂ := unitDisk \ ball z₀ r₀
    let S := closedBall z₀ rb ×ˢ closure T
    ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) S ∧
    ContinuousOn (fun p : ℂ × ℂ => (p.1 - p.2).re / ‖p.1 - p.2‖ ^ 2) S ∧
    ContinuousOn (fun p : ℂ × ℂ => (p.1 - p.2).im / ‖p.1 - p.2‖ ^ 2) S ∧
    ContinuousOn (fun p : ℂ × ℂ => (‖p.1 - p.2‖ ^ 2 - 2 * (p.1 - p.2).re ^ 2) / ‖p.1 - p.2‖ ^ 4) S ∧
    ContinuousOn (fun p : ℂ × ℂ => (-2 * (p.1 - p.2).re * (p.1 - p.2).im) / ‖p.1 - p.2‖ ^ 4) S ∧
    ContinuousOn (fun p : ℂ × ℂ => (‖p.1 - p.2‖ ^ 2 - 2 * (p.1 - p.2).im ^ 2) / ‖p.1 - p.2‖ ^ 4) S := by
  intro T S
  have hsep : ∀ p ∈ S, rb ≤ ‖p.1 - p.2‖ := fun p hp => by
    have h1 : ‖p.1 - z₀‖ ≤ rb := by simpa [mem_closedBall, dist_eq_norm] using hp.1
    have h2 : r₀ ≤ ‖p.2 - z₀‖ := by
      have hc : closure T ⊆ (ball z₀ r₀)ᶜ :=
        isClosed_compl_iff.2 isOpen_ball |>.closure_subset_iff.2 fun w hw => hw.2
      simpa [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hc hp.2
    have ht := norm_sub_norm_le (p.2 - z₀) (p.1 - z₀)
    rw [show (p.2 - z₀) - (p.1 - z₀) = p.2 - p.1 by ring, norm_sub_rev p.2 p.1] at ht; linarith
  have hpos : ∀ p ∈ S, 0 < ‖p.1 - p.2‖ := fun p hp => lt_of_lt_of_le hrb (hsep p hp)
  have hnd : Continuous (fun p : ℂ × ℂ => ‖p.1 - p.2‖) := (continuous_fst.sub continuous_snd).norm
  have hre : Continuous (fun p : ℂ × ℂ => (p.1 - p.2).re) := Complex.continuous_re.comp (continuous_fst.sub continuous_snd)
  have him : Continuous (fun p : ℂ × ℂ => (p.1 - p.2).im) := Complex.continuous_im.comp (continuous_fst.sub continuous_snd)
  have hn2 : Continuous (fun p : ℂ × ℂ => ‖p.1 - p.2‖ ^ 2) := hnd.pow 2
  have hn4 : Continuous (fun p : ℂ × ℂ => ‖p.1 - p.2‖ ^ 4) := hnd.pow 4
  exact ⟨fun p hp => (hnd.continuousAt.log (hpos p hp).ne').continuousWithinAt,
         fun p hp => (hre.continuousAt.div hn2.continuousAt (pow_pos (hpos p hp) 2).ne').continuousWithinAt,
         fun p hp => (him.continuousAt.div hn2.continuousAt (pow_pos (hpos p hp) 2).ne').continuousWithinAt,
         fun p hp => ((hn2.sub (continuous_const.mul (hre.pow 2))).continuousAt.div hn4.continuousAt (pow_pos (hpos p hp) 4).ne').continuousWithinAt,
         fun p hp => (((continuous_const.mul hre).mul him).continuousAt.div hn4.continuousAt (pow_pos (hpos p hp) 4).ne').continuousWithinAt,
         fun p hp => ((hn2.sub (continuous_const.mul (him.pow 2))).continuousAt.div hn4.continuousAt (pow_pos (hpos p hp) 4).ne').continuousWithinAt⟩

private lemma log_sub_far_harm {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {z₀ : ℂ} {r₀ rb : ℝ}
    (hr₀ : 0 < r₀) (hrb : 0 < rb) (hrel : 2 * rb = r₀) :
    let η : ℂ → ℝ := bumpC2 z₀ r₀
    let F : ℂ → ℝ := fun z => (1 / (2 * Real.pi)) * ∫ w in unitDisk, Real.log ‖z - w‖ * ((1 - η w) * f w)
    ContDiffOn ℝ 2 F (ball z₀ rb) ∧
    (∀ z ∈ ball z₀ rb, dx F z =
      (1 / (2 * Real.pi)) * ∫ w in unitDisk, ((z - w).re / ‖z - w‖ ^ 2) * ((1 - η w) * f w)) ∧
    (∀ z ∈ ball z₀ rb, dy F z =
      (1 / (2 * Real.pi)) * ∫ w in unitDisk, ((z - w).im / ‖z - w‖ ^ 2) * ((1 - η w) * f w)) ∧
    (∀ z ∈ ball z₀ rb, dx (dx F) z + dy (dy F) z = 0) := by
  intro η F
  have hη_c2 : ContDiff ℝ 2 η := bumpC2_contDiff z₀ r₀
  set T : Set ℂ := unitDisk \ ball z₀ r₀
  have hT_eq : ∀ {k : ℂ → ℂ → ℝ} (z : ℂ),
      ∫ w in unitDisk, k z w * ((1 - η w) * f w) = ∫ w in T, k z w * ((1 - η w) * f w) := fun {k} z => by
    rw [← integral_indicator unitDisk_isOpen.measurableSet,
        ← integral_indicator (unitDisk_isOpen.measurableSet.diff measurableSet_ball)]
    congr 1; funext w
    by_cases hw : w ∈ unitDisk
    · by_cases hb : w ∈ ball z₀ r₀
      · have h1 : η w = 1 :=
          bumpC2_eq_one hr₀ (by simpa [mem_ball, dist_eq_norm] using hb : ‖w - z₀‖ < r₀).le
        rw [indicator_of_mem hw, indicator_of_notMem (show w ∉ T from fun h => h.2 hb), h1]; simp
      · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ T from ⟨hw, hb⟩)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ T from fun h => hw h.1)]
  have hne_p : ∀ p ∈ closedBall z₀ rb ×ˢ closure T, p.1 ≠ p.2 := fun p hp h => by
    have h1 : ‖p.1 - z₀‖ ≤ rb := by simpa [mem_closedBall, dist_eq_norm] using hp.1
    have h2 : r₀ ≤ ‖p.2 - z₀‖ := by
      have hc : closure T ⊆ (ball z₀ r₀)ᶜ :=
        isClosed_compl_iff.2 isOpen_ball |>.closure_subset_iff.2 fun w hw => hw.2
      simpa [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hc hp.2
    rw [h] at h1; linarith
  obtain ⟨hcK, hca, hcb, hc00, hc01, hc11⟩ := log_sub_far_coeff_cont hr₀ hrb hrel
  have hqc : ContinuousOn (fun w => (1 - η w) * f w) (closure unitDisk) :=
    (continuousOn_const.sub hη_c2.continuous.continuousOn).mul hf.continuous.continuousOn
  have hres := param_harm_c2_pde
    (unitDisk_isOpen.measurableSet.diff measurableSet_ball) sdiff_subset hqc
    hcK hca hcb hc00 hc01 hc11
    (fun z hz w hw => log_norm_sub_hasFDerivAt (hne_p (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩))
    (fun z hz w hw => (log_norm_sub_grad_hasFDerivAt (hne_p (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩)).1)
    (fun z hz w hw => (log_norm_sub_grad_hasFDerivAt (hne_p (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩)).2)
    (fun z hz w hw => by
      have hne := hne_p (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩
      have h4 : ‖z - w‖ ^ 4 ≠ 0 := (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 4).ne'
      have hns := norm_sq_eq_re_im (z - w)
      dsimp only
      rw [← add_div, div_eq_zero_iff]
      left; linarith [hns])
  set P : ℂ → ℝ := fun z => ∫ w in T, Real.log ‖z - w‖ * ((1 - η w) * f w)
  have hFeq : F = fun z => (1 / (2 * Real.pi)) * P z :=
    funext fun z => by dsimp only [F, P]; rw [hT_eq (k := fun ζ w => Real.log ‖ζ - w‖) z]
  refine ⟨by rw [hFeq]; exact contDiffOn_const.mul hres.1, ?_, ?_, ?_⟩
  · intro z hz; rw [hFeq, dx_const_mul', hres.2.1 z hz, hT_eq (k := fun ζ w => (ζ - w).re / ‖ζ - w‖ ^ 2) z]
  · intro z hz; rw [hFeq, dy_const_mul', hres.2.2.1 z hz, hT_eq (k := fun ζ w => (ζ - w).im / ‖ζ - w‖ ^ 2) z]
  · intro z hz; rw [hFeq,
      show dx (fun ζ => (1 / (2 * Real.pi)) * P ζ) = fun ζ => (1 / (2 * Real.pi)) * dx P ζ from
        funext fun ζ => dx_const_mul' _ _ _,
      show dy (fun ζ => (1 / (2 * Real.pi)) * P ζ) = fun ζ => (1 / (2 * Real.pi)) * dy P ζ from
        funext fun ζ => dy_const_mul' _ _ _,
      dx_const_mul', dy_const_mul', ← mul_add, hres.2.2.2 z hz, mul_zero]

private lemma mobius_coeff_cont {z₀ : ℂ} {rb : ℝ} (hrb : 0 < rb) (hsep : ‖z₀‖ + 2 * rb ≤ 1) :
    let S := closedBall z₀ rb ×ˢ closure unitDisk
    let u := fun p : ℂ × ℂ => 1 - starRingEnd ℂ p.2 * p.1
    ContinuousOn (fun p : ℂ × ℂ => Real.log ‖u p‖) S ∧
    ContinuousOn (fun p : ℂ × ℂ => -((u p) * p.2).re / ‖u p‖ ^ 2) S ∧
    ContinuousOn (fun p : ℂ × ℂ => ((u p) * (Complex.I * p.2)).re / ‖u p‖ ^ 2) S ∧
    ContinuousOn (fun p : ℂ × ℂ => (‖u p‖ ^ 2 * (p.2.re ^ 2 + p.2.im ^ 2) - 2 * ((u p) * p.2).re ^ 2) / ‖u p‖ ^ 4) S ∧
    ContinuousOn (fun p : ℂ × ℂ => (2 * ((u p) * p.2).re * ((u p) * (Complex.I * p.2)).re) / ‖u p‖ ^ 4) S ∧
    ContinuousOn (fun p : ℂ × ℂ => (‖u p‖ ^ 2 * (p.2.re ^ 2 + p.2.im ^ 2) - 2 * ((u p) * (Complex.I * p.2)).re ^ 2) / ‖u p‖ ^ 4) S := by
  intro S u
  have hpos : ∀ p ∈ S, 0 < ‖u p‖ := fun p hp => by
    have h1 : ‖p.1 - z₀‖ ≤ rb := by simpa [mem_closedBall, dist_eq_norm] using hp.1
    have h1' : ‖p.1‖ ≤ ‖z₀‖ + rb := by
      calc ‖p.1‖ ≤ ‖z₀‖ + ‖p.1 - z₀‖ := by simpa using norm_add_le z₀ (p.1 - z₀)
        _ ≤ ‖z₀‖ + rb := by linarith
    have h2 : ‖p.2‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hp.2
    have ht := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ p.2 * p.1)
    simp only [norm_one, norm_mul, Complex.norm_conj] at ht
    dsimp only [u]; nlinarith [norm_nonneg p.2, norm_nonneg z₀]
  have hu_c : Continuous u := continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)
  have hw2_c : Continuous (fun p : ℂ × ℂ => p.2.re ^ 2 + p.2.im ^ 2) :=
    ((Complex.continuous_re.comp continuous_snd).pow 2).add ((Complex.continuous_im.comp continuous_snd).pow 2)
  have h1_c : Continuous (fun p : ℂ × ℂ => ((u p) * p.2).re) := Complex.continuous_re.comp (hu_c.mul continuous_snd)
  have h2_c : Continuous (fun p : ℂ × ℂ => ((u p) * (Complex.I * p.2)).re) :=
    Complex.continuous_re.comp (hu_c.mul (continuous_const.mul continuous_snd))
  have hn2 : Continuous (fun p : ℂ × ℂ => ‖u p‖ ^ 2) := hu_c.norm.pow 2
  have hn4 : Continuous (fun p : ℂ × ℂ => ‖u p‖ ^ 4) := hu_c.norm.pow 4
  exact ⟨fun p hp => (hu_c.norm.continuousAt.log (hpos p hp).ne').continuousWithinAt,
         fun p hp => (h1_c.neg.continuousAt.div hn2.continuousAt (pow_pos (hpos p hp) 2).ne').continuousWithinAt,
         fun p hp => (h2_c.continuousAt.div hn2.continuousAt (pow_pos (hpos p hp) 2).ne').continuousWithinAt,
         fun p hp => (((hn2.mul hw2_c).sub (continuous_const.mul (h1_c.pow 2))).continuousAt.div hn4.continuousAt (pow_pos (hpos p hp) 4).ne').continuousWithinAt,
         fun p hp => (((continuous_const.mul h1_c).mul h2_c).continuousAt.div hn4.continuousAt (pow_pos (hpos p hp) 4).ne').continuousWithinAt,
         fun p hp => (((hn2.mul hw2_c).sub (continuous_const.mul (h2_c.pow 2))).continuousAt.div hn4.continuousAt (pow_pos (hpos p hp) 4).ne').continuousWithinAt⟩

private lemma mobius_harm {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {z₀ : ℂ} {rb : ℝ}
    (hrb : 0 < rb) (hsep : ‖z₀‖ + 2 * rb ≤ 1) :
    let H : ℂ → ℝ := fun z =>
      -(1 / (2 * Real.pi)) * ∫ w in unitDisk, Real.log ‖1 - starRingEnd ℂ w * z‖ * f w
    ContDiffOn ℝ 2 H (ball z₀ rb) ∧
    (∀ z ∈ ball z₀ rb, dx H z =
      (1 / (2 * Real.pi)) * ∫ w in unitDisk,
        (((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w) ∧
    (∀ z ∈ ball z₀ rb, dy H z =
      -(1 / (2 * Real.pi)) * ∫ w in unitDisk,
        (((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w) ∧
    (∀ z ∈ ball z₀ rb, dx (dx H) z + dy (dy H) z = 0) := by
  intro H
  have hm_ne : ∀ p ∈ closedBall z₀ rb ×ˢ closure unitDisk, 1 - starRingEnd ℂ p.2 * p.1 ≠ 0 :=
    fun p hp => by
      have h1 : ‖p.1 - z₀‖ ≤ rb := by simpa [mem_closedBall, dist_eq_norm] using hp.1
      have h1' : ‖p.1‖ ≤ ‖z₀‖ + rb := by
        calc ‖p.1‖ ≤ ‖z₀‖ + ‖p.1 - z₀‖ := by simpa using norm_add_le z₀ (p.1 - z₀)
          _ ≤ ‖z₀‖ + rb := by linarith
      have h2 : ‖p.2‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hp.2
      have ht := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ p.2 * p.1)
      simp only [norm_one, norm_mul, Complex.norm_conj] at ht
      exact norm_pos_iff.1 (by nlinarith [norm_nonneg p.2, norm_nonneg z₀])
  obtain ⟨hcK, hca, hcb, hc00, hc01, hc11⟩ := mobius_coeff_cont hrb hsep
  have hres := param_harm_c2_pde
    unitDisk_isOpen.measurableSet subset_rfl hf.continuous.continuousOn
    hcK hca hcb hc00 hc01 hc11
    (fun z hz w hw => mobius_log_hasFDerivAt (hm_ne (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩))
    (fun z hz w hw => (mobius_log_grad_hasFDerivAt (hm_ne (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩)).1)
    (fun z hz w hw => (mobius_log_grad_hasFDerivAt (hm_ne (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩)).2)
    (fun z hz w hw => by
      have hm := hm_ne (z, w) ⟨ball_subset_closedBall hz, subset_closure hw⟩
      have h4 : ‖1 - starRingEnd ℂ w * z‖ ^ 4 ≠ 0 := (pow_pos (norm_pos_iff.2 hm) 4).ne'
      have hsq : ((1 - starRingEnd ℂ w * z) * w).re ^ 2 +
          ((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re ^ 2 =
          ‖1 - starRingEnd ℂ w * z‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) := by
        rw [← norm_sq_eq_re_im w, ← mul_pow, ← norm_mul, norm_sq_eq_re_im,
            show (1 - starRingEnd ℂ w * z) * (Complex.I * w) =
              Complex.I * ((1 - starRingEnd ℂ w * z) * w) by ring]
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]; ring
      dsimp only
      rw [← add_div, div_eq_zero_iff]
      left; linarith [hsq])
  set P : ℂ → ℝ := fun z => ∫ w in unitDisk, Real.log ‖1 - starRingEnd ℂ w * z‖ * f w
  have hHeq : H = fun z => -(1 / (2 * Real.pi)) * P z := rfl
  refine ⟨contDiffOn_const.mul hres.1, ?_, ?_, ?_⟩
  · intro z hz; rw [hHeq, dx_const_mul', hres.2.1 z hz,
      show -(1 / (2 * Real.pi)) * ∫ w in unitDisk,
            (-((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w =
          (1 / (2 * Real.pi)) * ∫ w in unitDisk,
            -((-((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w) from by
        rw [integral_neg]; ring]
    congr 1; refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun w _ => by ring
  · intro z hz; rw [hHeq, dy_const_mul', hres.2.2.1 z hz]
  · intro z hz; rw [hHeq,
      show dx (fun ζ => -(1 / (2 * Real.pi)) * P ζ) = fun ζ => -(1 / (2 * Real.pi)) * dx P ζ from
        funext fun ζ => dx_const_mul' _ _ _,
      show dy (fun ζ => -(1 / (2 * Real.pi)) * P ζ) = fun ζ => -(1 / (2 * Real.pi)) * dy P ζ from
        funext fun ζ => dy_const_mul' _ _ _,
      dx_const_mul', dy_const_mul', ← mul_add, hres.2.2.2 z hz, mul_zero]

private lemma integrableOn_grad_sub {q : ℂ → ℝ} (hqc : Continuous q) {z : ℂ} (hzD : z ∈ unitDisk) :
    IntegrableOn (fun w => ((z - w).re / ‖z - w‖ ^ 2) * q w) unitDisk volume ∧
    IntegrableOn (fun w => ((z - w).im / ‖z - w‖ ^ 2) * q w) unitDisk volume := by
  obtain ⟨Mq, hMq⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hqc.continuousOn
  have hz1 : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hzD
  have hsubD : unitDisk ⊆ ball z 2 := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
      _ < 2 := by linarith
  have hne : ∀ᵐ w ∂(volume.restrict unitDisk), w ≠ z := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
  have hdom : IntegrableOn (fun w => ‖w - z‖⁻¹ * Mq) unitDisk volume :=
    ((integral_inv_norm_ball z (by norm_num : (0 : ℝ) ≤ 2)).1.mono_set hsubD).mul_const Mq
  refine ⟨hdom.mono'
    (((Complex.continuous_re.comp (continuous_const.sub continuous_id)).measurable.div
      ((continuous_const.sub continuous_id).norm.pow 2).measurable).aestronglyMeasurable.mul
      hqc.aestronglyMeasurable) ?_,
    hdom.mono'
    (((Complex.continuous_im.comp (continuous_const.sub continuous_id)).measurable.div
      ((continuous_const.sub continuous_id).norm.pow 2).measurable).aestronglyMeasurable.mul
      hqc.aestronglyMeasurable) ?_⟩
  · filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet, hne] with w hw hne'
    have hd : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos (by rwa [norm_sub_rev] : 0 < ‖z - w‖)),
        norm_sub_rev z w]
    refine mul_le_mul ?_ (by simpa [Real.norm_eq_abs] using hMq w (subset_closure hw)) (abs_nonneg _) (by positivity)
    calc |(z - w).re| / ‖w - z‖ ^ 2 ≤ ‖z - w‖ / ‖w - z‖ ^ 2 := by gcongr; exact Complex.abs_re_le_norm _
      _ = ‖w - z‖⁻¹ := by rw [norm_sub_rev]; field_simp [hd.ne']
  · filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet, hne] with w hw hne'
    have hd : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos (by rwa [norm_sub_rev] : 0 < ‖z - w‖)),
        norm_sub_rev z w]
    refine mul_le_mul ?_ (by simpa [Real.norm_eq_abs] using hMq w (subset_closure hw)) (abs_nonneg _) (by positivity)
    calc |(z - w).im| / ‖w - z‖ ^ 2 ≤ ‖z - w‖ / ‖w - z‖ ^ 2 := by gcongr; exact Complex.abs_im_le_norm _
      _ = ‖w - z‖⁻¹ := by rw [norm_sub_rev]; field_simp [hd.ne']

private lemma greenPsi_local_c2_pde {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) {z₀ : ℂ} (hz₀ : z₀ ∈ unitDisk) :
    ∃ rb > 0, ball z₀ rb ⊆ unitDisk ∧
    ContDiffOn ℝ 2 (greenPsi f) (ball z₀ rb) ∧
    (∀ z ∈ ball z₀ rb, dx (greenPsi f) z = greenAy f z) ∧
    (∀ z ∈ ball z₀ rb, dy (greenPsi f) z = -greenAx f z) ∧
    (∀ z ∈ ball z₀ rb, dx (dx (greenPsi f)) z + dy (dy (greenPsi f)) z = f z) := by
  have hz0n : ‖z₀‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz₀
  set r₀ := (1 - ‖z₀‖) / 4
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
  set rb := r₀ / 2
  have hrb : 0 < rb := by dsimp only [rb]; linarith
  have hball_sub : ball z₀ (2 * r₀) ⊆ unitDisk := fun w hw => by
    rw [unitDisk, mem_ball_zero_iff]
    have : ‖w - z₀‖ < 2 * r₀ := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
      _ < 1 := by dsimp only [r₀] at *; linarith
  have hball_r : ball z₀ r₀ ⊆ unitDisk := (ball_subset_ball (by linarith)).trans hball_sub
  have hsub_rb : ball z₀ rb ⊆ ball z₀ r₀ := ball_subset_ball (by dsimp only [rb]; linarith)
  set η : ℂ → ℝ := bumpC2 z₀ r₀
  have hη_c2 : ContDiff ℝ 2 η := bumpC2_contDiff z₀ r₀
  set g : ℂ → ℝ := fun w => η w * f w
  have hg_c2 : ContDiff ℝ 2 g := hη_c2.mul hf
  set N_sh : ℂ → ℝ := fun z => (1 / (2 * Real.pi)) * ∫ w in unitDisk, Real.log ‖z - w‖ * g w
  set F : ℂ → ℝ := fun z => (1 / (2 * Real.pi)) * ∫ w in unitDisk, Real.log ‖z - w‖ * ((1 - η w) * f w)
  set H : ℂ → ℝ := fun z =>
    -(1 / (2 * Real.pi)) * ∫ w in unitDisk, Real.log ‖1 - starRingEnd ℂ w * z‖ * f w
  have hsplit_ψ : ∀ z ∈ unitDisk, greenPsi f z = N_sh z + F z + H z := greenPsi_split_loc hf z₀
  set gt : ℂ → ℝ := fun v => g (z₀ + v)
  have hgt_c2 : ContDiff ℝ 2 gt := hg_c2.comp (contDiff_const.add contDiff_id)
  have hgt_supp : ∀ v : ℂ, 2 * r₀ ≤ ‖v‖ → gt v = 0 := fun v hv => by
    dsimp only [gt, g, η]
    rw [bumpC2_eq_zero hr₀ (by simpa [add_sub_cancel_left] using hv : 2 * r₀ ≤ ‖z₀ + v - z₀‖), zero_mul]
  have ⟨hN_c2, hN_dx, hN_dy, hN_lap⟩ :=
    newtonian_ball_c2_and_pde (by positivity : 0 < 2 * r₀) hgt_c2 hgt_supp
  set Nt : ℂ → ℝ := fun ζ =>
    (1 / (2 * Real.pi)) * ∫ u in ball (0 : ℂ) (2 * (2 * r₀)), Real.log ‖u‖ * gt (ζ - u)
  have hsupp_eq : ∀ {z : ℂ}, z ∈ ball z₀ r₀ → ∀ {k : ℂ → ℝ},
      ∫ u in ball (0 : ℂ) (4 * r₀), k u * gt (z - z₀ - u) =
      ∫ w in unitDisk, k (z - w) * g w := fun {z} hz {k} => by
    have hmp : MeasurePreserving (fun u : ℂ => z - u) volume volume :=
      (measurePreserving_add_left volume z).comp (Measure.measurePreserving_neg volume)
    have hpre : (fun u : ℂ => z - u) ⁻¹' ball z (4 * r₀) = ball (0 : ℂ) (4 * r₀) := by
      ext u; simp [mem_ball, dist_eq_norm]
    have hcov := hmp.setIntegral_preimage_emb (measEmb_sub_left z)
      (fun w => k (z - w) * g w) (ball z (4 * r₀))
    rw [hpre] at hcov
    rw [show ∫ u in ball (0 : ℂ) (4 * r₀), k u * gt (z - z₀ - u) =
          ∫ w in ball z (4 * r₀), k (z - w) * g w from by
        rw [← hcov]; refine setIntegral_congr_fun measurableSet_ball fun u _ => by
          dsimp only [gt]; rw [sub_sub_cancel, show z₀ + (z - z₀ - u) = z - u by ring]]
    rw [← integral_indicator measurableSet_ball, ← integral_indicator unitDisk_isOpen.measurableSet]
    congr 1; funext w
    by_cases hw2 : w ∈ ball z₀ (2 * r₀)
    · have hwd : w ∈ ball z (4 * r₀) := by
        rw [mem_ball, dist_eq_norm]
        have h1 : ‖w - z₀‖ < 2 * r₀ := by simpa [mem_ball, dist_eq_norm] using hw2
        have h2 : ‖z - z₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hz
        calc ‖w - z‖ = ‖(w - z₀) - (z - z₀)‖ := by ring_nf
          _ ≤ ‖w - z₀‖ + ‖z - z₀‖ := norm_sub_le _ _
          _ < 4 * r₀ := by linarith
      rw [indicator_of_mem hwd, indicator_of_mem (hball_sub hw2)]
    · have hg0 : g w = 0 := by
        have : 2 * r₀ ≤ ‖w - z₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hw2
        dsimp only [g, η]; rw [bumpC2_eq_zero hr₀ this, zero_mul]
      by_cases h1 : w ∈ ball z (4 * r₀) <;> by_cases h2 : w ∈ unitDisk <;>
        simp only [indicator_of_mem, indicator_of_notMem, h1, h2, not_false_eq_true, hg0, mul_zero]
  have hNsh_eq : ∀ z ∈ ball z₀ r₀, N_sh z = Nt (z - z₀) := fun z hz => by
    dsimp only [N_sh, Nt]; congr 1
    rw [show 2 * (2 * r₀) = 4 * r₀ by ring]
    exact (hsupp_eq hz (k := fun u => Real.log ‖u‖)).symm
  have hNsh_c2 : ContDiffOn ℝ 2 N_sh (ball z₀ rb) :=
    (hN_c2.comp (contDiff_id.sub contDiff_const).contDiffOn (fun z hz => by
      rw [mem_ball_zero_iff]
      have : ‖z - z₀‖ < rb := by simpa [mem_ball, dist_eq_norm] using hz
      change ‖z - z₀‖ < 2 * r₀; dsimp only [rb] at *; linarith)).congr (fun z hz => hNsh_eq z (hsub_rb hz))
  have ⟨hF_c2, hF_dx, hF_dy, hF_lap⟩ := log_sub_far_harm hf (z₀ := z₀) hr₀ hrb (by dsimp only [rb]; ring)
  have ⟨hH_c2, hH_dx, hH_dy, hH_lap⟩ := mobius_harm hf (z₀ := z₀) hrb (by dsimp only [rb, r₀]; linarith)
  have hsum_c2 : ContDiffOn ℝ 2 (greenPsi f) (ball z₀ rb) :=
    ((hNsh_c2.add hF_c2).add hH_c2).congr fun z hz => hsplit_ψ z (hball_r (hsub_rb hz))
  refine ⟨rb, hrb, hsub_rb.trans hball_r, hsum_c2, ?_, ?_, ?_⟩
  · intro z hz
    have hzD : z ∈ unitDisk := hball_r (hsub_rb hz)
    have hev : greenPsi f =ᶠ[𝓝 z] fun ζ => N_sh ζ + F ζ + H ζ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun ζ hζ => hsplit_ψ ζ (hball_r (hsub_rb hζ))
    have hdN := (hNsh_c2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have hdF := (hF_c2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have hdH := (hH_c2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have h1 : dx (greenPsi f) z = dx N_sh z + dx F z + dx H z := by
      rw [dx_congr_nhds hev]
      exact (dx_add (f := fun ζ => N_sh ζ + F ζ) (g := H) (hdN.add hdF) hdH).trans
        (by rw [dx_add (f := N_sh) (g := F) hdN hdF])
    have hdxN_sh : dx N_sh z =
        (1 / (2 * Real.pi)) * ∫ w in unitDisk, ((z - w).re / ‖z - w‖ ^ 2) * g w := by
      have hevN : N_sh =ᶠ[𝓝 z] fun ζ => Nt (ζ - z₀) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun ζ hζ => hNsh_eq ζ (hsub_rb hζ)
      have hdxN_eq : dx N_sh z = dx Nt (z - z₀) := by
        rw [dx_congr_nhds hevN]; unfold dx; congr 1; funext t; ring_nf
      rw [hdxN_eq, hN_dx (z - z₀) (by
        rw [mem_ball_zero_iff]
        have : ‖z - z₀‖ < rb := by simpa [mem_ball, dist_eq_norm] using hz
        dsimp only [rb] at *; linarith), show 2 * (2 * r₀) = 4 * r₀ by ring]
      congr 1; exact hsupp_eq (hsub_rb hz) (k := fun u => u.re / ‖u‖ ^ 2)
    have hi_mob : IntegrableOn (fun w =>
        (((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w)
        unitDisk volume := by
      have hcm : ContinuousOn (fun w =>
          (((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w)
          (closure unitDisk) := fun w hw => by
        have hw1 : ‖w‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hw
        have hz1 : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hzD
        have hmul : ‖w‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg w, norm_nonneg z]
        have hpos : 0 < ‖1 - starRingEnd ℂ w * z‖ := by
          have := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * z)
          simp only [norm_one, norm_mul, Complex.norm_conj] at this; linarith
        exact (((Complex.continuous_re.comp ((continuous_const.sub
          (Complex.continuous_conj.mul continuous_const)).mul continuous_id)).continuousAt.div
          ((continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.pow 2).continuousAt
          (sq_pos_of_pos hpos).ne').mul hf.continuous.continuousAt).continuousWithinAt
      exact (hcm.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    have hi1 := (integrableOn_grad_sub hg_c2.continuous hzD).1
    have hi2 := (integrableOn_grad_sub (q := fun w => (1 - η w) * f w) ((continuous_const.sub hη_c2.continuous).mul hf.continuous) hzD).1
    have hi12 : IntegrableOn (fun w => ((z - w).re / ‖z - w‖ ^ 2) * g w +
        ((z - w).re / ‖z - w‖ ^ 2) * ((1 - η w) * f w)) unitDisk volume := hi1.add hi2
    rw [h1, hdxN_sh, hF_dx z hz, hH_dx z hz]
    unfold greenAy greenGradX
    rw [← mul_add, ← mul_add,
        ← integral_add (f := fun w => ((z - w).re / ‖z - w‖ ^ 2) * g w)
          (g := fun w => ((z - w).re / ‖z - w‖ ^ 2) * ((1 - η w) * f w)) hi1 hi2,
        ← integral_add
          (f := fun w => ((z - w).re / ‖z - w‖ ^ 2) * g w +
            ((z - w).re / ‖z - w‖ ^ 2) * ((1 - η w) * f w))
          (g := fun w => (((1 - starRingEnd ℂ w * z) * w).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w)
          hi12 hi_mob]
    congr 1; refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun w _ => by
      dsimp only [g]; ring
  · intro z hz
    have hzD : z ∈ unitDisk := hball_r (hsub_rb hz)
    have hev : greenPsi f =ᶠ[𝓝 z] fun ζ => N_sh ζ + F ζ + H ζ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun ζ hζ => hsplit_ψ ζ (hball_r (hsub_rb hζ))
    have hdN := (hNsh_c2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have hdF := (hF_c2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have hdH := (hH_c2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have h1 : dy (greenPsi f) z = dy N_sh z + dy F z + dy H z := by
      rw [dy_congr_nhds hev]
      exact (dy_add (f := fun ζ => N_sh ζ + F ζ) (g := H) (hdN.add hdF) hdH).trans
        (by rw [dy_add (f := N_sh) (g := F) hdN hdF])
    have hdyN_sh : dy N_sh z =
        (1 / (2 * Real.pi)) * ∫ w in unitDisk, ((z - w).im / ‖z - w‖ ^ 2) * g w := by
      have hevN : N_sh =ᶠ[𝓝 z] fun ζ => Nt (ζ - z₀) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun ζ hζ => hNsh_eq ζ (hsub_rb hζ)
      have hdyN_eq : dy N_sh z = dy Nt (z - z₀) := by
        rw [dy_congr_nhds hevN]; unfold dy; congr 1; funext t; ring_nf
      rw [hdyN_eq, hN_dy (z - z₀) (by
        rw [mem_ball_zero_iff]
        have : ‖z - z₀‖ < rb := by simpa [mem_ball, dist_eq_norm] using hz
        dsimp only [rb] at *; linarith), show 2 * (2 * r₀) = 4 * r₀ by ring]
      congr 1; exact hsupp_eq (hsub_rb hz) (k := fun u => u.im / ‖u‖ ^ 2)
    have hi_mob : IntegrableOn (fun w =>
        (((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w)
        unitDisk volume := by
      have hcm : ContinuousOn (fun w =>
          (((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w)
          (closure unitDisk) := fun w hw => by
        have hw1 : ‖w‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hw
        have hz1 : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hzD
        have hmul : ‖w‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg w, norm_nonneg z]
        have hpos : 0 < ‖1 - starRingEnd ℂ w * z‖ := by
          have := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * z)
          simp only [norm_one, norm_mul, Complex.norm_conj] at this; linarith
        exact (((Complex.continuous_re.comp ((continuous_const.sub
          (Complex.continuous_conj.mul continuous_const)).mul (continuous_const.mul continuous_id))).continuousAt.div
          ((continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.pow 2).continuousAt
          (sq_pos_of_pos hpos).ne').mul hf.continuous.continuousAt).continuousWithinAt
      exact (hcm.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    have hi1 := (integrableOn_grad_sub hg_c2.continuous hzD).2
    have hi2 := (integrableOn_grad_sub (q := fun w => (1 - η w) * f w) ((continuous_const.sub hη_c2.continuous).mul hf.continuous) hzD).2
    have hi12 : IntegrableOn (fun w => ((z - w).im / ‖z - w‖ ^ 2) * g w +
        ((z - w).im / ‖z - w‖ ^ 2) * ((1 - η w) * f w)) unitDisk volume := hi1.add hi2
    have hi_mob_n : IntegrableOn (fun w => -((((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re /
        ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w)) unitDisk volume := hi_mob.neg
    rw [h1, hdyN_sh, hF_dy z hz, hH_dy z hz]
    unfold greenAx greenGradY
    rw [show -(1 / (2 * Real.pi)) * ∫ w in unitDisk,
            (((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w =
          (1 / (2 * Real.pi)) * ∫ w in unitDisk,
            -((((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w)
          from by rw [integral_neg]; ring,
        show -(-(1 / (2 * Real.pi)) * ∫ w in unitDisk,
            (((z - w).im / ‖z - w‖ ^ 2) -
              ((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w) =
          (1 / (2 * Real.pi)) * ∫ w in unitDisk,
            (((z - w).im / ‖z - w‖ ^ 2) -
              ((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re / ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w
          from by ring,
        ← mul_add, ← mul_add,
        ← integral_add (f := fun w => ((z - w).im / ‖z - w‖ ^ 2) * g w)
          (g := fun w => ((z - w).im / ‖z - w‖ ^ 2) * ((1 - η w) * f w)) hi1 hi2,
        ← integral_add
          (f := fun w => ((z - w).im / ‖z - w‖ ^ 2) * g w +
            ((z - w).im / ‖z - w‖ ^ 2) * ((1 - η w) * f w))
          (g := fun w => -((((1 - starRingEnd ℂ w * z) * (Complex.I * w)).re /
            ‖1 - starRingEnd ℂ w * z‖ ^ 2) * f w))
          hi12 hi_mob_n]
    congr 1; refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun w _ => by
      dsimp only [g]; ring
  · intro z hz
    have hdx_ev : dx (greenPsi f) =ᶠ[𝓝 z] fun ζ => dx N_sh ζ + dx F ζ + dx H ζ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      have hevζ : greenPsi f =ᶠ[𝓝 ζ] fun ξ => N_sh ξ + F ξ + H ξ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun ξ hξ => hsplit_ψ ξ (hball_r (hsub_rb hξ))
      rw [dx_congr_nhds hevζ]
      have hdN := (hNsh_c2.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by norm_num)
      have hdF := (hF_c2.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by norm_num)
      have hdH := (hH_c2.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by norm_num)
      exact (dx_add (f := fun ξ => N_sh ξ + F ξ) (g := H) (hdN.add hdF) hdH).trans
        (by rw [dx_add (f := N_sh) (g := F) hdN hdF])
    have hdy_ev : dy (greenPsi f) =ᶠ[𝓝 z] fun ζ => dy N_sh ζ + dy F ζ + dy H ζ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      have hevζ : greenPsi f =ᶠ[𝓝 ζ] fun ξ => N_sh ξ + F ξ + H ξ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun ξ hξ => hsplit_ψ ξ (hball_r (hsub_rb hξ))
      rw [dy_congr_nhds hevζ]
      have hdN := (hNsh_c2.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by norm_num)
      have hdF := (hF_c2.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by norm_num)
      have hdH := (hH_c2.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by norm_num)
      exact (dy_add (f := fun ξ => N_sh ξ + F ξ) (g := H) (hdN.add hdF) hdH).trans
        (by rw [dy_add (f := N_sh) (g := F) hdN hdF])
    have hdx_d : ∀ {q : ℂ → ℝ}, ContDiffOn ℝ 2 q (ball z₀ rb) → DifferentiableAt ℝ (dx q) z :=
      fun {q} hq => by
        have hcd := hq.contDiffAt (isOpen_ball.mem_nhds hz)
        have hev' : dx q =ᶠ[𝓝 z] fun ζ => (fderiv ℝ q ζ) 1 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun ζ hζ =>
            dx_eq_fderiv ((hq.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by norm_num))
        exact (((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hev'
    have hdy_d : ∀ {q : ℂ → ℝ}, ContDiffOn ℝ 2 q (ball z₀ rb) → DifferentiableAt ℝ (dy q) z :=
      fun {q} hq => by
        have hcd := hq.contDiffAt (isOpen_ball.mem_nhds hz)
        have hev' : dy q =ᶠ[𝓝 z] fun ζ => (fderiv ℝ q ζ) Complex.I :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun ζ hζ =>
            dy_eq_fderiv ((hq.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by norm_num))
        exact (((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hev'
    have hxx : dx (dx (greenPsi f)) z = dx (dx N_sh) z + dx (dx F) z + dx (dx H) z := by
      rw [dx_congr_nhds hdx_ev]
      exact (dx_add (f := fun ζ => dx N_sh ζ + dx F ζ) (g := dx H)
        ((hdx_d hNsh_c2).add (hdx_d hF_c2)) (hdx_d hH_c2)).trans
        (by rw [dx_add (f := dx N_sh) (g := dx F) (hdx_d hNsh_c2) (hdx_d hF_c2)])
    have hyy : dy (dy (greenPsi f)) z = dy (dy N_sh) z + dy (dy F) z + dy (dy H) z := by
      rw [dy_congr_nhds hdy_ev]
      exact (dy_add (f := fun ζ => dy N_sh ζ + dy F ζ) (g := dy H)
        ((hdy_d hNsh_c2).add (hdy_d hF_c2)) (hdy_d hH_c2)).trans
        (by rw [dy_add (f := dy N_sh) (g := dy F) (hdy_d hNsh_c2) (hdy_d hF_c2)])
    have hN_lap_z : dx (dx N_sh) z + dy (dy N_sh) z = f z := by
      have hevx : dx N_sh =ᶠ[𝓝 z] fun ζ => dx Nt (ζ - z₀) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
        have hevζ : N_sh =ᶠ[𝓝 ζ] fun ξ => Nt (ξ - z₀) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun ξ hξ => hNsh_eq ξ (hsub_rb hξ)
        rw [dx_congr_nhds hevζ]; unfold dx; congr 1; funext t; ring_nf
      have hevy : dy N_sh =ᶠ[𝓝 z] fun ζ => dy Nt (ζ - z₀) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
        have hevζ : N_sh =ᶠ[𝓝 ζ] fun ξ => Nt (ξ - z₀) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun ξ hξ => hNsh_eq ξ (hsub_rb hξ)
        rw [dy_congr_nhds hevζ]; unfold dy; congr 1; funext t; ring_nf
      have h1 : dx (dx N_sh) z = dx (dx Nt) (z - z₀) := by
        rw [dx_congr_nhds hevx]; unfold dx; congr 1; funext t; ring_nf
      have h2 : dy (dy N_sh) z = dy (dy Nt) (z - z₀) := by
        rw [dy_congr_nhds hevy]; unfold dy; congr 1; funext t; ring_nf
      have hz_lt : ‖z - z₀‖ < rb := by simpa [mem_ball, dist_eq_norm] using hz
      rw [h1, h2, hN_lap (z - z₀) (by rw [mem_ball_zero_iff]; dsimp only [rb] at *; linarith)]
      have hη1 : η z = 1 := bumpC2_eq_one hr₀ (by dsimp only [rb] at hz_lt; linarith)
      simp [gt, g, hη1]
    rw [hxx, hyy]
    linarith [hN_lap_z, hF_lap z hz, hH_lap z hz]

/-- Main PDE theorem for greenPsi: for C^2 f on ℂ, on unitDisk:
    greenPsi f is C^2, dx (greenPsi f) = greenAy f, dy (greenPsi f) = -greenAx f,
    Δ (greenPsi f) = f, div (greenAx, greenAy) = 0, curl (greenAx, greenAy) = f! -/
theorem greenPsi_c2_and_pde {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 2 (greenPsi f) unitDisk ∧
    (∀ z ∈ unitDisk, dx (greenPsi f) z = greenAy f z) ∧
    (∀ z ∈ unitDisk, dy (greenPsi f) z = -greenAx f z) ∧
    (∀ z ∈ unitDisk, dx (dx (greenPsi f)) z + dy (dy (greenPsi f)) z = f z) ∧
    (∀ z ∈ unitDisk, dx (greenAx f) z + dy (greenAy f) z = 0) ∧
    (∀ z ∈ unitDisk, dx (greenAy f) z - dy (greenAx f) z = f z) := by
  have hc2 : ContDiffOn ℝ 2 (greenPsi f) unitDisk := fun z hz => by
    obtain ⟨r₀, hr₀, _, hc, _, _, _⟩ := greenPsi_local_c2_pde hf hz
    exact (hc.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))).contDiffWithinAt
  have hdx : ∀ z ∈ unitDisk, dx (greenPsi f) z = greenAy f z := fun z hz => by
    obtain ⟨r₀, hr₀, _, _, h1, _, _⟩ := greenPsi_local_c2_pde hf hz; exact h1 z (mem_ball_self hr₀)
  have hdy : ∀ z ∈ unitDisk, dy (greenPsi f) z = -greenAx f z := fun z hz => by
    obtain ⟨r₀, hr₀, _, _, _, h2, _⟩ := greenPsi_local_c2_pde hf hz; exact h2 z (mem_ball_self hr₀)
  have hlap : ∀ z ∈ unitDisk, dx (dx (greenPsi f)) z + dy (dy (greenPsi f)) z = f z := fun z hz => by
    obtain ⟨r₀, hr₀, _, _, _, _, h3⟩ := greenPsi_local_c2_pde hf hz; exact h3 z (mem_ball_self hr₀)
  have hdiv : ∀ z ∈ unitDisk, dx (greenAx f) z + dy (greenAy f) z = 0 := fun z hz => by
    have hax_ev : greenAx f =ᶠ[𝓝 z] fun w => -dy (greenPsi f) w :=
      Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hz) fun w hw => by
        dsimp only; rw [hdy w hw, neg_neg]
    have hay_ev : greenAy f =ᶠ[𝓝 z] dx (greenPsi f) :=
      Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hz) fun w hw => (hdx w hw).symm
    have h1 : dx (greenAx f) z = -dx (dy (greenPsi f)) z := by
      rw [dx_congr_nhds hax_ev]; unfold dx; exact deriv.neg
    have h2 : dy (greenAy f) z = dy (dx (greenPsi f)) z := dy_congr_nhds hay_ev
    obtain ⟨r₀, hr₀, _, hc, _, _, _⟩ := greenPsi_local_c2_pde hf hz
    have hcd2 := hc.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))
    have hsym := hcd2.isSymmSndFDerivAt (by simp)
    have hdf : DifferentiableAt ℝ (fderiv ℝ (greenPsi f)) z :=
      (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have heq_y : dy (greenPsi f) =ᶠ[𝓝 z] fun w => (fderiv ℝ (greenPsi f) w) Complex.I := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with w hw
      exact dy_eq_fderiv ((hc.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
    have heq_x : dx (greenPsi f) =ᶠ[𝓝 z] fun w => (fderiv ℝ (greenPsi f) w) 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with w hw
      exact dx_eq_fderiv ((hc.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
    have hA : dx (dy (greenPsi f)) z = fderiv ℝ (fderiv ℝ (greenPsi f)) z 1 Complex.I := by
      rw [dx_congr_nhds heq_y]
      change dx ((ContinuousLinearMap.apply ℝ ℝ Complex.I) ∘ fderiv ℝ (greenPsi f)) z = _
      rw [dx_eq_fderiv ((ContinuousLinearMap.apply ℝ ℝ Complex.I).differentiableAt.comp z hdf),
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv]; rfl
    have hB : dy (dx (greenPsi f)) z = fderiv ℝ (fderiv ℝ (greenPsi f)) z Complex.I 1 := by
      rw [dy_congr_nhds heq_x]
      change dy ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) ∘ fderiv ℝ (greenPsi f)) z = _
      rw [dy_eq_fderiv ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).differentiableAt.comp z hdf),
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv]; rfl
    rw [h1, h2, hA, hB, hsym.eq 1 Complex.I]; ring
  have hcurl : ∀ z ∈ unitDisk, dx (greenAy f) z - dy (greenAx f) z = f z := fun z hz => by
    have hay_ev : greenAy f =ᶠ[𝓝 z] dx (greenPsi f) :=
      Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hz) fun w hw => (hdx w hw).symm
    have hax_ev : greenAx f =ᶠ[𝓝 z] fun w => -dy (greenPsi f) w :=
      Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hz) fun w hw => by
        dsimp only; rw [hdy w hw, neg_neg]
    have h1 : dx (greenAy f) z = dx (dx (greenPsi f)) z := dx_congr_nhds hay_ev
    have h2 : dy (greenAx f) z = -dy (dy (greenPsi f)) z := by
      rw [dy_congr_nhds hax_ev]; unfold dy; exact deriv.neg
    rw [h1, h2, sub_neg_eq_add]; exact hlap z hz
  exact ⟨hc2, hdx, hdy, hlap, hdiv, hcurl⟩

end SingleWellRefute
