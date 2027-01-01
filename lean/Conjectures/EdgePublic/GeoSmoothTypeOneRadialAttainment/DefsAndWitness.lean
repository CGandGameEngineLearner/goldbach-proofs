import Mathlib

/-!
  Definitions matching `Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment` verbatim,
  plus the explicit real-analytic radial degree-`n` witness `z^n (1 + ‖z‖^2)^{-n/2}`
  proving `radSet.Nonempty`, `0 ≤ allInf`, and `allInf ≤ radInf`,
  and the real-analytic Gaussian convolution smoothing lemma (`entire_gaussian_conv`)
  used to approximate compactly-supported `C^1` radial profiles in `ContDiff ℝ ⊤`.
  Follows EDGE-Public papers/spherical-energy-and-magnetic-vortices/V01/paper.md#L5-L39.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

abbrev Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)

def dx (f : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun t : ℝ => f (z + (t : ℂ))) 0
def dy (f : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0
def magB (U : Field) (z : ℂ) : ℝ := dx U.2.2 z - dy U.2.1 z

def covX (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 - Complex.I * (U.2.1 z : ℂ) * U.1 z

def covY (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * (U.2.2 z : ℂ) * U.1 z

def ok (U : Field) : Prop :=
  ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2

def trunc (U : Field) (z : ℂ) : ℂ :=
  if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖ : ℂ)

def dxT (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => trunc U (z + (t : ℂ))) 0 - Complex.I * (U.2.1 z : ℂ) * trunc U z

def dyT (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => trunc U (z + Complex.I * (t : ℂ))) 0 - Complex.I * (U.2.2 z : ℂ) * trunc U z

def dens (ell : ℝ) (U : Field) (z : ℂ) : ℝ :=
  (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + magB U z ^ 2 + ell * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4) / 2

def en (ell : ℝ) (U : Field) : ℝ := ∫ z : ℂ, dens ell U z

def degreeDensity (U : Field) (z : ℂ) : ℝ :=
  (magB U z * (1 - ‖trunc U z‖ ^ 2) + 2 * Complex.im (starRingEnd ℂ (dxT U z) * dyT U z)) /
    (2 * Real.pi)

def deg (U : Field) : ℝ := ∫ z : ℂ, degreeDensity U z

def radial (n : ℤ) (U : Field) : Prop :=
  ∃ f a : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ a ∧
    (∀ z : ℂ, U.1 z = (f ‖z‖ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Complex.arg z : ℂ))) ∧
    (∀ z : ℂ, z ≠ 0 → U.2.1 z = -a ‖z‖ * z.im / (‖z‖ ^ 2) ∧ U.2.2 z = a ‖z‖ * z.re / (‖z‖ ^ 2))

def allSet (ell : ℝ) (n : ℤ) : Set ℝ :=
  {e : ℝ | ∃ U : Field, ok U ∧ Integrable (dens ell U) ∧ Integrable (degreeDensity U) ∧
    deg U = (n : ℝ) ∧ en ell U = e}

def radSet (ell : ℝ) (n : ℤ) : Set ℝ :=
  {e : ℝ | ∃ U : Field, ok U ∧ radial n U ∧ Integrable (dens ell U) ∧
    Integrable (degreeDensity U) ∧ deg U = (n : ℝ) ∧ en ell U = e}

def allInf (ell : ℝ) (n : ℤ) : ℝ := sInf (allSet ell n)
def radInf (ell : ℝ) (n : ℤ) : ℝ := sInf (radSet ell n)

/-! ### 1. Basic positivity and lower bound -/

lemma dens_nonneg {ell : ℝ} (hell : 0 ≤ ell) (U : Field) (z : ℂ) : 0 ≤ dens ell U z := by
  unfold dens; positivity

lemma allSet_bddBelow {ell : ℝ} (hell : 0 ≤ ell) (n : ℤ) : BddBelow (allSet ell n) :=
  ⟨0, by rintro _ ⟨U, _, _, _, _, rfl⟩; exact integral_nonneg (dens_nonneg hell U)⟩

lemma radSet_subset_allSet (ell : ℝ) (n : ℤ) : radSet ell n ⊆ allSet ell n := by
  rintro _ ⟨U, hok, _, h1, h2, h3, h4⟩; exact ⟨U, hok, h1, h2, h3, h4⟩

lemma allInf_le_radInf {ell : ℝ} (hell : 0 ≤ ell) {n : ℤ} (hne : (radSet ell n).Nonempty) :
    allInf ell n ≤ radInf ell n :=
  csInf_le_csInf (allSet_bddBelow hell n) hne (radSet_subset_allSet ell n)

/-! ### 2. Real-analytic Gaussian convolution of compactly-supported continuous functions -/

private lemma contDiff_top_of_holomorphic {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    ContDiff ℝ ⊤ (fun s : ℝ => (G (s : ℂ)).re) := by
  have hana : AnalyticOnNhd ℂ G univ := analyticOnNhd_univ_iff_differentiable.mpr hG
  have hre : ContDiff ℝ ⊤ (fun z : ℂ => (G z).re) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have h1 : ContDiffAt ℂ ⊤ G z := (hana z (mem_univ z)).contDiffAt
    have h2 : ContDiffAt ℝ ⊤ G z := h1.restrict_scalars ℝ
    exact Complex.reCLM.contDiff.contDiffAt.comp z h2
  exact hre.comp Complex.ofRealCLM.contDiff

private lemma gaussConv_holomorphic {q : ℝ → ℝ} (hq_cont : Continuous q) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ t in Icc (-M) M, (q t : ℂ) * Complex.exp (-(z - (t : ℂ)) ^ 2 / (ε : ℂ))) := by
  let F : ℂ → ℝ → ℂ := fun z t => (q t : ℂ) * Complex.exp (-(z - (t : ℂ)) ^ 2 / (ε : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t =>
    (q t : ℂ) * (-(2 * (z - (t : ℂ))) / (ε : ℂ)) * Complex.exp (-(z - (t : ℂ)) ^ 2 / (ε : ℂ))
  have hF_cont : ∀ z : ℂ, Continuous (F z) := fun z => by
    dsimp only [F]; fun_prop
  have hF'_cont : ∀ z : ℂ, Continuous (F' z) := fun z => by
    dsimp only [F']; fun_prop
  have hdiff_pt : ∀ z : ℂ, ∀ t : ℝ, HasDerivAt (fun w : ℂ => F w t) (F' z t) z := by
    intro z t
    have hsub : HasDerivAt (fun w : ℂ => w - (t : ℂ)) 1 z := (hasDerivAt_id z).sub_const (t : ℂ)
    have hsq : HasDerivAt (fun w : ℂ => (w - (t : ℂ)) ^ 2) (2 * (z - (t : ℂ))) z := by
      have hp := hsub.mul hsub
      refine (hp.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp [Pi.mul_apply, sq]
    have hexp : HasDerivAt (fun w : ℂ => -(w - (t : ℂ)) ^ 2 / (ε : ℂ))
        (-(2 * (z - (t : ℂ))) / (ε : ℂ)) z := hsq.neg.div_const (ε : ℂ)
    have htot := hexp.cexp.const_mul (q t : ℂ)
    exact htot.congr_deriv (by dsimp only [F']; ring)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hq_cont.continuousOn
  intro z₀
  let R : ℝ := ‖z₀‖ + 1 + M
  let bound : ℝ → ℝ := fun _ => max B 0 * (2 * R / ε) * Real.exp (R ^ 2 / ε)
  have hbd : ∀ t ∈ Icc (-M) M, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ bound t := by
    intro t ht z hz
    have htM : |t| ≤ M := abs_le.mpr ht
    have hz1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      linarith [norm_sub_norm_le z z₀]
    have hzt : ‖z - (t : ℂ)‖ ≤ R := by
      have := norm_sub_le z (t : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    have hqt : ‖(q t : ℂ)‖ ≤ max B 0 := by
      rw [Complex.norm_real]; exact (hB t ht).trans (le_max_left _ _)
    have hfac : ‖-(2 * (z - (t : ℂ))) / (ε : ℂ)‖ ≤ 2 * R / ε := by
      rw [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hε.le]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hre_le : (-(z - (t : ℂ)) ^ 2 / (ε : ℂ)).re ≤ R ^ 2 / ε := by
      rw [Complex.div_ofReal_re, Complex.neg_re]
      apply div_le_div_of_nonneg_right _ hε.le
      have h2 : -((z - (t : ℂ)) ^ 2).re ≤ ‖(z - (t : ℂ)) ^ 2‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      rw [norm_pow] at h2
      exact h2.trans (pow_le_pow_left₀ (norm_nonneg _) hzt 2)
    have he_le : Real.exp (-(z - (t : ℂ)) ^ 2 / (ε : ℂ)).re ≤ Real.exp (R ^ 2 / ε) :=
      Real.exp_le_exp.mpr hre_le
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    exact mul_le_mul (mul_le_mul hqt hfac (norm_nonneg _) (le_max_right _ _))
      he_le (Real.exp_pos _).le (by positivity)
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (μ := volume.restrict (Icc (-M) M))
    (x₀ := z₀) (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (bound := bound)
    (Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable)
    ((hF_cont z₀).continuousOn.integrableOn_Icc)
    ((hF'_cont z₀).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Icc hbd)
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (ae_restrict_of_forall_mem measurableSet_Icc fun t _ z _ => hdiff_pt z t)
  exact hhd.2.differentiableAt

/-- For any compactly-supported continuous `q : ℝ → ℝ` and `ε > 0`, the Gaussian convolution
    `s ↦ ∫ t, q t * exp (-(s - t)^2 / ε)` is real-analytic (`ContDiff ℝ ⊤`). -/
lemma gaussConv_contDiff_top {q : ℝ → ℝ} (hq_cont : Continuous q) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hsupp : ∀ t : ℝ, M < |t| → q t = 0) :
    ContDiff ℝ ⊤ (fun s : ℝ => ∫ t : ℝ, q t * Real.exp (-(s - t) ^ 2 / ε)) := by
  let G : ℂ → ℂ := fun z =>
    ∫ t in Icc (-M) M, (q t : ℂ) * Complex.exp (-(z - (t : ℂ)) ^ 2 / (ε : ℂ))
  have hG_eq : ∀ s : ℝ, (G (s : ℂ)).re = ∫ t : ℝ, q t * Real.exp (-(s - t) ^ 2 / ε) := by
    intro s
    have hsupp_int : (∫ t : ℝ, q t * Real.exp (-(s - t) ^ 2 / ε)) =
        ∫ t in Icc (-M) M, q t * Real.exp (-(s - t) ^ 2 / ε) := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; funext t
      by_cases ht : t ∈ Icc (-M) M
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        have habs : M < |t| := by
          simp only [mem_Icc, not_and_or, not_le] at ht
          rcases ht with h | h <;> [exact lt_abs.mpr (Or.inr (by linarith)); exact lt_abs.mpr (Or.inl h)]
        rw [hsupp t habs, zero_mul]
    rw [hsupp_int]
    have hfun : (fun t : ℝ => (q t : ℂ) * Complex.exp (-((s : ℂ) - (t : ℂ)) ^ 2 / (ε : ℂ))) =
        fun t : ℝ => Complex.ofRealCLM (q t * Real.exp (-(s - t) ^ 2 / ε)) := by
      funext t
      rw [show -((s : ℂ) - (t : ℂ)) ^ 2 / (ε : ℂ) = ((-(s - t) ^ 2 / ε : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul]; rfl
    have hint_r : IntegrableOn (fun t : ℝ => q t * Real.exp (-(s - t) ^ 2 / ε)) (Icc (-M) M) :=
      (by fun_prop : Continuous (fun t : ℝ => q t * Real.exp (-(s - t) ^ 2 / ε))).continuousOn.integrableOn_Icc
    dsimp only [G]; rw [hfun, Complex.ofRealCLM.integral_comp_comm hint_r]
    exact Complex.ofReal_re _
  rw [show (fun s : ℝ => ∫ t : ℝ, q t * Real.exp (-(s - t) ^ 2 / ε)) =
      fun s : ℝ => (G (s : ℂ)).re from funext fun s => (hG_eq s).symm]
  exact contDiff_top_of_holomorphic (gaussConv_holomorphic hq_cont hM hε)

/-! ### 3. Polar-coordinate integration helpers on `ℂ` -/

lemma polar_symm_eq_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

lemma polar_integrableOn_of_integrable {f : ℂ → ℝ} (hf : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) polarCoord.target := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      (volume.restrict polarCoord.target) := by
    obtain ⟨g, hg_meas, hfg⟩ := hf.aestronglyMeasurable
    let N : Set ℂ := {z | f z ≠ g z}
    have hN0 : volume N = 0 := ae_iff.mp hfg
    obtain ⟨M, hNM, hM_meas, hM0⟩ := exists_measurable_superset_of_null hN0
    have hps_cont : Continuous Complex.polarCoord.symm :=
      Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
    have hfun_meas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 • M.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const.indicator hM_meas).comp hps_cont.measurable)
    have hl : (∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • M.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p)) = 0 := by
      rw [Complex.lintegral_comp_polarCoord_symm, lintegral_indicator hM_meas]; simp [hM0]
    have hae_eq : (fun p : ℝ × ℝ => f (Complex.polarCoord.symm p)) =ᵐ[volume.restrict polarCoord.target]
        fun p : ℝ × ℝ => g (Complex.polarCoord.symm p) := by
      have h0 := (lintegral_eq_zero_iff hfun_meas).mp hl
      filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet, h0] with p hp hval
      have hpos : ENNReal.ofReal p.1 ≠ 0 := (ENNReal.ofReal_pos.mpr hp.1).ne'
      have hind0 : M.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) = 0 := by
        simpa [smul_eq_mul, hpos] using hval
      have hnotM : Complex.polarCoord.symm p ∉ M := fun hmem => by
        rw [Set.indicator_of_mem hmem] at hind0; exact one_ne_zero hind0
      exact not_not.mp fun hne => hnotM (hNM hne)
    exact (continuous_fst.aestronglyMeasurable).smul
      ((hg_meas.comp_measurable hps_cont.measurable).aestronglyMeasurable.congr hae_eq.symm)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlin : (∫⁻ p in polarCoord.target, ‖p.1 • f (Complex.polarCoord.symm p)‖ₑ) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg hp.1.le]; rfl
  rw [hlin, Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)]
  exact hf.hasFiniteIntegral

lemma polar_integral_eq {f : ℂ → ℝ} (hf : Integrable f) :
    (∫ z : ℂ, f z) = ∫ r in Ioi (0 : ℝ), r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [← Complex.integral_comp_polarCoord_symm f]
  have hset : (polarCoord.target : Set (ℝ × ℝ)) = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [hset, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod _ (polar_integrableOn_of_integrable hf)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h1 : (∫ θ in Ioo (-Real.pi) Real.pi, r • f (Complex.polarCoord.symm (r, θ))) =
      r * ∫ θ in Ioo (-Real.pi) Real.pi, f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [smul_eq_mul, polar_symm_eq_exp]
  rw [h1]; congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hper : Function.Periodic (fun θ : ℝ => f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hsh := hper.intervalIntegral_add_eq (-Real.pi) 0
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hsh

lemma polar_integrable_of_radial_bound {f : ℂ → ℝ} {g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun r : ℝ => r * g r) (Ioi 0))
    (hbd : ∀ z : ℂ, ‖f z‖ ≤ g ‖z‖) : Integrable f := by
  refine ⟨hf_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : (∫⁻ z : ℂ, ‖f z‖ₑ) ≤ ∫⁻ z : ℂ, ENNReal.ofReal (g ‖z‖) := by
    refine lintegral_mono fun z => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hbd z)
  have hrad : (∫⁻ z : ℂ, ENNReal.ofReal (g ‖z‖)) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal (p.1 * g p.1) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [smul_eq_mul, ← ENNReal.ofReal_mul hp.1.le, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  have hfin : (∫⁻ p in polarCoord.target, ENNReal.ofReal (p.1 * g p.1)) < ⊤ := by
    have hset : (polarCoord.target : Set (ℝ × ℝ)) = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    rw [hset]
    have hg_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := fun r hr =>
      (norm_nonneg (f (r : ℂ))).trans (by simpa [Complex.norm_real, Real.norm_of_nonneg hr] using hbd (r : ℂ))
    have hm_r : Measurable (fun r : ℝ => ENNReal.ofReal (r * g r)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.mul hg_meas)
    have hle_prod : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal (p.1 * g p.1)) =
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * g r)) * volume (Ioo (-Real.pi) Real.pi) := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict]
      rw [show (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * g p.1)) =
          fun p => ENNReal.ofReal (p.1 * g p.1) * 1 from funext fun _ => (mul_one _).symm]
      rw [lintegral_prod_mul hm_r.aemeasurable aemeasurable_const]
      simp
    have h1 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * g r)) < ⊤ := by
      have heq : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * g r)) = ∫⁻ r in Ioi (0 : ℝ), ‖r * g r‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [Real.eNorm_of_nonneg (mul_nonneg hr.le (hg_nn r hr.le))]
      rw [heq]; exact hg_int.hasFiniteIntegral
    have h2 : volume (Ioo (-Real.pi) Real.pi) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    rw [hle_prod]; exact ENNReal.mul_lt_top h1 h2
  exact lt_of_le_of_lt (hle.trans_eq hrad) hfin

/-! ### 4. Radial degree identity & explicit real-analytic witness -/

private lemma contDiff_top_rpow_one_add_sq (α : ℝ) :
    ContDiff ℝ ⊤ (fun r : ℝ => (1 + r ^ 2) ^ α) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  have hp : ContDiffAt ℝ ⊤ (fun t : ℝ => 1 + t ^ 2) r := (contDiff_const.add (contDiff_id.pow 2)).contDiffAt
  have hne : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  exact (Real.contDiffAt_rpow_const_of_ne hne).comp r hp

private lemma contDiff_top_rpow_one_add_norm_sq (α : ℝ) :
    ContDiff ℝ ⊤ (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ α) := by
  have heq : (fun z : ℂ => 1 + ‖z‖ ^ 2) = fun z : ℂ => 1 + z.re ^ 2 + z.im ^ 2 := by
    funext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [contDiff_iff_contDiffAt]
  intro z
  have hp : ContDiffAt ℝ ⊤ (fun w : ℂ => 1 + ‖w‖ ^ 2) z := by
    rw [heq]
    exact ((contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  have hne : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
  exact (Real.contDiffAt_rpow_const_of_ne hne).comp z hp

/-- Explicit radial field `φ(z) = z^k (1 + ‖z‖^2)^{-k/2}`, `A(z) = k (-y, x) / (1 + ‖z‖^2)`. -/
def stdWitness (k : ℕ) : Field :=
  (fun z => z ^ k * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ),
   fun z => -(k : ℝ) * z.im / (1 + ‖z‖ ^ 2),
   fun z => (k : ℝ) * z.re / (1 + ‖z‖ ^ 2))

lemma stdWitness_ok (k : ℕ) : ok (stdWitness k) := by
  have hns : ContDiff ℝ ⊤ (fun z : ℂ => 1 + ‖z‖ ^ 2) := by
    have heq : (fun z : ℂ => 1 + ‖z‖ ^ 2) = fun z : ℂ => 1 + z.re ^ 2 + z.im ^ 2 := by
      funext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    exact (contDiff_const.add (Complex.reCLM.contDiff.pow 2)).add (Complex.imCLM.contDiff.pow 2)
  have hpos : ∀ z : ℂ, (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := fun z => by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_id.pow k).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_top_rpow_one_add_norm_sq (-(k : ℝ) / 2)))
  · exact (contDiff_const.mul Complex.imCLM.contDiff).div hns hpos
  · exact (contDiff_const.mul Complex.reCLM.contDiff).div hns hpos

lemma stdWitness_radial (k : ℕ) : radial (k : ℤ) (stdWitness k) := by
  refine ⟨fun r => r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2),
          fun r => (k : ℝ) * r ^ 2 / (1 + r ^ 2), ?_, ?_, ?_, ?_⟩
  · exact (contDiff_id.pow k).mul (contDiff_top_rpow_one_add_sq (-(k : ℝ) / 2))
  · exact (contDiff_const.mul (contDiff_id.pow 2)).div
      (contDiff_const.add (contDiff_id.pow 2)) (fun r => by positivity)
  · intro z
    dsimp only [stdWitness]
    have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
    conv_lhs => arg 1; rw [hz, mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  · intro z hz
    have hnr : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    dsimp only [stdWitness]
    constructor <;> (field_simp [hnr])

lemma stdWitness_norm_lt_one {k : ℕ} (hk : 0 < k) (z : ℂ) : ‖(stdWitness k).1 z‖ < 1 := by
  dsimp only [stdWitness]
  rw [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hsq : (‖z‖ ^ k * (1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2)) ^ 2 < 1 := by
    have h1 : ((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2)) ^ 2 = (1 + ‖z‖ ^ 2) ^ (-(k : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖z‖ ^ 2)]
      congr 1; push_cast; ring
    rw [mul_pow, h1, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      div_lt_one (by positivity), show (‖z‖ ^ k) ^ 2 = (‖z‖ ^ 2) ^ k by ring,
      Real.rpow_natCast]
    exact pow_lt_pow_left₀ (by linarith) (sq_nonneg _) hk.ne'
  nlinarith [mul_nonneg (pow_nonneg (norm_nonneg z) k)
    (Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖z‖ ^ 2) (-(k : ℝ) / 2))]

private lemma integrableOn_r_div_one_add_sq_sq {C : ℝ} (hC : 0 ≤ C) :
    IntegrableOn (fun r : ℝ => r * (C / (1 + r ^ 2) ^ 2)) (Ioi 0) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹)
      (r * (C / (1 + r ^ 2) ^ 2)) r := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
      simpa [pow_one] using (hasDerivAt_pow 2 r).const_add 1
    refine ((h1.inv (by positivity)).const_mul (-(C / 2))).congr_deriv ?_
    field_simp [show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]
  have ht : Tendsto (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹) atTop (nhds 0) := by
    have hp : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨max b 1, fun t ht => by
        nlinarith [le_trans (le_max_left b 1) ht, le_trans (le_max_right b 1) ht]⟩
    have hinv : Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hp)
    have hm := (tendsto_const_nhds (x := -(C / 2))).mul hinv
    rwa [mul_zero] at hm
  have hcont : Continuous (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).inv₀ fun t => show 1 + t ^ 2 ≠ 0 by linarith [sq_nonneg t])
  exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
    (fun r _ => hd r) (fun r hr => by change 0 < r at hr; positivity) ht

private lemma stdWitness_deg_radial_int {k : ℕ} (hk : 0 < k) :
    (∫ r in Ioi (0 : ℝ), 2 * (k : ℝ) * r * ((1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 +
      (k : ℝ) * (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2))) = (k : ℝ) := by
  let G : ℝ → ℝ := fun r => (k : ℝ) * (r ^ 2 / (1 + r ^ 2)) * (1 - (r ^ 2 / (1 + r ^ 2)) ^ k) +
    (k : ℝ) * (r ^ 2 / (1 + r ^ 2)) ^ k
  have hG_deriv : ∀ r : ℝ, HasDerivAt G
      (2 * (k : ℝ) * r * ((1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 +
        (k : ℝ) * (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2))) r := by
    intro r
    have hu : HasDerivAt (fun t : ℝ => t ^ 2 / (1 + t ^ 2)) (2 * r / (1 + r ^ 2) ^ 2) r := by
      have h1 := hasDerivAt_pow 2 r
      have h2 := h1.const_add 1
      refine (h1.div h2 (by positivity)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have hpow_u : ∀ m : ℕ, HasDerivAt (fun t : ℝ => (t ^ 2 / (1 + t ^ 2)) ^ m)
        ((m : ℝ) * (r ^ 2 / (1 + r ^ 2)) ^ (m - 1) * (2 * r / (1 + r ^ 2) ^ 2)) r := by
      intro m; induction m with
      | zero => simpa using hasDerivAt_const r (1 : ℝ)
      | succ m ih =>
        rw [show (fun t : ℝ => (t ^ 2 / (1 + t ^ 2)) ^ (m + 1)) =
          (fun t : ℝ => (t ^ 2 / (1 + t ^ 2)) ^ m) * fun t : ℝ => t ^ 2 / (1 + t ^ 2) from
          funext fun t => pow_succ _ m]
        refine (ih.mul hu).congr_deriv ?_
        cases m with
        | zero => simp
        | succ m' => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
    have hup := hpow_u k
    have hg1 := (hu.const_mul (k : ℝ)).mul (hup.const_sub 1)
    have hg2 := hup.const_mul (k : ℝ)
    refine (hg1.add hg2).congr_deriv ?_
    have h1ne : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    have h1sub_u : 1 - r ^ 2 / (1 + r ^ 2) = 1 / (1 + r ^ 2) := by field_simp [h1ne]; ring
    have h2_eq : (k : ℝ) * (2 * r / (1 + r ^ 2) ^ 2) * (1 - (r ^ 2 / (1 + r ^ 2)) ^ k) +
        (k : ℝ) * (r ^ 2 / (1 + r ^ 2)) * -((k : ℝ) * (r ^ 2 / (1 + r ^ 2)) ^ (k - 1) * (2 * r / (1 + r ^ 2) ^ 2)) +
        (k : ℝ) * ((k : ℝ) * (r ^ 2 / (1 + r ^ 2)) ^ (k - 1) * (2 * r / (1 + r ^ 2) ^ 2)) =
        2 * (k : ℝ) * r * ((1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 +
          (k : ℝ) * (r ^ 2 / (1 + r ^ 2)) ^ (k - 1) * (1 - r ^ 2 / (1 + r ^ 2)) / (1 + r ^ 2) ^ 2) := by ring
    rw [h2_eq, h1sub_u, div_pow (r ^ 2) (1 + r ^ 2) (k - 1), div_pow (r ^ 2) (1 + r ^ 2) k,
      show k + 2 = (k - 1) + 3 by omega, pow_add]
    field_simp [h1ne, pow_ne_zero (k - 1) h1ne]
  have hu_top : Tendsto (fun r : ℝ => r ^ 2 / (1 + r ^ 2)) atTop (nhds 1) := by
    have heq : (fun r : ℝ => r ^ 2 / (1 + r ^ 2)) = fun r : ℝ => 1 - (1 + r ^ 2)⁻¹ := by
      funext r; field_simp [show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]; ring
    rw [heq]
    have hp : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨max b 1, fun r hr => by
        nlinarith [le_trans (le_max_left b 1) hr, le_trans (le_max_right b 1) hr]⟩
    have hm := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hp))
    rwa [sub_zero] at hm
  have hG_top : Tendsto G atTop (nhds (k : ℝ)) := by
    have h1 := ((hu_top.const_mul (k : ℝ)).mul ((hu_top.pow k).const_sub 1)).add ((hu_top.pow k).const_mul (k : ℝ))
    simpa using h1
  have hG_zero : G 0 = 0 := by dsimp only [G]; simp [zero_pow hk.ne']
  have hct : Continuous (fun r : ℝ => 2 * (k : ℝ) * r * ((1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 +
      (k : ℝ) * (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2))) :=
    (continuous_const.mul continuous_id).mul
      (((continuous_const.sub (((continuous_id.pow 2).div (continuous_const (y := (1 : ℝ)) |>.add (continuous_id.pow 2))
          (fun r => show 1 + r ^ 2 ≠ 0 by linarith [sq_nonneg r])).pow k)).div
        ((continuous_const (y := (1 : ℝ)) |>.add (continuous_id.pow 2)).pow 2) (fun r => pow_ne_zero 2 (show 1 + r ^ 2 ≠ 0 by linarith [sq_nonneg r]))).add
       ((continuous_const.mul ((continuous_id.pow 2).pow (k - 1))).div
        ((continuous_const (y := (1 : ℝ)) |>.add (continuous_id.pow 2)).pow (k + 2)) (fun r => pow_ne_zero (k + 2) (show 1 + r ^ 2 ≠ 0 by linarith [sq_nonneg r]))))
  let C0 : ℝ := 2 * (k : ℝ) * (1 + (k : ℝ))
  have hint0 : IntegrableOn (fun r : ℝ => r * (C0 / (1 + r ^ 2) ^ 2)) (Ioi 0) :=
    integrableOn_r_div_one_add_sq_sq (by dsimp [C0]; positivity)
  have hbd_r : ∀ r ∈ Ioi (0 : ℝ),
      ‖2 * (k : ℝ) * r * ((1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 +
        (k : ℝ) * (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2))‖ ≤
      r * (C0 / (1 + r ^ 2) ^ 2) := by
    intro r hr
    change 0 < r at hr
    have h1 : (r ^ 2 / (1 + r ^ 2)) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    have hnn : 0 ≤ 2 * (k : ℝ) * r * ((1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 +
        (k : ℝ) * (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have ht1 : (1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 ≤ 1 / (1 + r ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (r ^ 2 / (1 + r ^ 2)) ^ k by positivity]) (by positivity)
    have hfrac : (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2) ≤ 1 / (1 + r ^ 2) ^ 2 := by
      have ha := div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg r) (by linarith : r ^ 2 ≤ 1 + r ^ 2) (k - 1))
        (by positivity : 0 ≤ (1 + r ^ 2) ^ (k + 2))
      have hb : (1 + r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2) = 1 / (1 + r ^ 2) ^ 3 := by
        rw [show k + 2 = (k - 1) + 3 by omega, pow_add]
        field_simp [pow_ne_zero (k - 1) (show 1 + r ^ 2 ≠ 0 by linarith [sq_nonneg r])]
      have hc := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (1 + r ^ 2) ^ 2)
        (pow_le_pow_right₀ (by linarith [sq_nonneg r] : 1 ≤ 1 + r ^ 2) (by decide : 2 ≤ 3))
      linarith
    have ht2 : (k : ℝ) * (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2) ≤ (k : ℝ) / (1 + r ^ 2) ^ 2 := by
      rw [mul_div_assoc, show (k : ℝ) / (1 + r ^ 2) ^ 2 = (k : ℝ) * (1 / (1 + r ^ 2) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg k)
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (show 0 ≤ 2 * (k : ℝ) * r by positivity)
    linarith [show 2 * (k : ℝ) * r * (1 / (1 + r ^ 2) ^ 2 + (k : ℝ) / (1 + r ^ 2) ^ 2) =
      r * (C0 / (1 + r ^ 2) ^ 2) by dsimp [C0]; ring]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hG_deriv r)
    (hint0.mono' hct.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi hbd_r)) hG_top
  rw [hftc, hG_zero, sub_zero]

lemma stdWitness_mem_radSet {ell : ℝ} (hell : 0 ≤ ell) {k : ℕ} (hk : 0 < k) :
    en ell (stdWitness k) ∈ radSet ell (k : ℤ) := by
  let U := stdWitness k
  have hok : ok U := stdWitness_ok k
  have hrad : radial (k : ℤ) U := stdWitness_radial k
  have hlt1 : ∀ z : ℂ, ‖U.1 z‖ < 1 := stdWitness_norm_lt_one hk
  -- Exact directional derivatives of `U`
  have hmagB : ∀ z : ℂ, magB U z = 2 * (k : ℝ) / (1 + ‖z‖ ^ 2) ^ 2 := by
    intro z
    have hsq : ∀ w : ℂ, 1 + ‖w‖ ^ 2 = 1 + w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hdx_r : dx U.2.2 z = (k : ℝ) * (1 + ‖z‖ ^ 2 - 2 * z.re ^ 2) / (1 + ‖z‖ ^ 2) ^ 2 := by
      unfold dx; dsimp only [U, stdWitness]
      have hd : HasDerivAt (fun t : ℝ => (k : ℝ) * (z.re + t) / (1 + (z.re + t) ^ 2 + z.im ^ 2))
          (((k : ℝ) * 1 * (1 + (z.re + 0) ^ 2 + z.im ^ 2) -
            (k : ℝ) * (z.re + 0) * (2 * (z.re + 0) * 1)) / (1 + (z.re + 0) ^ 2 + z.im ^ 2) ^ 2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.re
        have h2 : HasDerivAt (fun t : ℝ => 1 + (z.re + t) ^ 2 + z.im ^ 2) (2 * (z.re + 0) * 1) 0 := by
          simpa [pow_one] using (((h1.pow 2).const_add 1).add_const (z.im ^ 2))
        exact (h1.const_mul (k : ℝ)).div h2 (by positivity)
      have heq : (fun t : ℝ => (k : ℝ) * (z + (t : ℂ)).re / (1 + ‖z + (t : ℂ)‖ ^ 2)) =
          fun t : ℝ => (k : ℝ) * (z.re + t) / (1 + (z.re + t) ^ 2 + z.im ^ 2) := by
        funext t; rw [hsq]; simp
      rw [heq, hd.deriv, hsq]; ring
    have hdy_r : dy U.2.1 z = -(k : ℝ) * (1 + ‖z‖ ^ 2 - 2 * z.im ^ 2) / (1 + ‖z‖ ^ 2) ^ 2 := by
      unfold dy; dsimp only [U, stdWitness]
      have hd : HasDerivAt (fun t : ℝ => -(k : ℝ) * (z.im + t) / (1 + z.re ^ 2 + (z.im + t) ^ 2))
          ((-(k : ℝ) * 1 * (1 + z.re ^ 2 + (z.im + 0) ^ 2) -
            (-(k : ℝ) * (z.im + 0)) * (2 * (z.im + 0) * 1)) / (1 + z.re ^ 2 + (z.im + 0) ^ 2) ^ 2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => z.im + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.im
        have h2 : HasDerivAt (fun t : ℝ => 1 + z.re ^ 2 + (z.im + t) ^ 2) (2 * (z.im + 0) * 1) 0 := by
          simpa [pow_one] using ((h1.pow 2).const_add (1 + z.re ^ 2))
        exact (h1.const_mul (-(k : ℝ))).div h2 (by positivity)
      have heq : (fun t : ℝ => -(k : ℝ) * (z + Complex.I * (t : ℂ)).im / (1 + ‖z + Complex.I * (t : ℂ)‖ ^ 2)) =
          fun t : ℝ => -(k : ℝ) * (z.im + t) / (1 + z.re ^ 2 + (z.im + t) ^ 2) := by
        funext t; rw [hsq]; simp
      rw [heq, hd.deriv, hsq]; ring
    rw [magB, hdx_r, hdy_r]
    have hsq' : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq']; ring
  -- Covariant derivatives of `U.1`
  have hcov : ∀ z : ℂ,
      covX U z = (k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ) ∧
      covY U z = Complex.I * (k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ) := by
    intro z
    have hsq : ∀ w : ℂ, 1 + ‖w‖ ^ 2 = 1 + w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hpow_r : ∀ (α : ℝ) (x : ℝ), 0 < x →
        HasDerivAt (fun s : ℝ => s ^ α) (α * x ^ (α - 1)) x := fun α x hx => by
      simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')
    have hα : (1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2) =
        (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) := by
      rw [← Real.rpow_one_add' (by positivity) (by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        linarith)]
      ring_nf
    have hdk : ∀ (d : ℂ) (hd_re : ∀ t : ℝ, (z + d * (t : ℂ)).re = z.re + d.re * t)
        (hd_im : ∀ t : ℝ, (z + d * (t : ℂ)).im = z.im + d.im * t),
        deriv (fun t : ℝ => U.1 (z + d * (t : ℂ))) 0 =
          (k : ℝ) * z ^ (k - 1) * d * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) -
          (k : ℝ) * ((z.re * d.re + z.im * d.im : ℝ) : ℂ) * z ^ k *
            (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ) := by
      intro d hd_re hd_im
      have h1 : HasDerivAt (fun t : ℝ => z + d * (t : ℂ)) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul d).const_add z
      have h2 : HasDerivAt (fun t : ℝ => (z + d * (t : ℂ)) ^ k) ((k : ℂ) * z ^ (k - 1) * d) 0 := by
        have h1' : HasDerivAt (fun t : ℝ => z + d * (t : ℂ)) d 0 := h1
        have hpow : ∀ m : ℕ, HasDerivAt (fun t : ℝ => (z + d * (t : ℂ)) ^ m)
            ((m : ℂ) * z ^ (m - 1) * d) 0 := by
          intro m
          induction m with
          | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
          | succ m ih =>
            have hmul := ih.mul h1'
            have hfeq : (fun t : ℝ => (z + d * (t : ℂ)) ^ (m + 1)) =
                (fun t : ℝ => (z + d * (t : ℂ)) ^ m) * fun t : ℝ => z + d * (t : ℂ) :=
              funext fun t => pow_succ _ m
            rw [hfeq]
            refine hmul.congr_deriv ?_
            simp only [Complex.ofReal_zero, mul_zero, add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            cases m with
            | zero => simp
            | succ m' => rw [Nat.add_sub_cancel, pow_succ]; ring
        exact hpow k
      have h3 : HasDerivAt (fun t : ℝ => 1 + ‖z + d * (t : ℂ)‖ ^ 2) (2 * (z.re * d.re + z.im * d.im)) 0 := by
        have heq : (fun t : ℝ => 1 + ‖z + d * (t : ℂ)‖ ^ 2) =
            fun t : ℝ => 1 + (z.re + d.re * t) ^ 2 + (z.im + d.im * t) ^ 2 := by
          funext t; rw [hsq, hd_re, hd_im]
        rw [heq]
        have ha : HasDerivAt (fun t : ℝ => (z.re + d.re * t) ^ 2) (2 * z.re * d.re) 0 := by
          have hl : HasDerivAt (fun t : ℝ => z.re + d.re * t) d.re 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d.re).const_add z.re
          have hm := (hl.mul hl).congr_deriv
            (show d.re * (z.re + d.re * 0) + (z.re + d.re * 0) * d.re = 2 * z.re * d.re by ring)
          exact hm.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])
        have hb : HasDerivAt (fun t : ℝ => (z.im + d.im * t) ^ 2) (2 * z.im * d.im) 0 := by
          have hl : HasDerivAt (fun t : ℝ => z.im + d.im * t) d.im 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d.im).const_add z.im
          have hm := (hl.mul hl).congr_deriv
            (show d.im * (z.im + d.im * 0) + (z.im + d.im * 0) * d.im = 2 * z.im * d.im by ring)
          exact hm.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])
        exact ((ha.const_add (1 : ℝ)).add hb).congr_deriv (by ring)
      have h4 : HasDerivAt (fun t : ℝ => (((1 + ‖z + d * (t : ℂ)‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ))
          ((((-(k : ℝ) / 2) * (1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) * (2 * (z.re * d.re + z.im * d.im)) : ℝ) : ℂ)) 0 := by
        have hpos_z : (1 + ‖z + d * ((0 : ℝ) : ℂ)‖ ^ 2 : ℝ) ≠ 0 := by positivity
        have hout : HasDerivAt (fun s : ℝ => s ^ (-(k : ℝ) / 2))
            ((-(k : ℝ) / 2) * (1 + ‖z + d * ((0 : ℝ) : ℂ)‖ ^ 2) ^ (-(k : ℝ) / 2 - 1))
            (1 + ‖z + d * ((0 : ℝ) : ℂ)‖ ^ 2) :=
          Real.hasDerivAt_rpow_const (p := -(k : ℝ) / 2) (Or.inl hpos_z)
        have hcomp_r : HasDerivAt ((fun s : ℝ => s ^ (-(k : ℝ) / 2)) ∘ fun t : ℝ => 1 + ‖z + d * (t : ℂ)‖ ^ 2)
            ((-(k : ℝ) / 2) * (1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) * (2 * (z.re * d.re + z.im * d.im))) 0 :=
          (hout.comp (0 : ℝ) h3).congr_deriv (by simp)
        exact hcomp_r.ofReal_comp
      have hprod := h2.mul h4
      have hfeq : (fun t : ℝ => U.1 (z + d * (t : ℂ))) =
          (fun t : ℝ => (z + d * (t : ℂ)) ^ k) * fun t : ℝ => (((1 + ‖z + d * (t : ℂ)‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := rfl
      rw [hfeq, hprod.deriv]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_add]
      ring
    have hz_pow : z ^ k = z ^ (k - 1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hpos_c : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 by positivity)
    constructor
    · unfold covX
      have hd1 := hdk 1 (fun t => by simp) (fun t => by simp)
      simp only [mul_one, Complex.one_re, Complex.one_im, mul_zero, add_zero] at hd1
      rw [show (fun t : ℝ => U.1 (z + (t : ℂ))) = fun t : ℝ => U.1 (z + 1 * (t : ℂ)) by simp, hd1]
      dsimp only [U, stdWitness]
      have hmul_z : (z.re : ℂ) * z - Complex.I * (z.im : ℂ) * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        have hiz : (z.re : ℂ) - Complex.I * (z.im : ℂ) = starRingEnd ℂ z := by apply Complex.ext <;> simp
        calc (z.re : ℂ) * z - Complex.I * (z.im : ℂ) * z = z * starRingEnd ℂ z := by rw [← sub_mul, hiz, mul_comm]
          _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj', Complex.ofReal_pow]
      set E : ℂ := (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ)
      rw [hα, hz_pow]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow] at hpos_c hmul_z ⊢
      field_simp [hpos_c]
      have heq_e : (((1 + ‖z‖ ^ 2) ^ ((-(k : ℝ) - 2) / 2) : ℝ) : ℂ) = E := by
        dsimp only [E]; congr 2; ring
      rw [heq_e]
      linear_combination -(k : ℂ) * z ^ (k - 1) * E * hmul_z
    · unfold covY
      have hd2 := hdk Complex.I (fun t => by simp) (fun t => by simp)
      simp only [Complex.I_re, mul_zero, zero_add, Complex.I_im, mul_one] at hd2
      rw [hd2]; dsimp only [U, stdWitness]
      have hmul_z : Complex.I * (z.re : ℂ) * z + (z.im : ℂ) * z = Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        have hiz : Complex.I * (z.re : ℂ) + (z.im : ℂ) = Complex.I * starRingEnd ℂ z := by apply Complex.ext <;> simp
        calc Complex.I * (z.re : ℂ) * z + (z.im : ℂ) * z = Complex.I * (z * starRingEnd ℂ z) := by
              rw [← add_mul, hiz]; ring
          _ = Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj', Complex.ofReal_pow]
      set E : ℂ := (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ)
      rw [hα, hz_pow]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow] at hpos_c hmul_z ⊢
      field_simp [hpos_c]
      have heq_e : (((1 + ‖z‖ ^ 2) ^ ((-(k : ℝ) - 2) / 2) : ℝ) : ℂ) = E := by
        dsimp only [E]; congr 2; ring
      rw [heq_e]
      linear_combination -(k : ℂ) * z ^ (k - 1) * E * hmul_z
  have hcov_norm : ∀ z : ℂ,
      ‖covX U z‖ ^ 2 = (k : ℝ) ^ 2 * (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2) ∧
      ‖covY U z‖ ^ 2 = (k : ℝ) ^ 2 * (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2) := by
    intro z
    have hrp : ((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1)) ^ 2 = ((1 + ‖z‖ ^ 2) ^ (k + 2))⁻¹ := by
      rw [← Real.rpow_natCast ((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1)) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖z‖ ^ 2),
        show (-(k : ℝ) / 2 - 1) * (2 : ℕ) = -((k + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    obtain ⟨hx, hy⟩ := hcov z
    have h1 : ‖covX U z‖ ^ 2 = (k : ℝ) ^ 2 * (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2) := by
      rw [hx, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg k),
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        mul_pow, mul_pow, hrp, ← div_eq_mul_inv]
      congr 2; rw [← pow_mul, mul_comm (k - 1) 2, pow_mul]
    exact ⟨h1, by rw [hy, show Complex.I * (k : ℝ) * z ^ (k - 1) *
        (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ) = Complex.I * covX U z by rw [hx]; ring,
      norm_mul, Complex.norm_I, one_mul, h1]⟩
  have h1sub : ∀ z : ℂ, 1 - ‖U.1 z‖ ^ 2 = 1 - (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ k := by
    intro z
    dsimp only [U, stdWitness]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      mul_pow, ← Real.rpow_natCast ((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖z‖ ^ 2),
      show (-(k : ℝ) / 2) * (2 : ℕ) = -((k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow]
    field_simp [show (1 + ‖z‖ ^ 2 : ℝ) ^ k ≠ 0 by positivity]
    rw [← pow_mul, mul_comm k 2, pow_mul]
  have h1sub_bd : ∀ z : ℂ, 0 ≤ 1 - ‖U.1 z‖ ^ 2 ∧ 1 - ‖U.1 z‖ ^ 2 ≤ (k : ℝ) / (1 + ‖z‖ ^ 2) := by
    intro z
    have hlt := hlt1 z
    refine ⟨by nlinarith [norm_nonneg (U.1 z)], ?_⟩
    rw [h1sub]
    have hbase : 0 ≤ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ∧ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ≤ 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hgeo : ∀ m : ℕ, 1 - (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ m ≤ (m : ℝ) * (1 - ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        nlinarith [pow_le_one₀ hbase.1 hbase.2 (n := m)]
    have hdiff : 1 - ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) = 1 / (1 + ‖z‖ ^ 2) := by
      field_simp [show (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 by positivity]; ring
    have := hgeo k; rw [hdiff, mul_one_div] at this; exact this
  -- Integrability of `dens ell U` and `degreeDensity U` via radial bound `C / (1 + r^2)^2`
  have hdens_int : Integrable (dens ell U) := by
    have hmeas : AEStronglyMeasurable (dens ell U) volume := by
      have hc1 : Continuous (fun z : ℂ => ‖covX U z‖ ^ 2) := by
        have heq : (fun z => covX U z) = fun z => (k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ) :=
          funext fun z => (hcov z).1
        rw [show (fun z : ℂ => ‖covX U z‖ ^ 2) = fun z => ‖(k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ)‖ ^ 2 from
          funext fun z => by rw [(hcov z).1]]
        exact (continuous_norm.comp ((continuous_const.mul (continuous_id.pow _)).mul
          (Complex.continuous_ofReal.comp ((contDiff_top_rpow_one_add_norm_sq _).continuous)))).pow 2
      have hc2 : Continuous (fun z : ℂ => magB U z ^ 2) := by
        rw [show (fun z : ℂ => magB U z ^ 2) = fun z => (2 * (k : ℝ) / (1 + ‖z‖ ^ 2) ^ 2) ^ 2 from
          funext fun z => by rw [hmagB z]]
        exact (continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
          (fun z => pow_ne_zero 2 (by dsimp; linarith [sq_nonneg ‖z‖]))).pow 2
      have hc3 : Continuous (fun z : ℂ => (1 - ‖U.1 z‖ ^ 2) ^ 2) :=
        (continuous_const.sub ((continuous_norm.comp hok.1.continuous).pow 2)).pow 2
      have hc_eq : dens ell U = fun z => (2 * ‖covX U z‖ ^ 2 + magB U z ^ 2 + ell * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4) / 2 := by
        funext z; unfold dens; rw [(hcov_norm z).1, (hcov_norm z).2]; ring
      rw [hc_eq]
      exact (((continuous_const.mul hc1).add hc2).add ((continuous_const.mul hc3).div_const 4)).div_const 2 |>.aestronglyMeasurable
    let C : ℝ := (2 + 4 + ell / 4) * (k : ℝ) ^ 2 / 2
    have hg_int : IntegrableOn (fun r : ℝ => r * (C / (1 + r ^ 2) ^ 2)) (Ioi 0) :=
      integrableOn_r_div_one_add_sq_sq (by dsimp [C]; positivity)
    refine polar_integrable_of_radial_bound hmeas (by fun_prop) hg_int fun z => ?_
    rw [Real.norm_of_nonneg (dens_nonneg hell U z)]
    have hcx : ‖covX U z‖ ^ 2 ≤ (k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 := by
      rw [(hcov_norm z).1]
      have h1 : (‖z‖ ^ 2) ^ (k - 1) ≤ (1 + ‖z‖ ^ 2) ^ (k - 1) :=
        pow_le_pow_left₀ (sq_nonneg _) (by linarith) (k - 1)
      calc (k : ℝ) ^ 2 * (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2)
          ≤ (k : ℝ) ^ 2 * (1 + ‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2) := by gcongr
        _ = (k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 3 := by
            rw [show k + 2 = (k - 1) + 3 by omega, pow_add]
            field_simp [show (1 + ‖z‖ ^ 2 : ℝ) ^ (k - 1) ≠ 0 by positivity]
        _ ≤ (k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 := by
            apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖z‖]) (by decide)
    have hB2 : magB U z ^ 2 ≤ 4 * (k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 := by
      rw [hmagB]
      calc (2 * (k : ℝ) / (1 + ‖z‖ ^ 2) ^ 2) ^ 2
          = 4 * (k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 4 := by rw [div_pow, mul_pow, ← pow_mul]; norm_num
        _ ≤ 4 * (k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖z‖]) (by decide)
    have hP2 : (1 - ‖U.1 z‖ ^ 2) ^ 2 ≤ (k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 := by
      have hp := h1sub_bd z
      simpa [div_pow] using pow_le_pow_left₀ hp.1 hp.2 2
    unfold dens; rw [(hcov_norm z).2, ← (hcov_norm z).1]
    have hc_eq : C / (1 + ‖z‖ ^ 2) ^ 2 =
        (2 * ((k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2) + 4 * (k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 +
          ell * ((k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2) / 4) / 2 := by dsimp [C]; ring
    rw [hc_eq]
    have he2 : ell * (1 - ‖U.1 z‖ ^ 2) ^ 2 ≤ ell * ((k : ℝ) ^ 2 / (1 + ‖z‖ ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hP2 hell
    linarith
  -- Exact degree density formula: `degreeDensity U z = (k / π) * (1 + ‖z‖^2)^{-2} * (1 + (k - 1) * ...)`
  have hdd_eq : ∀ z : ℂ, degreeDensity U z =
      (k : ℝ) / Real.pi * ((1 - (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ k) / (1 + ‖z‖ ^ 2) ^ 2 +
        (k : ℝ) * (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2)) := by
    intro z
    have htr : trunc U = U.1 := funext fun w => by unfold trunc; exact ite_eq_left (hlt1 w).le
    have hdx_eq : dxT U z = covX U z := by unfold dxT covX; rw [htr]
    have hdy_eq : dyT U z = covY U z := by unfold dyT covY; rw [htr]
    unfold degreeDensity
    rw [hdx_eq, hdy_eq, htr, hmagB, h1sub, (hcov z).1, (hcov z).2]
    have him : (starRingEnd ℂ ((k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ)) *
        (Complex.I * (k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ))).im =
        (k : ℝ) ^ 2 * (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2) := by
      have hfactor : starRingEnd ℂ ((k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ)) *
          (Complex.I * (k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ)) =
          Complex.I * ((‖covX U z‖ ^ 2 : ℝ) : ℂ) := by
        rw [← (hcov z).1]
        have h1 : Complex.I * (k : ℝ) * z ^ (k - 1) * (((1 + ‖z‖ ^ 2) ^ (-(k : ℝ) / 2 - 1) : ℝ) : ℂ) =
            Complex.I * covX U z := by rw [(hcov z).1]; ring
        rw [h1, show starRingEnd ℂ (covX U z) * (Complex.I * covX U z) =
            Complex.I * (covX U z * starRingEnd ℂ (covX U z)) by ring, Complex.mul_conj', Complex.ofReal_pow]
      rw [hfactor, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re, (hcov_norm z).1]
    rw [him]
    field_simp [Real.pi_pos.ne']
  have hdd_nn : ∀ z : ℂ, 0 ≤ degreeDensity U z := fun z => by
    rw [hdd_eq]
    have h1 : (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    positivity
  have hdd_int : Integrable (degreeDensity U) := by
    have hmeas : AEStronglyMeasurable (degreeDensity U) volume := by
      rw [show degreeDensity U = _ from funext hdd_eq]
      exact (continuous_const.mul
        (((continuous_const.sub (((continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2))
            (fun z => by dsimp; linarith [sq_nonneg ‖z‖])).pow k)).div
          ((continuous_const.add (continuous_norm.pow 2)).pow 2) (fun z => pow_ne_zero 2 (by dsimp; linarith [sq_nonneg ‖z‖]))).add
         ((continuous_const.mul ((continuous_norm.pow 2).pow (k - 1))).div
          ((continuous_const.add (continuous_norm.pow 2)).pow (k + 2)) (fun z => pow_ne_zero (k + 2) (by dsimp; linarith [sq_nonneg ‖z‖]))))).aestronglyMeasurable
    let C : ℝ := (k : ℝ) * (1 + (k : ℝ)) / Real.pi
    have hg_int : IntegrableOn (fun r : ℝ => r * (C / (1 + r ^ 2) ^ 2)) (Ioi 0) :=
      integrableOn_r_div_one_add_sq_sq (by dsimp [C]; positivity)
    refine polar_integrable_of_radial_bound hmeas (by fun_prop) hg_int fun z => ?_
    rw [Real.norm_of_nonneg (hdd_nn z), hdd_eq]
    have h1 : 1 - (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ k ≤ 1 := by
      have : (0 : ℝ) ≤ (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ k := by positivity
      linarith
    have h2 : (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2) ≤ 1 / (1 + ‖z‖ ^ 2) ^ 2 := by
      calc (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2)
          ≤ (1 + ‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2) := by gcongr; linarith
        _ = 1 / (1 + ‖z‖ ^ 2) ^ 3 := by
            rw [show k + 2 = (k - 1) + 3 by omega, pow_add]
            field_simp [show (1 + ‖z‖ ^ 2 : ℝ) ^ (k - 1) ≠ 0 by positivity]
        _ ≤ 1 / (1 + ‖z‖ ^ 2) ^ 2 := by
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖z‖]) (by decide)
    have hterm1 : (1 - (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ k) / (1 + ‖z‖ ^ 2) ^ 2 ≤ 1 / (1 + ‖z‖ ^ 2) ^ 2 := by
      gcongr
    have hterm2 : (k : ℝ) * (‖z‖ ^ 2) ^ (k - 1) / (1 + ‖z‖ ^ 2) ^ (k + 2) ≤ (k : ℝ) / (1 + ‖z‖ ^ 2) ^ 2 := by
      rw [mul_div_assoc, show (k : ℝ) / (1 + ‖z‖ ^ 2) ^ 2 = (k : ℝ) * (1 / (1 + ‖z‖ ^ 2) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
    have hC_eq : C / (1 + ‖z‖ ^ 2) ^ 2 = (k : ℝ) / Real.pi * (1 / (1 + ‖z‖ ^ 2) ^ 2 + (k : ℝ) / (1 + ‖z‖ ^ 2) ^ 2) := by
      dsimp [C]; ring
    rw [hC_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
  have hdeg : deg U = (k : ℝ) := by
    unfold deg
    rw [polar_integral_eq hdd_int]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi), degreeDensity U ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        2 * (k : ℝ) * r * ((1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 +
          (k : ℝ) * (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2)) := by
      intro r hr
      change 0 < r at hr
      have hc : ∀ θ : ℝ, degreeDensity U ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (k : ℝ) / Real.pi * ((1 - (r ^ 2 / (1 + r ^ 2)) ^ k) / (1 + r ^ 2) ^ 2 +
            (k : ℝ) * (r ^ 2) ^ (k - 1) / (1 + r ^ 2) ^ (k + 2)) := fun θ => by
        rw [hdd_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      simp_rw [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [Real.pi_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    exact stdWitness_deg_radial_int hk
  exact ⟨U, hok, hrad, hdens_int, hdd_int, hdeg, rfl⟩

lemma radSet_nonempty {ell : ℝ} (hell : 0 ≤ ell) {n : ℤ} (hn : 0 < n) :
    (radSet ell n).Nonempty := by
  lift n to ℕ using hn.le
  exact ⟨en ell (stdWitness n), stdWitness_mem_radSet hell (by exact_mod_cast hn)⟩

/-! ### Smooth (`C^∞ = WithTop.some (⊤ : WithTop ℕ)`) classes -/

def okS (U : Field) : Prop :=
  ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.1 ∧
  ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.1 ∧
  ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.2

def radialS (n : ℤ) (U : Field) : Prop :=
  ∃ f a : ℝ → ℝ, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f ∧
    ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a ∧
    (∀ z : ℂ, U.1 z = (f ‖z‖ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Complex.arg z : ℂ))) ∧
    (∀ z : ℂ, z ≠ 0 → U.2.1 z = -a ‖z‖ * z.im / (‖z‖ ^ 2) ∧ U.2.2 z = a ‖z‖ * z.re / (‖z‖ ^ 2))

def allSetS (ell : ℝ) (n : ℤ) : Set ℝ :=
  {e : ℝ | ∃ U : Field, okS U ∧ Integrable (dens ell U) ∧ Integrable (degreeDensity U) ∧
    deg U = (n : ℝ) ∧ en ell U = e}

def radSetS (ell : ℝ) (n : ℤ) : Set ℝ :=
  {e : ℝ | ∃ U : Field, okS U ∧ radialS n U ∧ Integrable (dens ell U) ∧
    Integrable (degreeDensity U) ∧ deg U = (n : ℝ) ∧ en ell U = e}

def allInfS (ell : ℝ) (n : ℤ) : ℝ := sInf (allSetS ell n)
def radInfS (ell : ℝ) (n : ℤ) : ℝ := sInf (radSetS ell n)

lemma ok_to_okS {U : Field} (h : ok U) : okS U :=
  ⟨h.1.of_le le_top, h.2.1.of_le le_top, h.2.2.of_le le_top⟩

lemma radial_to_radialS {n : ℤ} {U : Field} (h : radial n U) : radialS n U := by
  obtain ⟨f, a, hf, ha, h1, h2⟩ := h
  exact ⟨f, a, hf.of_le le_top, ha.of_le le_top, h1, h2⟩

lemma allSetS_bddBelow {ell : ℝ} (hell : 0 ≤ ell) (n : ℤ) : BddBelow (allSetS ell n) :=
  ⟨0, fun _ ⟨U, _, _, _, _, he⟩ => he ▸ integral_nonneg (dens_nonneg hell U)⟩

lemma radSet_subset_radSetS (ell : ℝ) (n : ℤ) : radSet ell n ⊆ radSetS ell n :=
  fun _ ⟨U, hok, hrad, h1, h2, h3, h4⟩ => ⟨U, ok_to_okS hok, radial_to_radialS hrad, h1, h2, h3, h4⟩

lemma radSetS_subset_allSetS (ell : ℝ) (n : ℤ) : radSetS ell n ⊆ allSetS ell n :=
  fun _ ⟨U, hok, _, h1, h2, h3, h4⟩ => ⟨U, hok, h1, h2, h3, h4⟩

lemma radSetS_nonempty {ell : ℝ} (hell : 0 ≤ ell) {n : ℤ} (hn : 0 < n) :
    (radSetS ell n).Nonempty :=
  (radSet_nonempty hell hn).mono (radSet_subset_radSetS ell n)

lemma allInfS_le_radInfS {ell : ℝ} (hell : 0 ≤ ell) {n : ℤ} (hne : (radSetS ell n).Nonempty) :
    allInfS ell n ≤ radInfS ell n :=
  csInf_le_csInf (allSetS_bddBelow hell n) hne (radSetS_subset_allSetS ell n)

lemma radInfS_le_radInf {ell : ℝ} (hell : 0 ≤ ell) {n : ℤ} (hn : 0 < n) :
    radInfS ell n ≤ radInf ell n :=
  csInf_le_csInf ((allSetS_bddBelow hell n).mono (radSetS_subset_allSetS ell n))
    (radSet_nonempty hell hn) (radSet_subset_radSetS ell n)

end GeoSmoothTypeOne
