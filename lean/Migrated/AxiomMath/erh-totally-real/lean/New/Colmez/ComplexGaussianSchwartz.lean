import Mathlib
import New.Colmez.GaussianSchwartz

/-!
# Diagonal Gaussians with complex parameters are Schwartz functions

For `c : ι → ℂ` with `Re (c i) > 0` the function `x ↦ exp(-∑ i, c i · x i²)` on the Euclidean
space `ℝ^ι` is a Schwartz function (`complexGaussian c hc`, `complexGaussian_apply`): it is the
real Gaussian `exp(-π ‖A x‖²)` (`gaussianSchwartz`, composed with the diagonal linear equivalence
`A = diag(√(Re c i / π))`) times the function `exp(-i ∑ Im (c i) x i²)`, which has temperate
growth (`Complex.hasTemperateGrowth_exp_mul_I` composed with a quadratic polynomial).

Consumer: Poisson summation for the theta series of Yuan–Zhang §6.1 — the archimedean factor of a
vector of the Weil representation is `∏_v exp(-a_v q_v(x_v))` with complex `a_v`, `Re a_v > 0`
(the `SL₂(ℝ)`-orbit of the standard Gaussian), and `Poisson.lattice_poisson_summation` is stated
for Schwartz functions.
-/

noncomputable section

namespace ERH.Colmez.Poisson

open Real Complex

open scoped SchwartzMap

variable {ι : Type*} [Fintype ι]

/-- The diagonal linear equivalence `x ↦ (ρ i · x i)` of the Euclidean space `ℝ^ι`. -/
def diagScale (ρ : ι → ℝ) (hρ : ∀ i, ρ i ≠ 0) : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).trans
    ((ContinuousLinearEquiv.piCongrRight fun i ↦
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (ρ i) (hρ i))).trans
        (EuclideanSpace.equiv ι ℝ).symm)

omit [Fintype ι] in
lemma diagScale_apply (ρ : ι → ℝ) (hρ : ∀ i, ρ i ≠ 0) (x : EuclideanSpace ℝ ι) (i : ι) :
    diagScale ρ hρ x i = x i * ρ i := rfl

lemma norm_sq_diagScale (ρ : ι → ℝ) (hρ : ∀ i, ρ i ≠ 0) (x : EuclideanSpace ℝ ι) :
    ‖diagScale ρ hρ x‖ ^ 2 = ∑ i, ρ i ^ 2 * x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagScale_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- The oscillating factor `exp(-i ∑ t i · x i²)` has temperate growth. -/
lemma hasTemperateGrowth_osc (t : ι → ℝ) :
    (fun x : EuclideanSpace ℝ ι ↦ cexp ((-∑ i, t i * x i ^ 2 : ℝ) * I)).HasTemperateGrowth := by
  have hcoord : ∀ i, (fun x : EuclideanSpace ℝ ι ↦ x i).HasTemperateGrowth := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasTemperateGrowth
  have hP : (fun x : EuclideanSpace ℝ ι ↦ -∑ i, t i * x i ^ 2).HasTemperateGrowth := by
    fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hP

/-- **The diagonal Gaussian `x ↦ exp(-∑ c i · x i²)`, `Re (c i) > 0`, as a Schwartz function.** -/
def complexGaussian (c : ι → ℂ) (hc : ∀ i, 0 < (c i).re) : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ ι ↦ cexp ((-∑ i, (c i).im * x i ^ 2 : ℝ) * I))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (diagScale (fun i ↦ Real.sqrt ((c i).re / π))
        (fun i ↦ (Real.sqrt_pos.2 (div_pos (hc i) Real.pi_pos)).ne'))
      (gaussianSchwartz (EuclideanSpace ℝ ι)))

theorem complexGaussian_apply (c : ι → ℂ) (hc : ∀ i, 0 < (c i).re) (x : EuclideanSpace ℝ ι) :
    complexGaussian c hc x = cexp (-∑ i, c i * (x i : ℂ) ^ 2) := by
  rw [complexGaussian, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_osc _),
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, gaussianSchwartz_apply,
    norm_sq_diagScale, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have h1 : ∀ i, Real.sqrt ((c i).re / π) ^ 2 = (c i).re / π := fun i ↦
    Real.sq_sqrt (div_pos (hc i) Real.pi_pos).le
  simp_rw [h1]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h2 : -π * ∑ i, (c i).re / π * x i ^ 2 = -∑ i, (c i).re * x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  rw [h2]
  push_cast
  rw [neg_mul, Finset.sum_mul, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← Complex.re_add_im (c i)]
  ring

open scoped FourierTransform RealInnerProductSpace in
/-- **The Fourier transform of a diagonal complex Gaussian**:
`𝓕(exp(-∑ c i x i²))(μ) = ∏ i, (π / c i)^(1/2) · exp(-π² μ i² / c i)`. -/
theorem fourier_complexGaussian (c : ι → ℂ) (hc : ∀ i, 0 < (c i).re) (μ : EuclideanSpace ℝ ι) :
    𝓕 (complexGaussian c hc : EuclideanSpace ℝ ι → ℂ) μ =
      ∏ i, (π / c i) ^ (1 / 2 : ℂ) * cexp (-(π ^ 2 * (μ i : ℂ) ^ 2) / c i) := by
  have hc0 : ∀ i, c i ≠ 0 := fun i h ↦ by
    have := hc i
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this
  rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hint : ∀ v : ι → ℝ,
      cexp ((↑(-2 * π * ⟪(MeasurableEquiv.toLp 2 (ι → ℝ)) v, μ⟫) : ℂ) * I) •
          complexGaussian c hc ((MeasurableEquiv.toLp 2 (ι → ℝ)) v) =
        cexp (-∑ i, c i * (v i : ℂ) ^ 2 + ∑ i, (-(2 * π * I * (μ i : ℂ))) * v i) := by
    intro v
    rw [complexGaussian_apply, smul_eq_mul, ← Complex.exp_add, add_comm]
    congr 2
    have hinner : ⟪(MeasurableEquiv.toLp 2 (ι → ℝ)) v, μ⟫ = ∑ i, v i * μ i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact mul_comm _ _
    rw [hinner]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hint)).trans ?_
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have h1 : (-(2 * (π : ℂ) * I * (μ i : ℂ))) ^ 2 = -(4 * ((π : ℂ) ^ 2 * (μ i : ℂ) ^ 2)) := by
    linear_combination (4 * (π : ℂ) ^ 2 * (μ i : ℂ) ^ 2) * hI
  rw [h1, neg_div, neg_div, mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]

end ERH.Colmez.Poisson
