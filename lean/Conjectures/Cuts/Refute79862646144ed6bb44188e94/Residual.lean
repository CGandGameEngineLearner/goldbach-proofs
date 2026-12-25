import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Variance and simultaneous bounds for a residual Gaussian field

We work under a fixed law, which can be the conditional law after a local
set has been specified. No construction of that law or of first passage
sets is asserted. The variance estimate uses a Dirichlet representation
on a dense set of smooth tests. The grid argument does not use independence
of the samples.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace ENNReal NNReal Topology

namespace Peres.Residual

section Dual

variable {α H : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem toLp_pair {f k : α → ℝ} (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    ⟪hf.toLp f, hk.toLp k⟫ = ∫ x, f x * k x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with x hx hy
  simp only [hx, hy, RCLike.inner_apply', conj_trivial]

theorem integral_cauchy_sq {f k : α → ℝ} (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    (∫ x, f x * k x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, k x ^ 2 ∂μ := by
  simpa only [toLp_pair hf hk, toLp_pair hf hf, toLp_pair hk hk, sq] using
    real_inner_mul_inner_self_le (hf.toLp f) (hk.toLp k)

/-- A weighted test-function estimate on a dense set suffices for the
norm bound on the Riesz representative. Here the two weights cancel in
the pairing, as for the factors f/|z| and |z|k in polar coordinates. -/
theorem dual_estimate {s : Set H} (hs : Dense s) {w : H → α → ℝ} {k : α → ℝ} {g : H}
    {A : ℝ} (hA : 0 ≤ A) (hk : MemLp k 2 μ)
    (hw : ∀ u ∈ s, MemLp (w u) 2 μ)
    (hp : ∀ u ∈ s, (∫ x, w u x ^ 2 ∂μ) ≤ A * ‖u‖ ^ 2)
    (hpair : ∀ u ∈ s, ⟪u, g⟫ = ∫ x, w u x * k x ∂μ) :
    ‖g‖ ^ 2 ≤ A * ∫ x, k x ^ 2 ∂μ := by
  let Q : ℝ := ∫ x, k x ^ 2 ∂μ
  have hQ : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  have incl : s ⊆ {u | ⟪u, g⟫ ^ 2 ≤ A * Q * ‖u‖ ^ 2} := by
    intro u hu
    change ⟪u, g⟫ ^ 2 ≤ _
    rw [hpair u hu]
    exact (integral_cauchy_sq (hw u hu) hk).trans
      ((mul_le_mul_of_nonneg_right (hp u hu) hQ).trans_eq (by ring))
  have closed : IsClosed {u : H | ⟪u, g⟫ ^ 2 ≤ A * Q * ‖u‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have at_g : ⟪g, g⟫ ^ 2 ≤ A * Q * ‖g‖ ^ 2 := closure_minimal incl closed (hs g)
  by_cases hg : g = 0
  · rw [hg, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hA hQ
  rw [real_inner_self_eq_norm_sq, sq (‖g‖ ^ 2)] at at_g
  exact le_of_mul_le_mul_right at_g (pow_pos (norm_pos_iff.mpr hg) _)

end Dual

section Gram

private theorem geometric_row (n : ℕ) :
    (∑ i ∈ Finset.range n, ((1 : ℝ) / 4) ^ (n - i)) ≤ 1 / 3 := by
  calc
    _ = (∑ i ∈ Finset.range n, ((1 : ℝ) / 4) ^ (n - 1 - i)) * (1 / 4) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt := Finset.mem_range.mp hi
      rw [← pow_succ, show n - 1 - i + 1 = n - i by omega]
    _ = (((1 / 4 : ℝ) ^ n - 1) / (1 / 4 - 1)) * (1 / 4) := by
      rw [Finset.sum_range_reflect (fun i ↦ ((1 : ℝ) / 4) ^ i),
        geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    _ = 1 / 3 - (1 / 4 : ℝ) ^ n / 3 := by ring
    _ ≤ 1 / 3 := sub_le_self _ (by positivity)

/-- Both off-diagonal triangles together cost at most two thirds of
the bound for the diagonal. -/
theorem gram_sum {B : ℝ} (hB : 0 ≤ B) {G : ℕ → ℕ → ℝ}
    (hsym : ∀ i j, G i j = G j i) (n : ℕ)
    (hov : ∀ i j, i ≤ j → j < n → G i j ≤ B * (1 / 4) ^ (j - i)) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G i j) ≤ (5 / 3) * B * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : (∑ i ∈ Finset.range n, G i n) ≤ B * (1 / 3) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric_row n) hB)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ hov i n (Finset.mem_range.mp hi).le n.lt_succ_self
    have hdiag : G n n ≤ B := by simpa using hov n n le_rfl n.lt_succ_self
    have hcol : (∑ i ∈ Finset.range n, G n i) ≤ B * (1 / 3) := by
      simpa only [hsym n] using hrow
    have hprev := ih (fun i j hij hj ↦ hov i j hij (by omega))
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Nat.cast_succ]
    linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The logarithmic average of the weighted kernels. -/
noncomputable def average (n : ℕ) (K : ℕ → α → ℝ) (x : α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K i x

theorem average_memLp {n : ℕ} {K : ℕ → α → ℝ} (hk : ∀ i < n, MemLp (K i) 2 μ) :
    MemLp (average n K) 2 μ :=
  (memLp_finsetSum (Finset.range n) (fun i hi ↦ hk i (Finset.mem_range.mp hi))).const_mul _

theorem average_energy {n : ℕ} (hn : 0 < n) {K : ℕ → α → ℝ}
    (hk : ∀ i < n, MemLp (K i) 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hov : ∀ i j, i ≤ j → j < n →
      (∫ x, K i x * K j x ∂μ) ≤ B * (1 / 4) ^ (j - i)) :
    (∫ x, average n K x ^ 2 ∂μ) ≤ (5 / 3) * B / n := by
  have hint : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      Integrable (fun x ↦ K i x * K j x) μ := fun i hi j hj ↦
    (hk i (Finset.mem_range.mp hi)).integrable_mul (hk j (Finset.mem_range.mp hj))
  have expand : (∫ x, (∑ i ∈ Finset.range n, K i x) ^ 2 ∂μ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∫ x, K i x * K j x ∂μ := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i hi ↦ integrable_finsetSum _ (hint i hi))]
    exact Finset.sum_congr rfl fun i hi ↦ integral_finsetSum _ (hint i hi)
  simp only [average, mul_pow, integral_const_mul, expand]
  refine le_trans (mul_le_mul_of_nonneg_left
    (gram_sum hB (G := fun i j ↦ ∫ x, K i x * K j x ∂μ)
      (fun i j ↦ by simp only [mul_comm]) n hov) (sq_nonneg _)) ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact le_of_eq (by field_simp)

end Gram

section Windows

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
  {d : α → ℝ} {ρ : ℕ → α → ℝ} {R M : ℝ}

/-- A window of n averaging kernels. The distance d is measured from a
zero of the tests. The support radius doubles to allow an off-centre mesh
point at distance at most the smallest radius. No lower kernel bound,
radial symmetry or differentiability assumption is needed. -/
structure Window (μ : Measure α) (n : ℕ) (d : α → ℝ)
    (ρ : ℕ → α → ℝ) (R M : ℝ) : Prop where
  radius_pos : 0 < R
  bound_nonneg : 0 ≤ M
  distance_measurable : Measurable d
  nonneg : ∀ i < n, ∀ x, 0 ≤ ρ i x
  integrable : ∀ i < n, Integrable (ρ i) μ
  mass : ∀ i < n, (∫ x, ρ i x ∂μ) = 1
  height : ∀ i < n, ∀ x, ρ i x ≤ M / (R * (1 / 2) ^ i) ^ 2
  near : ∀ i < n, ∀ x, ρ i x ≠ 0 → |d x| ≤ 2 * (R * (1 / 2) ^ i)

noncomputable def weighted (d : α → ℝ) (ρ : ℕ → α → ℝ) (i : ℕ) (x : α) :=
  d x * ρ i x

private theorem radius_ratio {i j : ℕ} (hij : i ≤ j) (R : ℝ) :
    (R * (1 / 2 : ℝ) ^ j) ^ 2 = (R * (1 / 2 : ℝ) ^ i) ^ 2 * (1 / 4) ^ (j - i) := by
  calc
    _ = (R * (1 / 2 : ℝ) ^ i * (1 / 2) ^ (j - i)) ^ 2 := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hij]
    _ = _ := by
      rw [mul_pow, ← pow_mul, mul_comm (j - i) 2, pow_mul]
      norm_num

theorem Window.pointwise (h : Window μ n d ρ R M) {i j : ℕ} (hij : i ≤ j)
    (hj : j < n) (x : α) :
    weighted d ρ i x * weighted d ρ j x ≤ 4 * M * (1 / 4) ^ (j - i) * ρ j x := by
  by_cases hz : ρ j x = 0
  · simp [weighted, hz]
  have hi := lt_of_le_of_lt hij hj
  have hR := h.radius_pos
  have hd : d x ^ 2 ≤ (2 * (R * (1 / 2) ^ j)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.near j hj x hz) _
  calc
    _ = d x ^ 2 * ρ i x * ρ j x := by unfold weighted; ring
    _ ≤ (2 * (R * (1 / 2) ^ j)) ^ 2 * (M / (R * (1 / 2) ^ i) ^ 2) * ρ j x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hd (h.height i hi x) (h.nonneg i hi x) (sq_nonneg _)) (h.nonneg j hj x)
    _ = _ := by rw [mul_pow, radius_ratio hij]; field_simp; ring

theorem Window.memLp (h : Window μ n d ρ R M) (i : ℕ) (hi : i < n) :
    MemLp (weighted d ρ i) 2 μ := by
  have hm : AEStronglyMeasurable (weighted d ρ i) μ :=
    h.distance_measurable.aestronglyMeasurable.mul (h.integrable i hi).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine ((h.integrable i hi).const_mul (4 * M)).mono' (hm.pow 2) ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [Nat.sub_self, pow_zero, mul_one, sq] using h.pointwise (le_refl i) hi x

theorem Window.overlap (h : Window μ n d ρ R M) (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    (∫ x, weighted d ρ i x * weighted d ρ j x ∂μ) ≤ 4 * M * (1 / 4) ^ (j - i) := by
  have hi := lt_of_le_of_lt hij hj
  calc
    _ ≤ ∫ x, 4 * M * (1 / 4) ^ (j - i) * ρ j x ∂μ :=
      integral_mono ((h.memLp i hi).integrable_mul (h.memLp j hj))
        ((h.integrable j hj).const_mul _) (h.pointwise hij hj)
    _ = _ := by rw [integral_const_mul, h.mass j hj, mul_one]

/-- The weighted square integral of an n-scale smoothed kernel is at
most (20 M / 3) / n, uniformly in the starting radius. -/
theorem Window.energy (h : Window μ n d ρ R M) (hn : 0 < n) :
    (∫ x, average n (weighted d ρ) x ^ 2 ∂μ) ≤ (20 * M / 3) / n := by
  exact (average_energy hn h.memLp (mul_nonneg (by norm_num) h.bound_nonneg)
    h.overlap).trans_eq (by ring)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a Gaussian field whose pairing has the stated Dirichlet
representative, the squared norm here is its conditional variance. -/
theorem Window.variance (h : Window μ n d ρ R M) (hn : 0 < n)
    {s : Set H} (hs : Dense s) {w : H → α → ℝ} {g : H} {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ u ∈ s, MemLp (w u) 2 μ)
    (hp : ∀ u ∈ s, (∫ x, w u x ^ 2 ∂μ) ≤ A * ‖u‖ ^ 2)
    (hpair : ∀ u ∈ s, ⟪u, g⟫ = ∫ x, w u x * average n (weighted d ρ) x ∂μ) :
    ‖g‖ ^ 2 ≤ (20 * A * M / 3) / n := by
  exact (dual_estimate hs hA (average_memLp h.memLp) hw hp hpair).trans
    ((mul_le_mul_of_nonneg_left (h.energy hn) hA).trans_eq (by ring))

end Windows

section Angular

/-- A zero anywhere on a closed interval gives this one-dimensional
Poincaré inequality. This includes a zero at either endpoint. -/
theorem interval_poincare {u v : ℝ → ℝ} {a b : ℝ}
    (hv : Continuous v) (hu : ∀ t, HasDerivAt u (v t) t)
    (hzero : ∃ t ∈ Icc a b, u t = 0) :
    (∫ t in Ioo a b, u t ^ 2) ≤ (b - a) ^ 2 * ∫ t in Ioo a b, v t ^ 2 := by
  obtain ⟨t, ht, hz⟩ := hzero
  have hab : a ≤ b := ht.1.trans ht.2
  have mI : volume.real (Icc a b) = b - a := by
    rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab)]
  have hu' : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hpoint (x) (hx : x ∈ Icc a b) : ‖u x‖ ≤ ∫ y in Icc a b, ‖v y‖ := by
    have heq : (∫ y in t..x, v y) = u x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hu y)
        (hv.intervalIntegrable t x)).trans (by rw [hz, sub_zero])
    rw [← heq]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact setIntegral_mono_set hv.norm.integrableOn_Icc (ae_of_all _ fun _ ↦ norm_nonneg _)
      (ae_of_all _ fun _ h ↦ uIcc_subset_Icc ht hx (uIoc_subset_uIcc h))
  have hv2 : MemLp (fun t ↦ ‖v t‖) 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq hv.norm.aestronglyMeasurable).2 (hv.norm.pow 2).integrableOn_Icc
  have hone : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Icc a b)) := memLp_const 1
  have hc : (∫ t in Icc a b, ‖v t‖) ^ 2 ≤ (b - a) * ∫ t in Icc a b, v t ^ 2 := by
    simpa only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, Real.norm_eq_abs,
      sq_abs, mI] using integral_cauchy_sq hone hv2
  rw [← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
  calc
    _ ≤ ∫ _ in Icc a b, (b - a) * ∫ t in Icc a b, v t ^ 2 := by
      refine setIntegral_mono_on (hu'.pow 2).integrableOn_Icc (integrableOn_const measure_Icc_lt_top.ne)
        measurableSet_Icc fun x hx ↦ ?_
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hpoint x hx) 2).trans hc
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mI, sq, mul_assoc]


/-- Apply the angular estimate to f/r along a circle. The norm of the
angular tangent is r, which cancels this denominator. -/
theorem circle_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r)
    (hzero : ∃ z : ℂ, ‖z‖ = r ∧ f z = 0) :
    (∫ t in Ioo (-π) π, (f (circleMap 0 r t) / r) ^ 2) ≤
      (4 * π ^ 2) * ∫ t in Ioo (-π) π, ‖fderiv ℝ f (circleMap 0 r t)‖ ^ 2 := by
  let γ := circleMap 0 r
  let v : ℝ → ℝ := fun t ↦ (fderiv ℝ f (γ t)) (γ t * Complex.I) / r
  have cg : Continuous γ := continuous_circleMap 0 r
  have cd := (hf.continuous_fderiv (by simp)).comp cg
  have cv : Continuous v :=
    (cd.clm_apply (cg.mul continuous_const)).div_const r
  have hu (t) : HasDerivAt (fun y ↦ f (γ y) / r) (v t) t :=
    (((hf.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_circleMap 0 r t)).div_const _
  have hz : ∃ t ∈ Icc (-π) π, f (γ t) / r = 0 := by
    obtain ⟨z, hzr, hz⟩ := hzero
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    simp only [γ, ← hzr, circleMap_zero_norm_arg, hz, zero_div]
  refine (interval_poincare cv hu hz).trans ?_
  rw [show (π - -π) ^ 2 = 4 * π ^ 2 by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
  refine integral_mono (cv.pow 2).integrableOn_Icc (cd.norm.pow 2).integrableOn_Icc ?_
  intro t
  have hnorm : ‖γ t * Complex.I‖ = r := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr]
  have hv : ‖v t‖ ≤ ‖fderiv ℝ f (γ t)‖ := by
    rw [show v t = (fderiv ℝ f (γ t)) (γ t * Complex.I) / r from rfl,
      norm_div, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]
    exact ((fderiv ℝ f (γ t)).le_opNorm _).trans_eq (by rw [hnorm])
  change v t ^ 2 ≤ _
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

private theorem polar_lintegral {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      ∫⁻ t in Ioo (-π) π, F (circleMap 0 r t) := by
  have hp (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp only [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have mc : Measurable (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
    simp only [circleMap_zero]
    fun_prop
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  simp only [hp, smul_eq_mul]
  rw [lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * F (circleMap 0 p.1 p.2))
    ((measurable_fst.ennreal_ofReal.mul (hF.comp mc)).aemeasurable)]
  exact lintegral_congr fun r ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem circular_lintegral {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r)
    (hzero : ∃ z : ℂ, ‖z‖ = r ∧ f z = 0) :
    (∫⁻ t in Ioo (-π) π, ENNReal.ofReal ((f (circleMap 0 r t) / r) ^ 2)) ≤
      ENNReal.ofReal (4 * π ^ 2) *
        ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (‖fderiv ℝ f (circleMap 0 r t)‖ ^ 2) := by
  have hc := continuous_circleMap 0 r
  have hi : IntegrableOn (fun t ↦ (f (circleMap 0 r t) / r) ^ 2) (Ioo (-π) π) :=
    (((hf.continuous.comp hc).div_const r).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (fun t ↦ ‖fderiv ℝ f (circleMap 0 r t)‖ ^ 2) (Ioo (-π) π) :=
    (((hf.continuous_fderiv (by simp)).comp hc).norm.pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have h := ENNReal.ofReal_le_ofReal (circle_poincare hf hr hzero)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun _ ↦ sq_nonneg _)] at h
  exact h

/-- The singular weight is treated as a nonnegative integral. Thus
square integrability near the origin is a consequence of the estimate. -/
theorem angular_lintegral {D : ℝ} {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hzero : ∀ r : ℝ, 0 < r → r < D → ∃ z : ℂ, ‖z‖ = r ∧ f z = 0) :
    (∫⁻ z in Metric.ball (0 : ℂ) D, ENNReal.ofReal ((f z / ‖z‖) ^ 2)) ≤
      ENNReal.ofReal (4 * π ^ 2) * ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  have m1 : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((f z / ‖z‖) ^ 2)) := by
    have := hf.continuous
    fun_prop
  have m2 : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) :=
    ((hf.continuous_fderiv (by simp)).norm.pow 2).measurable.ennreal_ofReal
  rw [← lintegral_indicator measurableSet_ball, polar_lintegral (m1.indicator measurableSet_ball),
    polar_lintegral m2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
  have hr' : 0 < r := hr
  by_cases hD : r < D
  · have hm (t : ℝ) : circleMap 0 r t ∈ Metric.ball 0 D := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr'] using hD
    simp only [Set.indicator_of_mem (hm _), norm_circleMap_zero, abs_of_pos hr']
    rw [mul_left_comm (ENNReal.ofReal (4 * π ^ 2))]
    exact mul_le_mul_of_nonneg_left (circular_lintegral hf hr' (hzero r hr' hD)) bot_le
  · have hm (t : ℝ) : circleMap 0 r t ∉ Metric.ball 0 D := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr'] using hD
    simp [Set.indicator_of_notMem (hm _)]

/-- Planar angular Poincaré bound on a disk in translated coordinates.
The energy on the right is the squared Dirichlet norm. -/
theorem angular_poincare {D : ℝ} {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hzero : ∀ r : ℝ, 0 < r → r < D → ∃ z : ℂ, ‖z‖ = r ∧ f z = 0) :
    MemLp (fun z ↦ f z / ‖z‖) 2 (volume.restrict (Metric.ball (0 : ℂ) D)) ∧
    (∫ z in Metric.ball (0 : ℂ) D, (f z / ‖z‖) ^ 2) ≤
      4 * π ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  have hi : Integrable (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) := by
    have hg := (hf.continuous_fderiv (by simp)).norm
    simp only [sq]
    exact (hg.mul hg).integrable_of_hasCompactSupport (hc.fderiv ℝ).norm.mul_right
  have hm : Measurable (fun z : ℂ ↦ f z / ‖z‖) := hf.continuous.measurable.div measurable_norm
  have hn : 0 ≤ (∫ z, ‖fderiv ℝ f z‖ ^ 2) := integral_nonneg fun _ ↦ sq_nonneg _
  have hbound := angular_lintegral hf hzero
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at hbound
  have hj : IntegrableOn (fun z ↦ (f z / ‖z‖) ^ 2) (Metric.ball (0 : ℂ) D) :=
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
        (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun _ ↦ sq_nonneg _)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

/-- If the continuum has diameter at least 2D and contains the origin,
each circle of radius strictly between 0 and D hits it. -/
theorem continuum_meets_circle {C : Set ℂ} (hC : IsPreconnected C) (h0 : 0 ∈ C)
    {D : ℝ} (hd : 2 * D ≤ Metric.diam C) {r : ℝ} (hr : 0 < r) (hrD : r < D) :
    ∃ z ∈ C, ‖z‖ = r := by
  have hfar : ∃ w ∈ C, r ≤ ‖w‖ := by
    by_contra! h
    have hsmall : Metric.diam C ≤ 2 * r := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      rw [dist_eq_norm]
      exact (norm_sub_le x y).trans (by linarith [h x hx, h y hy])
    linarith
  obtain ⟨w, hw, hrw⟩ := hfar
  exact hC.intermediate_value h0 hw continuous_norm.continuousOn
    (show r ∈ Icc ‖(0 : ℂ)‖ ‖w‖ from ⟨by simpa using hr.le, hrw⟩)

end Angular

section Continuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n : ℕ} {ρ : ℕ → ℂ → ℝ} {R M D : ℝ}

private theorem Window.off_ball (h : Window volume n (fun z : ℂ ↦ ‖z‖) ρ R M)
    (hR : 2 * R < D) (i : ℕ) (hi : i < n) (z : ℂ) (hz : z ∉ Metric.ball 0 D) :
    ρ i z = 0 := by
  by_contra hne
  have hd := h.near i hi z hne
  rw [abs_of_nonneg (norm_nonneg _)] at hd
  apply hz
  rw [Metric.mem_ball, dist_zero_right]
  have hr : R * (1 / 2 : ℝ) ^ i ≤ R :=
    mul_le_of_le_one_right h.radius_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  linarith

private theorem Window.localize (h : Window volume n (fun z : ℂ ↦ ‖z‖) ρ R M)
    (hR : 2 * R < D) :
    Window (volume.restrict (Metric.ball (0 : ℂ) D)) n (fun z : ℂ ↦ ‖z‖) ρ R M where
  radius_pos := h.radius_pos
  bound_nonneg := h.bound_nonneg
  distance_measurable := h.distance_measurable
  nonneg := h.nonneg
  integrable i hi := (h.integrable i hi).integrableOn
  mass i hi := (setIntegral_eq_integral_of_forall_compl_eq_zero
    (h.off_ball hR i hi)).trans (h.mass i hi)
  height := h.height
  near := h.near

private theorem Window.local_pair (h : Window volume n (fun z : ℂ ↦ ‖z‖) ρ R M)
    (hR : 2 * R < D) {f : ℂ → ℝ} (hf : f 0 = 0) :
    (∫ z, f z * average n ρ z) =
      ∫ z in Metric.ball (0 : ℂ) D,
        f z / ‖z‖ * average n (weighted (fun z ↦ ‖z‖) ρ) z := by
  have out (z : ℂ) (hz : z ∉ Metric.ball 0 D) : f z * average n ρ z = 0 := by
    have heq : (∑ i ∈ Finset.range n, ρ i z) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ h.off_ball hR i (Finset.mem_range.mp hi) z hz
    simp [average, heq]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have heq : average n (weighted (fun z ↦ ‖z‖) ρ) z = ‖z‖ * average n ρ z := by
    simp only [average, weighted, ← Finset.mul_sum]
    ring
  simp only [heq]
  by_cases hz : z = 0
  · simp [hz, hf]
  rw [← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- The analytic residual bound for a continuum in coordinates centred
at one of its points. A dense set of Dirichlet tests, its energy identity,
and the representing-vector identity are the only Hilbert-space inputs. -/
theorem Window.continuum_variance
    (h : Window volume n (fun z : ℂ ↦ ‖z‖) ρ R M) (hn : 0 < n) (hR : 2 * R < D)
    {C : Set ℂ} (hC : IsPreconnected C) (h0 : 0 ∈ C) (hd : 2 * D ≤ Metric.diam C)
    {s : Set H} (hs : Dense s) {f : H → ℂ → ℝ} {g : H}
    (smooth : ∀ u ∈ s, ContDiff ℝ 1 (f u)) (compact : ∀ u ∈ s, HasCompactSupport (f u))
    (vanish : ∀ u ∈ s, ∀ z ∈ C, f u z = 0)
    (energy : ∀ u ∈ s, (∫ z, ‖fderiv ℝ (f u) z‖ ^ 2) = ‖u‖ ^ 2)
    (pair : ∀ u ∈ s, ⟪u, g⟫ = ∫ z, f u z * average n ρ z) :
    ‖g‖ ^ 2 ≤ (80 * π ^ 2 * M / 3) / n := by
  have test (u : H) (hu : u ∈ s) :=
    angular_poincare (D := D) (smooth u hu) (compact u hu) (fun r hr hrD ↦ by
      obtain ⟨z, hz, hzr⟩ := continuum_meets_circle hC h0 hd hr hrD
      exact ⟨z, hzr, vanish u hu z hz⟩)
  refine le_trans ((h.localize hR).variance hn hs (g := g) (A := 4 * π ^ 2)
    (w := fun u z ↦ f u z / ‖z‖) (by positivity) (fun u hu ↦ (test u hu).1)
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)) (le_of_eq (by ring))
  · rw [← energy u hu]
    exact (test u hu).2
  · exact (pair u hu).trans (h.local_pair hR (vanish u hu 0 h0))

end Continuum

section Tails

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A fixed Chernoff tilt at scale n works even for zero variance. -/
private theorem gaussian_upper {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {n : ℕ} (hn : 0 < n)
    {C : ℝ} (hv : (v : ℝ) ≤ C / n) :
    P.real {ω | C / 2 + 26 ≤ X ω} ≤ Real.exp (-26 * (n : ℝ)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi : Integrable (fun ω ↦ Real.exp ((n : ℝ) * X ω)) P := by
    rw [← mgf_pos_iff, mgf_gaussianReal hX]
    exact Real.exp_pos _
  refine (measure_ge_le_exp_mul_mgf _ hn'.le hi).trans ?_
  rw [mgf_gaussianReal hX, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hn').mp hv) hn'.le]

theorem gaussian_tail {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {n : ℕ} (hn : 0 < n)
    {C : ℝ} (hv : (v : ℝ) ≤ C / n) :
    P.real {ω | C / 2 + 26 ≤ |X ω|} ≤ 2 * Real.exp (-26 * (n : ℝ)) := by
  have hneg : HasLaw (-X) (gaussianReal 0 v) P := by
    simpa only [neg_zero] using gaussianReal_neg hX
  have hset : {ω | C / 2 + 26 ≤ |X ω|} =
      {ω | C / 2 + 26 ≤ X ω} ∪ {ω | C / 2 + 26 ≤ (-X) ω} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, le_abs, Pi.neg_apply]
  rw [hset, two_mul]
  exact (measureReal_union_le _ _).trans
    (add_le_add (gaussian_upper hX hn hv) (gaussian_upper hneg hn hv))

private theorem absorb_grid {n : ℕ} {A N : ℝ} (hA : 0 ≤ A)
    (hN : N ≤ A * n * (2 : ℝ) ^ (24 * n)) :
    N * (2 * Real.exp (-26 * (n : ℝ))) ≤ 2 * A * Real.exp (-(n : ℝ)) := by
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hp : (2 : ℝ) ^ (24 * n) ≤ Real.exp (24 * (n : ℝ)) := by
    refine (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) (24 * n)).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  calc
    _ ≤ A * Real.exp n * Real.exp (24 * (n : ℝ)) * (2 * Real.exp (-26 * (n : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hN.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn hA) hp (by positivity)
        (by positivity))
    _ = 2 * A * (Real.exp n * Real.exp (24 * (n : ℝ)) *
        Real.exp (-26 * (n : ℝ))) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- One finite set indexes sites and window shifts together. It can
already be restricted to sites where the conditional variance estimate
holds. No independence across sites, windows, or scales is required. -/
theorem grid_tail {T : Finset ι} {X : ι → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {A C : ℝ} (hA : 0 ≤ A) (hcard : (T.card : ℝ) ≤ A * n * (2 : ℝ) ^ (24 * n))
    (hlaw : ∀ i ∈ T, ∃ v : ℝ≥0, HasLaw (X i) (gaussianReal 0 v) P ∧ (v : ℝ) ≤ C / n) :
    P.real (⋃ i ∈ T, {ω | C / 2 + 26 ≤ |X i ω|}) ≤ 2 * A * Real.exp (-(n : ℝ)) := by
  refine (measureReal_biUnion_finset_le T _).trans ?_
  calc
    _ ≤ ∑ _i ∈ T, 2 * Real.exp (-26 * (n : ℝ)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨v, hv, hvar⟩ := hlaw i hi
      exact gaussian_tail hv hn hvar
    _ = T.card * (2 * Real.exp (-26 * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := absorb_grid hA hcard

variable [IsFiniteMeasure P]

theorem tail_sum {bad : ℕ → Set Ω} {B : ℝ}
    (h : ∀ᶠ n in atTop, P.real (bad n) ≤ B * Real.exp (-(n : ℝ))) :
    (∑' n, P (bad n)) ≠ ∞ := by
  have hs : Summable fun n ↦ P.real (bad n) := by
    refine Summable.of_norm_bounded_eventually (Real.summable_exp_neg_nat.mul_left B) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with n hn
    rwa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have heq := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs
  simp_rw [ofReal_measureReal (measure_ne_top P _)] at heq
  exact heq ▸ ENNReal.ofReal_ne_top

theorem grid_tail_sum {T : ℕ → Finset ι} {X : ℕ → ι → Ω → ℝ}
    {A C : ℝ} (hA : 0 ≤ A)
    (hcard : ∀ᶠ n in atTop, ((T n).card : ℝ) ≤ A * n * (2 : ℝ) ^ (24 * n))
    (hlaw : ∀ᶠ n in atTop, ∀ i ∈ T n, ∃ v : ℝ≥0,
      HasLaw (X n i) (gaussianReal 0 v) P ∧ (v : ℝ) ≤ C / n) :
    (∑' n, P (⋃ i ∈ T n, {ω | C / 2 + 26 ≤ |X n i ω|})) ≠ ∞ := by
  apply tail_sum (B := 2 * A)
  filter_upwards [eventually_gt_atTop 0, hcard, hlaw] with n hn hN hL
  exact grid_tail hn hA hN hL

/-- The grid values are simultaneously bounded at every sufficiently
large scale, almost surely under the specified law. -/
theorem grid_eventually {T : ℕ → Finset ι} {X : ℕ → ι → Ω → ℝ}
    {A C : ℝ} (hA : 0 ≤ A)
    (hcard : ∀ᶠ n in atTop, ((T n).card : ℝ) ≤ A * n * (2 : ℝ) ^ (24 * n))
    (hlaw : ∀ᶠ n in atTop, ∀ i ∈ T n, ∃ v : ℝ≥0,
      HasLaw (X n i) (gaussianReal 0 v) P ∧ (v : ℝ) ≤ C / n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i ∈ T n, |X n i ω| < C / 2 + 26 := by
  filter_upwards [ae_eventually_notMem (grid_tail_sum hA hcard hlaw)] with ω hω
  filter_upwards [hω] with n hn i hi
  exact lt_of_not_ge fun h ↦ hn (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)

end Tails

section Mollifier

/-- Only the probability, support and height conditions on the reference
mollifier enter the variance argument. -/
structure Mollifier (φ : ℂ → ℝ) (M : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ φ z
  height : ∀ z, φ z ≤ M
  mass : (∫ z, φ z) = 1
  support : ∀ z, φ z ≠ 0 → ‖z‖ ≤ 1

/-- The value at z of a radius-r convolution kernel evaluated at y. -/
noncomputable def scaled (φ : ℂ → ℝ) (y : ℂ) (r : ℝ) (z : ℂ) :=
  φ (r⁻¹ • (y - z)) / r ^ 2

variable {φ : ℂ → ℝ} {M r R : ℝ} {n : ℕ} {y : ℂ}

theorem Mollifier.scaled_mass (h : Mollifier φ M) (hr : 0 < r) (y : ℂ) :
    (∫ z, scaled φ y r z) = 1 := by
  unfold scaled
  rw [integral_div, integral_sub_left_eq_self (fun z ↦ φ (r⁻¹ • z)) volume y,
    Measure.integral_comp_inv_smul_of_nonneg volume φ hr.le, Complex.finrank_real_complex,
    smul_eq_mul, h.mass, mul_one, div_self (by positivity)]

theorem Mollifier.scaled_support (h : Mollifier φ M) (hr : 0 < r) (hy : ‖y‖ ≤ r)
    (z : ℂ) (hz : scaled φ y r z ≠ 0) : |‖z‖| ≤ 2 * r := by
  have hne : φ (r⁻¹ • (y - z)) ≠ 0 := by
    intro h0
    exact hz (by simp only [scaled, h0, zero_div])
  have hnorm := h.support _ hne
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr,
    mul_one, norm_sub_rev] at hnorm
  rw [abs_of_nonneg (norm_nonneg _)]
  linarith [norm_sub_norm_le z y]

theorem Mollifier.window (h : Mollifier φ M) (hR : 0 < R)
    (hy : ∀ i < n, ‖y‖ ≤ R * (1 / 2 : ℝ) ^ i) :
    Window volume n (fun z : ℂ ↦ ‖z‖)
      (fun i ↦ scaled φ y (R * (1 / 2 : ℝ) ^ i)) R M where
  radius_pos := hR
  bound_nonneg := (h.nonneg 0).trans (h.height 0)
  distance_measurable := measurable_norm
  nonneg _ _ _ := div_nonneg (h.nonneg _) (sq_nonneg _)
  integrable i _ := by
    by_contra hn
    have hm := h.scaled_mass (r := R * (1 / 2 : ℝ) ^ i) (by positivity) y
    rw [integral_undef hn] at hm
    exact zero_ne_one hm
  mass _ _ := h.scaled_mass (by positivity) y
  height _ _ _ := div_le_div_of_nonneg_right (h.height _) (sq_nonneg _)
  near i hi := h.scaled_support (by positivity) (hy i hi)

/-- Integer shifts subject to |t| ≤ n/4. -/
def shifts (n : ℕ) : Finset ℤ := Finset.Icc (-((n : ℤ) / 4)) ((n : ℤ) / 4)

/-- First radius of the shifted n-scale window. -/
noncomputable def firstRadius (n : ℕ) (t : ℤ) : ℝ :=
  (1 / 2 : ℝ) ^ ((n : ℤ) - t).toNat

/-- Site displacement allowed by the square mesh of side 2^(-12 n). -/
noncomputable def meshError (n : ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ (12 * n)

theorem meshError_le_radius {t : ℤ} (ht : t ∈ shifts n) {i : ℕ} (hi : i < n) :
    meshError n ≤ firstRadius n t * (1 / 2) ^ i := by
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  have hexp : ((n : ℤ) - t).toNat + i ≤ 12 * n - 1 := by omega
  have hl : (1 / 2 : ℝ) ^ (12 * n) = (1 / 2 : ℝ) ^ (12 * n - 1) * (1 / 2) := by
    rw [← pow_succ, show 12 * n - 1 + 1 = 12 * n by omega]
  rw [meshError, hl, firstRadius, ← pow_add]
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp)

theorem firstRadius_small {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ shifts n, 2 * firstRadius n t < D := by
  have ht : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (ht.eventually_lt_const (show 0 < D / 2 by positivity))
  filter_upwards [eventually_ge_atTop (2 * k)] with n hn t htm
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp htm
  have h := hk ((n : ℤ) - t).toNat (by omega)
  unfold firstRadius
  linarith

theorem Mollifier.shifted_window (h : Mollifier φ M) (hy : ‖y‖ ≤ meshError n)
    {t : ℤ} (ht : t ∈ shifts n) :
    Window volume n (fun z : ℂ ↦ ‖z‖)
      (fun i ↦ scaled φ y (firstRadius n t * (1 / 2 : ℝ) ^ i)) (firstRadius n t) M :=
  h.window (by unfold firstRadius; positivity)
    (fun _ hi ↦ hy.trans (meshError_le_radius ht hi))

end Mollifier

section Mesh

/-- Integer coordinates of the complete mesh inside the square [-K,K]². -/
def axis (K n : ℕ) : Finset ℤ :=
  Finset.Icc (-((K * 2 ^ (12 * n) : ℕ) : ℤ)) ((K * 2 ^ (12 * n) : ℕ) : ℤ)

def grid (K n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  shifts n ×ˢ (axis K n ×ˢ axis K n)

noncomputable def node (n : ℕ) (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1 : ℝ) / (2 : ℝ) ^ (12 * n), (p.2 : ℝ) / (2 : ℝ) ^ (12 * n)⟩

private theorem axis_card (K n : ℕ) :
    (axis K n).card ≤ (2 * K + 1) * 2 ^ (12 * n) := by
  rw [axis, Int.card_Icc, add_mul, one_mul, mul_assoc]
  have : 0 < (2 : ℕ) ^ (12 * n) := by positivity
  omega

theorem grid_card (K : ℕ) {n : ℕ} (hn : 0 < n) :
    ((grid K n).card : ℝ) ≤ (2 * (K : ℝ) + 1) ^ 2 * n * (2 : ℝ) ^ (24 * n) := by
  have hs : (shifts n).card ≤ n := by rw [shifts, Int.card_Icc]; omega
  have h : (grid K n).card ≤ n * (((2 * K + 1) * 2 ^ (12 * n)) * ((2 * K + 1) * 2 ^ (12 * n))) := by
    rw [grid, Finset.card_product, Finset.card_product]
    exact Nat.mul_le_mul hs (Nat.mul_le_mul (axis_card K n) (axis_card K n))
  have h' : ((grid K n).card : ℝ) ≤ (n : ℝ) * (((2 * (K : ℝ) + 1) * 2 ^ (12 * n)) *
      ((2 * (K : ℝ) + 1) * 2 ^ (12 * n))) := by exact_mod_cast h
  refine h'.trans_eq ?_
  rw [show 24 * n = 12 * n + 12 * n by omega, pow_add]
  ring

private theorem axis_cover {K : ℕ} (n : ℕ) {x : ℝ} (hx : |x| ≤ K) :
    ∃ i ∈ axis K n, |(i : ℝ) / (2 : ℝ) ^ (12 * n) - x| ≤ (1 / 2 : ℝ) ^ (12 * n) := by
  let q := (2 : ℝ) ^ (12 * n)
  have hq : 0 < q := by unfold q; positivity
  have hf := Int.floor_le (x * q)
  have hg := Int.lt_floor_add_one (x * q)
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  refine ⟨⌊x * q⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [Int.le_floor]
    push_cast
    exact neg_mul (K : ℝ) q ▸ mul_le_mul_of_nonneg_right hl hq.le
  · have hu' := hf.trans (mul_le_mul_of_nonneg_right hu hq.le)
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    exact hu'
  · rw [one_div, inv_pow, ← one_div]
    change |(⌊x * q⌋ : ℝ) / q - x| ≤ 1 / q
    apply abs_le.mpr
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hq, add_mul, neg_mul, div_mul_cancel₀ _ hq.ne']
      linarith
    · have h := (div_le_iff₀ hq).mpr hf
      exact (sub_nonpos.mpr h).trans (by positivity)

theorem mesh_cover {K : ℕ} (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ K) :
    ∃ p ∈ axis K n ×ˢ axis K n, ‖node n p - z‖ ≤ meshError n := by
  obtain ⟨i, hi, hi'⟩ := axis_cover n ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨j, hj, hj'⟩ := axis_cover n ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [meshError, two_mul, Complex.sub_re, Complex.sub_im]
  exact add_le_add hi' hj'

end Mesh

section Representation

/-- A Dirichlet test space in coordinates translated to the continuum
point. The same Hilbert space may have different coordinate descriptions
at different points. -/
structure Core (H : Type*) [NormedAddCommGroup H] (D : ℝ) where
  obstacle : Set ℂ
  connected : IsPreconnected obstacle
  contains_zero : 0 ∈ obstacle
  diameter : 2 * D ≤ Metric.diam obstacle
  tests : Set H
  dense : Dense tests
  value : H → ℂ → ℝ
  smooth : ∀ u ∈ tests, ContDiff ℝ 1 (value u)
  compact : ∀ u ∈ tests, HasCompactSupport (value u)
  vanish : ∀ u ∈ tests, ∀ z ∈ obstacle, value u z = 0
  energy : ∀ u ∈ tests, (∫ z, ‖fderiv ℝ (value u) z‖ ^ 2) = ‖u‖ ^ 2

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} {D M : ℝ}

/-- The outside input from the Gaussian field: the test pairing is
represented in the Hilbert space, and the centred Gaussian at this
kernel has variance equal to the squared norm of its representative. -/
def Core.Represents (c : Core H D) (P : Measure Ω) (X : Ω → ℝ) (k : ℂ → ℝ) : Prop :=
  ∃ g : H, (∀ u ∈ c.tests, ⟪u, g⟫ = ∫ z, c.value u z * k z) ∧
    HasLaw X (gaussianReal 0 ⟨‖g‖ ^ 2, sq_nonneg _⟩) P

noncomputable def windowKernel (φ : ℂ → ℝ) (n : ℕ) (t : ℤ) (y : ℂ) :=
  average n (fun i ↦ scaled φ y (firstRadius n t * (1 / 2) ^ i))

noncomputable def varianceConstant (M : ℝ) : ℝ := 80 * π ^ 2 * M / 3

noncomputable def uniformBound (M : ℝ) : ℝ := varianceConstant M / 2 + 27

theorem Core.Represents.small_variance {φ : ℂ → ℝ} (hm : Mollifier φ M)
    {n : ℕ} (hn : 0 < n) {t : ℤ} (ht : t ∈ shifts n) {y : ℂ} (hy : ‖y‖ ≤ meshError n)
    {c : Core H D} (hR : 2 * firstRadius n t < D) {X : Ω → ℝ}
    (h : c.Represents P X (windowKernel φ n t y)) :
    ∃ v : ℝ≥0, HasLaw X (gaussianReal 0 v) P ∧ (v : ℝ) ≤ varianceConstant M / n := by
  obtain ⟨g, hpair, hX⟩ := h
  refine ⟨⟨‖g‖ ^ 2, sq_nonneg _⟩, hX, ?_⟩
  exact (hm.shifted_window hy ht).continuum_variance hn hR c.connected c.contains_zero
    c.diameter c.dense c.smooth c.compact c.vanish c.energy hpair

variable [IsFiniteMeasure P]

/-- Every point of interest has a nearby mesh point with controlled
field value, simultaneously at all permitted shifts. We take the union
bound only over mesh sites with the required one-dimensional law.
This avoids choosing a particular continuum inside a random set. -/
theorem nearby_grid {S : Set ℂ} {K : ℕ} (hS : ∀ x ∈ S, ‖x‖ ≤ K)
    {φ : ℂ → ℝ} (hm : Mollifier φ M) (hD : 0 < D)
    {F : ℕ → ℤ → ℂ → Ω → ℝ}
    (hrep : ∀ᶠ n : ℕ in atTop, ∀ t ∈ shifts n, ∀ x ∈ S, ∀ y : ℂ, ‖y - x‖ ≤ meshError n →
      ∃ c : Core H D, c.Represents P (F n t y) (windowKernel φ n t (y - x))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ t ∈ shifts n, ∀ x ∈ S, ∃ y : ℂ,
      ‖y - x‖ ≤ meshError n ∧ |F n t y ω| < varianceConstant M / 2 + 26 := by
  classical
  let X : ℕ → (ℤ × ℤ × ℤ) → Ω → ℝ := fun n p ↦ F n p.1 (node n p.2)
  let good (n : ℕ) (p : ℤ × ℤ × ℤ) : Prop :=
    ∃ v : ℝ≥0, HasLaw (X n p) (gaussianReal 0 v) P ∧ (v : ℝ) ≤ varianceConstant M / n
  let T (n : ℕ) := (grid K n).filter (good n)
  have hcard : ∀ᶠ n in atTop,
      ((T n).card : ℝ) ≤ (2 * (K : ℝ) + 1) ^ 2 * n * (2 : ℝ) ^ (24 * n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (grid_card K hn)
  have hlaw : ∀ᶠ n in atTop, ∀ p ∈ T n, good n p :=
    Eventually.of_forall fun _ _ hp ↦ (Finset.mem_filter.mp hp).2
  have hb := grid_eventually (P := P) (X := X) (C := varianceConstant M)
    (by positivity) hcard hlaw
  filter_upwards [hb] with ω hω
  filter_upwards [hω, hrep, firstRadius_small hD, eventually_gt_atTop 0]
    with n hbound hr hR hn t ht x hx
  obtain ⟨p, hp, hpx⟩ := mesh_cover n (hS x hx)
  obtain ⟨c, hc⟩ := hr t ht x hx _ hpx
  have hgood : good n (t, p) := hc.small_variance hm hn ht hpx (hR t ht)
  exact ⟨node n p, hpx, hbound (t, p)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hp⟩, hgood⟩)⟩

end Representation

section Interpolation

variable {Ω : Type*} {ψ : ℝ → ℂ → Ω → ℝ} {K : ℕ} {ω : Ω}

/-- The smoothing at a site, averaged over its n radii. -/
noncomputable def smoothed (ψ : ℝ → ℂ → Ω → ℝ)
    (n : ℕ) (t : ℤ) (x : ℂ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (firstRadius n t * (1 / 2) ^ i) x ω

/-- The outside regularity assumption for a sample of the residual
field. The multiplicative constant can depend on the sample. -/
def GradientBound (ψ : ℝ → ℂ → Ω → ℝ) (K : ℕ) (ω : Ω) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ (K : ℝ) + 2 →
    DifferentiableAt ℝ (fun x ↦ ψ r x ω) z ∧
      ‖fderiv ℝ (fun x ↦ ψ r x ω) z‖ ≤ B / r ^ 4

private theorem radius_bounds (n i : ℕ) (t : ℤ) :
    0 < firstRadius n t * (1 / 2 : ℝ) ^ i ∧ firstRadius n t * (1 / 2 : ℝ) ^ i ≤ 1 := by
  rw [firstRadius, ← pow_add]
  exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem gradient_cost {n i : ℕ} {t : ℤ} (ht : t ∈ shifts n) (hi : i < n)
    {B : ℝ} (hB : 0 ≤ B) :
    B / (firstRadius n t * (1 / 2 : ℝ) ^ i) ^ 4 ≤ B * (2 : ℝ) ^ (9 * n) := by
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  rw [firstRadius, ← pow_add, ← pow_mul, one_div, inv_pow, div_eq_mul_inv, inv_inv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hB

theorem interpolation_decay (B : ℝ) :
    Tendsto (fun n : ℕ ↦ B * (2 : ℝ) ^ (9 * n) * meshError n) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ B * (2 : ℝ) ^ (9 * n) * meshError n) =
      fun n ↦ 2 * B * (1 / 8 : ℝ) ^ n := by
    funext n
    rw [meshError, pow_mul, pow_mul]
    calc
      _ = 2 * B * (((2 : ℝ) ^ 9) ^ n * ((1 / 2 : ℝ) ^ 12) ^ n) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 8 : ℝ)) (by norm_num)).const_mul (2 * B)

theorem interpolation_error {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ (K : ℝ) + 2 →
      DifferentiableAt ℝ (fun x ↦ ψ r x ω) z ∧
        ‖fderiv ℝ (fun x ↦ ψ r x ω) z‖ ≤ B / r ^ 4)
    {n : ℕ} (hn : 0 < n) {t : ℤ} (ht : t ∈ shifts n)
    {x y : ℂ} (hx : ‖x‖ ≤ K) (hy : ‖y - x‖ ≤ meshError n) :
    |smoothed ψ n t x ω - smoothed ψ n t y ω| ≤ B * 2 ^ (9 * n) * meshError n := by
  have hmesh : meshError n ≤ 2 := by
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hlocal (z : ℂ) (hz : z ∈ Metric.closedBall x (meshError n)) :
      ‖z‖ ≤ (K : ℝ) + 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    linarith [norm_sub_norm_le z x]
  have hdiff (i : ℕ) (hi : i ∈ Finset.range n) :
      |ψ (firstRadius n t * (1 / 2) ^ i) x ω - ψ (firstRadius n t * (1 / 2) ^ i) y ω| ≤
        B * 2 ^ (9 * n) * meshError n := by
    obtain ⟨hr, hr'⟩ := radius_bounds n i t
    have hreg z hz := hb _ hr hr' z (hlocal z hz)
    have hy' : y ∈ Metric.closedBall x (meshError n) := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hx' : x ∈ Metric.closedBall x (meshError n) :=
      Metric.mem_closedBall_self ((norm_nonneg _).trans hy)
    rw [← Real.norm_eq_abs, norm_sub_rev]
    refine ((convex_closedBall x (meshError n)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hreg z hz).1)
      (fun z hz ↦ (hreg z hz).2.trans (gradient_cost ht (Finset.mem_range.mp hi) hB))
      hx' hy').trans ?_
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  rw [smoothed, smoothed, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hdiff)) (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem GradientBound.continuousOn (h : GradientBound ψ K ω) {S : Set ℂ}
    (hS : ∀ x ∈ S, ‖x‖ ≤ K) (n : ℕ) (t : ℤ) :
    ContinuousOn (fun x ↦ smoothed ψ n t x ω) S := by
  obtain ⟨B, _, hb⟩ := h
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold smoothed
  refine ContinuousAt.const_mul ?_ _
  refine tendsto_finsetSum (f := fun i z ↦ ψ (firstRadius n t * (1 / 2) ^ i) z ω)
    (a := fun i ↦ ψ (firstRadius n t * (1 / 2) ^ i) x ω) (Finset.range n) fun i _ ↦ ?_
  obtain ⟨hr, hr'⟩ := radius_bounds n i t
  exact (hb _ hr hr' x (by linarith [hS x hx])).1.continuousAt

end Interpolation

section Onset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The set of points need not be Borel. Continuity permits testing the
closed bound on a deterministic countable dense subset. -/
theorem uniform_nullMeasurable {S : Set ℂ} {Y : ℂ → Ω → ℝ} (L : ℝ)
    (hm : ∀ x ∈ S, AEMeasurable (Y x) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun x ↦ Y x ω) S) :
    NullMeasurableSet {ω | ∀ x ∈ S, |Y x ω| ≤ L} P := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense S
  have : Countable s := hs.to_subtype
  have hm' : NullMeasurableSet (⋂ x : s, {ω | |Y x.1.1 ω| ≤ L}) P :=
    NullMeasurableSet.iInter fun x ↦
      nullMeasurableSet_le (continuous_abs.measurable.comp_aemeasurable (hm x.1.1 x.1.2)) aemeasurable_const
  refine hm'.congr ?_
  filter_upwards [hc] with ω hω
  rw [mem_iInter]
  constructor
  · intro h x hx
    have hclosed : IsClosed {z : S | |Y z.1 ω| ≤ L} :=
      isClosed_le (hω.domRestrict.abs) continuous_const
    have incl : s ⊆ {z : S | |Y z.1 ω| ≤ L} := fun z hz ↦ h ⟨z, hz⟩
    exact closure_minimal incl hclosed (hd ⟨x, hx⟩)
  · exact fun h x ↦ h x.1.1 x.1.2

/-- A deterministic starting scale costs arbitrarily little probability.
Only eventual null measurability of the scale events is needed. -/
theorem deterministic_onset [IsFiniteMeasure P] {R : ℕ → Ω → Prop}
    (hm : ∀ᶠ n in atTop, NullMeasurableSet {ω | R n ω} P)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, R n ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, P {ω | ∃ n ≥ N, ¬ R n ω} < ε := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hm
  let bad (m : ℕ) := {ω | ∃ n ≥ n₀ + m, ¬ R n ω}
  have hbad (m : ℕ) : NullMeasurableSet (bad m) P := by
    have heq : bad m = ⋃ n : {n : ℕ // n₀ + m ≤ n}, {ω | R n.1 ω}ᶜ := by
      ext ω
      rw [mem_iUnion]
      exact ⟨fun ⟨n, hn, hno⟩ ↦ ⟨⟨n, hn⟩, hno⟩, fun ⟨n, hno⟩ ↦ ⟨n.1, n.2, hno⟩⟩
    rw [heq]
    exact NullMeasurableSet.iUnion fun n ↦ (hn₀ _ (le_trans (Nat.le_add_right n₀ m) n.2)).compl
  have hanti : Antitone bad := by
    rintro i j hij ω ⟨n, hn, hno⟩
    exact ⟨n, by omega, hno⟩
  have hzero : P (⋂ m, bad m) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h)
    intro ω hω he
    obtain ⟨a, ha⟩ := eventually_atTop.mp he
    obtain ⟨n, hn, hno⟩ := mem_iInter.mp hω a
    exact hno (ha n (by omega))
  have ht := tendsto_measure_iInter_atTop hbad hanti ⟨0, measure_ne_top _ _⟩
  rw [hzero] at ht
  obtain ⟨m, hm⟩ := (ht.eventually_lt_const hε).exists
  exact ⟨n₀ + m, hm⟩

end Onset

section FixedLaw

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω} [IsFiniteMeasure P] {S : Set ℂ} {K : ℕ} {D M : ℝ}
  {φ : ℂ → ℝ} {ψ : ℝ → ℂ → Ω → ℝ}

/-- Local representation input for the smoothed residual. This states
a Gaussian Hilbert-space representation, with no quantitative bound on
its variance. The continuum witness may vary with the site. -/
def LocalLaw (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (ψ : ℝ → ℂ → Ω → ℝ) (φ : ℂ → ℝ) (S : Set ℂ) (D : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ t ∈ shifts n, ∀ x ∈ S, ∀ y : ℂ, ‖y - x‖ ≤ meshError n →
    ∃ c : Core H D, c.Represents P (smoothed ψ n t y) (windowKernel φ n t (y - x))

/-- Under a fixed conditional law the residual is bounded on every
eligible point simultaneously for every allowed shift and all large
scales. The onset can depend on the sample. -/
theorem simultaneous_residual (hS : ∀ x ∈ S, ‖x‖ ≤ K) (hm : Mollifier φ M)
    (hD : 0 < D) (hrep : LocalLaw H P ψ φ S D)
    (hgrad : ∀ᵐ ω ∂P, GradientBound ψ K ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ t ∈ shifts n, ∀ x ∈ S,
      |smoothed ψ n t x ω| ≤ uniformBound M := by
  have grid_bound := nearby_grid (F := smoothed ψ) hS hm hD hrep
  filter_upwards [grid_bound, hgrad] with ω hω hreg
  obtain ⟨B, hB, hb⟩ := hreg
  filter_upwards [hω, (interpolation_decay B).eventually_lt_const zero_lt_one,
    eventually_gt_atTop 0] with n hnear herr hn t ht x hx
  obtain ⟨y, hy, hv⟩ := hnear t ht x hx
  have hi := interpolation_error hB hb hn ht (hS x hx) hy
  have hab := abs_sub_abs_le_abs_sub (smoothed ψ n t x ω) (smoothed ψ n t y ω)
  unfold uniformBound
  linarith

/-- A deterministic onset under the same fixed law. The exceptional
set is bounded in outer measure, without a measurability assumption on S. -/
theorem simultaneous_onset (hS : ∀ x ∈ S, ‖x‖ ≤ K) (hm : Mollifier φ M)
    (hD : 0 < D) (hrep : LocalLaw H P ψ φ S D)
    (hgrad : ∀ᵐ ω ∂P, GradientBound ψ K ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, P {ω | ∃ n ≥ N, ¬ (∀ t ∈ shifts n, ∀ x ∈ S,
      |smoothed ψ n t x ω| ≤ uniformBound M)} < ε := by
  refine deterministic_onset (R := fun n ω ↦ ∀ t ∈ shifts n, ∀ x ∈ S,
    |smoothed ψ n t x ω| ≤ uniformBound M) ?_
    (simultaneous_residual hS hm hD hrep hgrad) hε
  unfold LocalLaw at hrep
  filter_upwards [hrep] with n hr
  rw [show {ω | ∀ t ∈ shifts n, ∀ x ∈ S, |smoothed ψ n t x ω| ≤ uniformBound M} =
      ⋂ t ∈ shifts n, {ω | ∀ x ∈ S, |smoothed ψ n t x ω| ≤ uniformBound M} from by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]]
  refine NullMeasurableSet.iInter fun t ↦ NullMeasurableSet.iInter fun ht ↦
    uniform_nullMeasurable (Y := smoothed ψ n t) _ (fun x hx ↦ ?_) ?_
  · obtain ⟨c, g, _, hlaw⟩ := hr t ht x hx x (by rw [sub_self, norm_zero, meshError]; positivity)
    exact hlaw.aemeasurable
  · exact hgrad.mono fun _ h ↦ h.continuousOn hS n t

end FixedLaw

end Peres.Residual
