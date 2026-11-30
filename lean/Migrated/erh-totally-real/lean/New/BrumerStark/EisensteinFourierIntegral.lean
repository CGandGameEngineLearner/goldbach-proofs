import Lib.Analytic.EntireLFunction
import Lib.General.Analysis.FiniteFourier
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier transform of the archimedean Hilbert Eisenstein denominator

At height y the transform of (x + iy)⁻ᵏ has positive-frequency support.
Fourier inversion of the Laplace density gives the exact factor
(−2πi)ᵏ/(k−1)!. Taking the product over the real places is the
archimedean calculation in the Fourier expansion of (35).
-/

noncomputable section
open Complex Real MeasureTheory FourierTransform Set Nat
open scoped FourierTransform


namespace New.BrumerStark.EisensteinCusp

/-- The one-place denominator for the horizontal Fourier integral. -/
def cauchyKernel (k : ℕ) (y x : ℝ) : ℂ := ((x : ℂ) + (y : ℂ) * I)⁻¹ ^ k

private theorem integrable_cauchyKernel_one {k : ℕ} (hk : 2 ≤ k) : Integrable (cauchyKernel k 1) := by
  apply integrable_inv_one_add_sq.mono' (by unfold cauchyKernel; fun_prop)
  apply ae_of_all
  intro x
  have hsq : ‖(x : ℂ) + I‖^2 = 1 + x^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq, add_comm]
  have hone : 1 ≤ ‖(x : ℂ) + I‖ := by nlinarith [sq_nonneg x, norm_nonneg ((x : ℂ) + I)]
  simp only [cauchyKernel, Complex.ofReal_one, one_mul, norm_pow, norm_inv, inv_pow]
  rw [← hsq]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hone hk)

theorem integrable_cauchyKernel {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) :
    Integrable (cauchyKernel k y) := by
  have h := ((integrable_cauchyKernel_one hk).comp_mul_left' (inv_ne_zero hy.ne')).const_mul
    ((y : ℂ)⁻¹^k)
  apply h.congr (ae_of_all _ fun x ↦ ?_)
  have he : (x : ℂ) + y * I = y * ((↑(y⁻¹ * x) : ℂ) + 1 * I) := by
    push_cast
    have h0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp [h0]
  change _ = (((x : ℂ) + y * I)⁻¹)^k
  rw [he]
  simp [cauchyKernel, mul_inv_rev, mul_pow, mul_comm]

/-- Positive-half-line Laplace density, continuous at zero when j ≥ 1. -/
private def density (j : ℕ) (y t : ℝ) : ℂ :=
  (t.toNNReal : ℂ)^j * cexp (-(2 * π * y : ℝ) * (t : ℂ)) / j.factorial

private theorem inverse_density {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕⁻ (density j y) x = ((2 * (π : ℂ) * (y - I * x)) ^ (j + 1))⁻¹ := by
  let s := 2 * (π : ℂ) * (y - I * x)
  have hs : 0 < s.re := by simp [s]; positivity
  calc
    _ = (∫ t : ℝ in Ioi 0, (t : ℂ)^j * cexp (-s * t)) / j.factorial := by
      rw [fourierInv_eq', ← integral_div, ← integral_indicator measurableSet_Ioi]
      congr with t
      rcases lt_or_ge 0 t with ht | ht
      · rw [Set.indicator_of_mem (mem_Ioi.mpr ht)]
        change cexp _ * ((t.toNNReal : ℂ)^j * cexp _ / _) = _
        rw [mul_div_assoc', mul_left_comm, ← Complex.exp_add]
        congr 2
        · simp [ht.le]
        · congr 1
          simp only [s, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          ring
      · simp [density, ht, Nat.one_le_iff_ne_zero.mp hj]
    _ = _ := by rw [New.laplace_pow hs, div_div_cancel_left₀ (by exact_mod_cast j.factorial_ne_zero)]

private def fourierFactor : ℂ := -2 * (π : ℂ) * I

private theorem fourierFactor_ne_zero : fourierFactor ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero

private theorem inverse_density_eq_kernel {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕⁻ (density j y) x = fourierFactor⁻¹^(j+1) * cauchyKernel (j+1) y x := by
  have he : 2 * (π : ℂ) * (y - I * x) = fourierFactor * (x + (y : ℂ) * I) := by
    dsimp [fourierFactor]
    linear_combination 2 * (π : ℂ) * y * Complex.I_sq
  rw [inverse_density hj hy, he]
  simp only [mul_pow, mul_inv_rev, inv_pow, cauchyKernel]
  rw [mul_comm]

private theorem integrable_density {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) :
    Integrable (density j y) := by
  have h : 𝓕⁻ (density j y) 0 ≠ 0 := by
    rw [inverse_density hj hy, Complex.ofReal_zero, mul_zero, sub_zero]
    exact inv_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hy.ne')))
  exact Integrable.of_integral_ne_zero (by simpa [fourierInv_eq] using h)

private theorem inverse_then_forward {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    𝓕 (𝓕⁻ (density j y)) ξ = density j y ξ := by
  have hgi : Integrable (𝓕⁻ (density j y)) :=
    ((integrable_cauchyKernel (k := j+1) (by omega) hy).const_mul (fourierFactor⁻¹^(j+1))).congr
      (ae_of_all _ fun x ↦ (inverse_density_eq_kernel hj hy x).symm)
  have hgf : Integrable (𝓕 (density j y)) := hgi.comp_neg.congr (ae_of_all _ fun x ↦ by
    change 𝓕⁻ (density j y) (-x) = _
    rw [fourierInv_eq_fourier_neg, neg_neg])
  exact (integrable_density hj hy).fourier_fourierInv_eq hgf (by unfold density; fun_prop)

/-- The exact real Fourier transform, with Mathlib's character e(−ξx).
The value is zero at negative frequencies and at zero for k ≥ 2. -/
theorem fourier_cauchyKernel {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    𝓕 (cauchyKernel (j+1) y) ξ =
      (-2 * (π : ℂ) * I)^(j+1) * ((ξ.toNNReal : ℂ)^j *
        cexp (-(2 * π * y : ℝ) * (ξ : ℂ)) / j.factorial) := by
  change _ = fourierFactor^(j+1) * density j y ξ
  have hfour : 𝓕 (𝓕⁻ (density j y)) ξ = fourierFactor⁻¹^(j+1) * 𝓕 (cauchyKernel (j+1) y) ξ := by
    rw [fourier_eq, fourier_eq, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [inverse_density_eq_kernel hj hy]
    change (_ : ℂ) * (_ * _) = _ * (_ * _)
    ring
  rw [← inverse_then_forward hj hy ξ, hfour, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ fourierFactor_ne_zero, one_pow, one_mul]

variable {ι : Type*} [Fintype ι]

/-- The trace-pairing character in the coefficient integral, with its minus sign. -/
def periodPhase (ξ x : ι → ℝ) : ℂ := 𝐞 (-(∑ i, ξ i * x i))

private theorem periodPhase_prod (ξ x : ι → ℝ) :
    periodPhase ξ x = ∏ i, (𝐞 (-(ξ i * x i)) : ℂ) := by
  simp only [periodPhase, ← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod]
  exact map_prod Circle.coeHom _ _

/-- Unfolded Fourier integral at all real places. The positive parts in the
answer force strictly totally positive frequencies when k ≥ 2. -/
theorem integral_periodKernel {j : ℕ} (hj : 1 ≤ j) {y : ι → ℝ} (hy : ∀ i, 0 < y i)
    (ξ : ι → ℝ) :
    ∫ x : ι → ℝ, periodPhase ξ x * ∏ i, cauchyKernel (j+1) (y i) (x i) =
      ∏ i, (-2 * (π : ℂ) * I)^(j+1) * (((ξ i).toNNReal : ℂ)^j *
        cexp (-(2 * π * y i : ℝ) * (ξ i : ℂ)) / j.factorial) := by
  simp_rw [periodPhase_prod, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) ↦ (𝐞 (-(ξ i * t)) : ℂ) * cauchyKernel (j+1) (y i) t)]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [fourier_eq, RCLike.inner_apply, conj_trivial, Circle.smul_def, smul_eq_mul] using
    fourier_cauchyKernel hj (hy i) (ξ i)

/-- Integration over a fundamental parallelotope of a periodization recovers
the full-space integral. Integrability alone justifies interchanging its
lattice sum and the integral. -/
private theorem unfold_translates (L : AddSubgroup (ι → ℝ)) [Countable L] {S : Set (ι → ℝ)}
    (hS : IsAddFundamentalDomain L S) {f : (ι → ℝ) → ℂ} (hf : Integrable f) :
    ∫ x in S, ∑' l : L, f (l.val + x) = ∫ x, f x := by
  rw [hS.integral_eq_tsum'' _ hf]
  apply integral_tsum
  · intro l
    exact (hf.comp_add_left l.val).aestronglyMeasurable.restrict
  · exact (hS.lintegral_eq_tsum'' (fun x ↦ ‖f x‖ₑ)).symm ▸ hf.hasFiniteIntegral.ne

/-- The Fourier integral on a period cell for a product of integrable
real-place factors, including the weight-one Hecke deformation. -/
theorem integral_periodized_prod (L : AddSubgroup (ι → ℝ)) [Countable L] {S : Set (ι → ℝ)}
    (hS : IsAddFundamentalDomain L S) (K : ι → ℝ → ℂ) (hK : ∀ i, Integrable (K i))
    (ξ : ι → ℝ) (hξ : ∀ l : L, periodPhase ξ l.val = 1) :
    ∫ x in S, periodPhase ξ x * ∑' l : L, ∏ i, K i (l.val i + x i) =
      ∏ i, 𝓕 (K i) (ξ i) := by
  let f (x : ι → ℝ) := periodPhase ξ x * ∏ i, K i (x i)
  have hkernel : Integrable (fun x : ι → ℝ ↦ ∏ i, K i (x i)) :=
    Integrable.fintype_prod (μ := fun _ ↦ volume) hK
  have hphase : Continuous (periodPhase ξ) := by unfold periodPhase; fun_prop
  have hf : Integrable f := hkernel.bdd_mul hphase.aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x ↦ (Circle.norm_coe _).le)
  have he (l : L) (x : ι → ℝ) : periodPhase ξ (l.val + x) = periodPhase ξ x := by
    have h := hξ l
    simp only [periodPhase, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add_rev,
      AddChar.map_add_eq_mul, Circle.coe_mul] at h ⊢
    rw [h, mul_one]
  calc
    _ = ∫ x, f x := by
      rw [← unfold_translates L hS hf]
      apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [← tsum_mul_left]
      exact tsum_congr fun l ↦ by simp only [f, he, Pi.add_apply]
    _ = _ := by
      simp_rw [f, periodPhase_prod, ← Finset.prod_mul_distrib]
      rw [integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) ↦ (𝐞 (-(ξ i * t)) : ℂ) * K i t)]
      rfl

/-- The Fourier coefficient of the periodized Eisenstein denominator over
a fundamental domain, with Lebesgue measure. Dividing this integral by
the covolume gives the probability-Haar coefficient. -/
theorem integral_periodized_cauchyKernel (L : AddSubgroup (ι → ℝ)) [Countable L] {S : Set (ι → ℝ)}
    (hS : IsAddFundamentalDomain L S) {j : ℕ} (hj : 1 ≤ j) {y : ι → ℝ} (hy : ∀ i, 0 < y i)
    (ξ : ι → ℝ) (hξ : ∀ l : L, periodPhase ξ l.val = 1) :
    ∫ x in S, periodPhase ξ x * ∑' l : L, ∏ i, cauchyKernel (j+1) (y i) (l.val i + x i) =
      ∏ i, (-2 * (π : ℂ) * I)^(j+1) * (((ξ i).toNNReal : ℂ)^j *
        cexp (-(2 * π * y i : ℝ) * (ξ i : ℂ)) / j.factorial) := by
  rw [integral_periodized_prod L hS (fun i ↦ cauchyKernel (j+1) (y i))
    (fun i ↦ integrable_cauchyKernel (by omega) (hy i)) ξ hξ]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_cauchyKernel hj (hy i) (ξ i)

end New.BrumerStark.EisensteinCusp
