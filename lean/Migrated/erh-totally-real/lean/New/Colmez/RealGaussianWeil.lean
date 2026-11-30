import New.Colmez.SL2Presentation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Weil representation of `SL₂(ℝ)` on Gaussians (a real place)

For a positive definite diagonal form `q(x) = ∑ s i · x i²` on `ℝ^ι` of even dimension `2m`
(`RealWeilDatum ι`) and the additive character `ψ_∞(t) = e^{-2πi t}` (the archimedean partner of
the finite characters `ERH.Colmez.localAddChar`), the operators

* `opN b φ (x) = ψ_∞(b q(x)) φ(x)`,
* `opM t φ (x) = t^m φ(t x)` (`t^m = sign(t)^m |t|^m`),
* `opW φ (x) = κ ∫ φ(y) ψ_∞(2 B(x, y)) dy`, `κ = (-i)^m ∏ √(2 s i)`,

act on the Gaussians `gauss a (x) = exp(-a q(x))`, `Re a > 0`, by

`opN b (gauss a) = gauss (a + 2πi b)`, `opM t (gauss a) = t^m gauss (t² a)`,
`opW (gauss a) = (-2πi / a)^m gauss (4π² / a)`.

Consumer: the archimedean component of the Weil representation of Yuan–Zhang §6.1, whose
Schwartz function at a real place is the standard Gaussian `exp(-2π q)` (`a = 2π`) and its
translates under `SL₂(ℝ)`; `New/Colmez/RealWeilHom.lean` assembles the homomorphism.
-/

noncomputable section

namespace ERH.Colmez

open Complex MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- A positive definite diagonal quadratic form of even dimension on `ℝ^ι`. -/
structure RealWeilDatum (ι : Type*) [Fintype ι] where
  /-- the coefficients -/
  s : ι → ℝ
  pos : ∀ i, 0 < s i
  /-- half the dimension -/
  m : ℕ
  card : Fintype.card ι = 2 * m

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

/-- The quadratic form `∑ s i · x i²`. -/
def q (x : ι → ℝ) : ℝ := ∑ i, D.s i * x i ^ 2

/-- The Gaussian `exp(-a q(x))`. -/
def gauss (a : ℂ) : (ι → ℝ) → ℂ := fun x ↦ cexp (-a * (D.q x : ℂ))

/-- `r(n(b))`. -/
def opN (b : ℝ) (φ : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun x ↦ cexp (-(2 * Real.pi * I * b) * (D.q x : ℂ)) * φ x

/-- `r(m(t))`. -/
def opM (t : ℝˣ) (φ : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun x ↦ ((t : ℝ) : ℂ) ^ D.m * φ fun i ↦ (t : ℝ) * x i

/-- The constant of the Weyl operator. -/
def kap : ℂ := (-I) ^ D.m * ∏ i, ((Real.sqrt (2 * D.s i) : ℝ) : ℂ)

/-- `r(w)`. -/
def opW (φ : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun x ↦ D.kap * ∫ y : ι → ℝ, φ y * cexp (∑ i, -(4 * Real.pi * I * D.s i * x i) * (y i : ℂ))

lemma opN_gauss (b : ℝ) (a : ℂ) : D.opN b (D.gauss a) = D.gauss (a + 2 * Real.pi * I * b) := by
  funext x
  simp only [opN, gauss]
  rw [← Complex.exp_add]
  congr 1
  ring

lemma q_smul (t : ℝ) (x : ι → ℝ) : D.q (fun i ↦ t * x i) = t ^ 2 * D.q x := by
  simp only [q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma opM_gauss (t : ℝˣ) (a : ℂ) :
    D.opM t (D.gauss a) = (((t : ℝ) : ℂ) ^ D.m) • D.gauss (((t : ℝ) : ℂ) ^ 2 * a) := by
  funext x
  simp only [opM, gauss, Pi.smul_apply, smul_eq_mul, q_smul]
  congr 2
  push_cast
  ring

/-- A positive real factor comes out of a complex power. -/
lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hz,
    log_ofReal_mul hr hz, ← Complex.exp_add, ofReal_log hr.le]
  congr 1
  ring

/-- The scalar of the Weyl operator on a Gaussian. -/
lemma kap_mul_prod {a : ℂ} (ha : a ≠ 0) :
    D.kap * ∏ i, (Real.pi / (a * D.s i)) ^ (1 / 2 : ℂ) = (-(2 * Real.pi * I) / a) ^ D.m := by
  have hterm (i : ι) : (Real.pi / (a * D.s i) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / D.s i) : ℝ) : ℂ) * (a⁻¹) ^ (1 / 2 : ℂ) := by
    have hpos : 0 < Real.pi / D.s i := div_pos Real.pi_pos (D.pos i)
    have hs : ((D.s i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (D.pos i).ne'
    have h1 : (Real.pi / (a * D.s i) : ℂ) = ((Real.pi / D.s i : ℝ) : ℂ) * a⁻¹ := by
      push_cast
      field_simp
    rw [h1, ofReal_mul_cpow hpos (inv_ne_zero ha), Real.sqrt_eq_rpow,
      Complex.ofReal_cpow hpos.le]
    push_cast
    rfl
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, D.card, kap]
  have h2 : ∀ i, ((Real.sqrt (2 * D.s i) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / D.s i) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := fun i ↦ by
    rw [← ofReal_mul, ← Real.sqrt_mul (by have := D.pos i; positivity)]
    congr 2
    have := (D.pos i).ne'
    field_simp
  have h3 : (∏ i, ((Real.sqrt (2 * D.s i) : ℝ) : ℂ)) *
      ∏ i, ((Real.sqrt (Real.pi / D.s i) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) ^ D.m := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [h2]
    rw [Finset.prod_const, Finset.card_univ, D.card, pow_mul, ← ofReal_pow,
      Real.sq_sqrt (by positivity)]
  have h4 : ((a⁻¹) ^ (1 / 2 : ℂ)) ^ (2 * D.m) = (a⁻¹) ^ D.m := by
    rw [pow_mul]
    congr 1
    have h5 : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
    rw [h5]
    exact cpow_nat_inv_pow _ two_ne_zero
  calc ((-I) ^ D.m * ∏ i, ((Real.sqrt (2 * D.s i) : ℝ) : ℂ)) *
        ((∏ i, ((Real.sqrt (Real.pi / D.s i) : ℝ) : ℂ)) * ((a⁻¹) ^ (1 / 2 : ℂ)) ^ (2 * D.m))
      = (-I) ^ D.m * ((∏ i, ((Real.sqrt (2 * D.s i) : ℝ) : ℂ)) *
          ∏ i, ((Real.sqrt (Real.pi / D.s i) : ℝ) : ℂ)) * ((a⁻¹) ^ (1 / 2 : ℂ)) ^ (2 * D.m) := by
        ring
    _ = (-(2 * Real.pi * I) / a) ^ D.m := by
        rw [h3, h4, ← mul_pow, ← mul_pow]
        congr 1
        push_cast
        field_simp

/-- The integrand of the Weyl operator on a Gaussian is integrable. -/
lemma integrable_gauss_mul {a : ℂ} (ha : 0 < a.re) (x : ι → ℝ) :
    Integrable fun y : ι → ℝ ↦
      D.gauss a y * cexp (∑ i, -(4 * Real.pi * I * D.s i * x i) * (y i : ℂ)) := by
  have hb : ∀ i, 0 < (a * (D.s i : ℂ)).re := fun i ↦ by
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_pos ha (D.pos i)
  have h := GaussianFourier.integrable_cexp_neg_sum_mul_add hb (fun i ↦ -(4 * Real.pi * I * D.s i * x i))
  refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [gauss, q]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The Weyl operator on a Gaussian.** -/
theorem opW_gauss {a : ℂ} (ha : 0 < a.re) :
    D.opW (D.gauss a) = ((-(2 * Real.pi * I) / a) ^ D.m) • D.gauss (4 * Real.pi ^ 2 / a) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb : ∀ i, 0 < (a * (D.s i : ℂ)).re := fun i ↦ by
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_pos ha (D.pos i)
  funext x
  have h := GaussianFourier.integral_cexp_neg_sum_mul_add hb (fun i ↦ -(4 * Real.pi * I * D.s i * x i))
  have hint : ∫ y : ι → ℝ, D.gauss a y *
      cexp (∑ i, -(4 * Real.pi * I * D.s i * x i) * (y i : ℂ)) =
      (∏ i, (Real.pi / (a * D.s i)) ^ (1 / 2 : ℂ)) * D.gauss (4 * Real.pi ^ 2 / a) x := by
    have h1 : (fun y : ι → ℝ ↦ D.gauss a y *
        cexp (∑ i, -(4 * Real.pi * I * D.s i * x i) * (y i : ℂ))) =
        fun y : ι → ℝ ↦ cexp (-∑ i, a * (D.s i : ℂ) * (y i : ℂ) ^ 2 +
          ∑ i, -(4 * Real.pi * I * D.s i * x i) * (y i : ℂ)) := by
      funext y
      simp only [gauss, q]
      rw [← Complex.exp_add]
      congr 2
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, h, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    simp only [q]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : ((D.s i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (D.pos i).ne'
    field_simp
    ring_nf
    rw [I_sq]
    ring
  change D.kap * ∫ y : ι → ℝ, D.gauss a y *
    cexp (∑ i, -(4 * Real.pi * I * D.s i * x i) * (y i : ℂ)) = _
  rw [hint, ← mul_assoc, D.kap_mul_prod ha0]
  rfl

end RealWeilDatum

end ERH.Colmez
