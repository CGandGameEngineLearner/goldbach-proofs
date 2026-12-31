import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp

/-! ## Section 1: Gaussian Positive-Definiteness of the Riesz Kernel -/

private lemma gaussian_fourier_1d {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ ξ : ℝ, Complex.exp ((-(ξ ^ 2 / (4 * t)) : ℝ) + (a * ξ : ℝ) * Complex.I) =
      ((Real.sqrt (4 * Real.pi * t) : ℝ) : ℂ) * (Real.exp (-t * a ^ 2) : ℂ) := by
  have hb : (-(4 * t : ℂ)⁻¹).re < 0 := by
    have : (-(4 * t : ℂ)⁻¹).re = -(4 * t)⁻¹ := by
      rw [Complex.neg_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [this]; exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))
  have hlhs : (fun ξ : ℝ => Complex.exp ((-(ξ ^ 2 / (4 * t)) : ℝ) + (a * ξ : ℝ) * Complex.I)) =
      fun ξ : ℝ => Complex.exp (-(4 * t : ℂ)⁻¹ * (ξ : ℂ) ^ 2 + ((a : ℂ) * Complex.I) * (ξ : ℂ) + 0) :=
    funext fun ξ => by congr 1; push_cast; ring
  have hpi : (↑Real.pi / -(-(4 * t : ℂ)⁻¹)) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt (4 * Real.pi * t) : ℝ) : ℂ) := by
    have hdiv : (↑Real.pi / -(-(4 * t : ℂ)⁻¹)) = ((4 * Real.pi * t : ℝ) : ℂ) := by
      rw [neg_neg, div_inv_eq_mul]; push_cast; ring
    have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hdiv, Real.sqrt_eq_rpow, hhalf, ← Complex.ofReal_cpow (by positivity)]
  have hexp : Complex.exp (0 - ((a : ℂ) * Complex.I) ^ 2 / (4 * -(4 * t : ℂ)⁻¹)) =
      (Real.exp (-t * a ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hI : ((a : ℂ) * Complex.I) ^ 2 = -((a : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
    rw [hI]; push_cast; field_simp [ht_ne]; ring
  rw [hlhs, integral_cexp_quadratic hb ((a : ℂ) * Complex.I) 0, hpi, hexp]

private lemma gaussian_fourier_ed {m : ℕ} {t : ℝ} (ht : 0 < t) (v : Ed m) :
    ∫ ξ : Ed m, ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) *
        Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I) =
      (((4 * Real.pi * t) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (Real.exp (-t * ‖v‖ ^ 2) : ℂ) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  have heq : ∫ ξ : Ed m, ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) *
        Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I) =
      ∫ x : Fin m → ℝ, ∏ i : Fin m,
        Complex.exp ((-(x i ^ 2 / (4 * t)) : ℝ) + (v i * x i : ℝ) * Complex.I) := by
    rw [← hmp.integral_comp']; refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
    have hnorm : ‖(MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm x‖ ^ 2 = ∑ i : Fin m, x i ^ 2 := by
      change ‖WithLp.toLp 2 x‖ ^ 2 = _; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by change ‖x i‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]
    have hinner : inner ℝ v ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm x) = ∑ i : Fin m, v i * x i := by
      change inner ℝ v (WithLp.toLp 2 x) = _; rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    rw [hnorm, hinner, ← Complex.exp_sum, Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    push_cast; simp
  rw [heq]
  have hpi := integral_fintype_prod_eq_prod (μ := fun _ : Fin m => (volume : Measure ℝ))
    (fun i x => Complex.exp ((-(x ^ 2 / (4 * t)) : ℝ) + (v i * x : ℝ) * Complex.I))
  change (∫ x : Fin m → ℝ, ∏ i : Fin m, _ ∂Measure.pi _) = _
  rw [hpi, Finset.prod_congr rfl fun i _ => gaussian_fourier_1d ht (v i),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [← Complex.ofReal_pow]; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  · rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

private lemma norm_charFun_le_univ {m : ℕ} (μ : Measure (Ed m)) [IsFiniteMeasure μ] (ξ : Ed m) :
    ‖charFun μ ξ‖ ≤ (μ univ).toReal := by
  rw [charFun_apply]
  exact (norm_integral_le_integral_norm _).trans (by simp [Complex.norm_exp_ofReal_mul_I, Measure.real])

private lemma integrable_gaussian_ed_div {m : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : Ed m => Real.exp (-‖ξ‖ ^ 2 / (4 * t))) volume :=
  (integrable_gaussian_ed (m := m) (t := (4 * t)⁻¹) (by positivity)).congr
    (ae_of_all volume fun ξ => congr_arg Real.exp (by ring))

private lemma gaussian_bilin_eq {m : ℕ} {t : ℝ} (ht : 0 < t)
    (μ₁ μ₂ : Measure (Ed m)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    ((∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁ : ℝ) : ℂ) =
      (((4 * Real.pi * t) ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ ξ : Ed m, ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) *
          (charFun μ₁ ξ * starRingEnd ℂ (charFun μ₂ ξ)) := by
  have hc_ne : (((4 * Real.pi * t) ^ ((m : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hpt : ∀ x y : Ed m, ((Real.exp (-t * ‖x - y‖ ^ 2) : ℝ) : ℂ) =
      (((4 * Real.pi * t) ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ ξ : Ed m, ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) *
          (Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) *
            starRingEnd ℂ (Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I))) := by
    intro x y
    rw [← inv_mul_cancel_left₀ hc_ne (Real.exp (-t * ‖x - y‖ ^ 2) : ℂ), ← gaussian_fourier_ed ht (x - y)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ => ?_); dsimp only; congr 1
    rw [inner_sub_left, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]; congr 1; push_cast; ring
  have hgauss : Integrable (fun ξ : Ed m => Real.exp (-‖ξ‖ ^ 2 / (4 * t))) volume :=
    integrable_gaussian_ed_div ht
  have hbound : Integrable (fun p : (Ed m × Ed m) × Ed m => Real.exp (-‖p.2‖ ^ 2 / (4 * t)))
      ((μ₁.prod μ₂).prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod hgauss).congr (ae_of_all _ fun _ => by simp)
  have hint_prod : Integrable (fun p : (Ed m × Ed m) × Ed m =>
      ((Real.exp (-‖p.2‖ ^ 2 / (4 * t)) : ℝ) : ℂ) *
        (Complex.exp ((inner ℝ p.1.1 p.2 : ℂ) * Complex.I) *
          starRingEnd ℂ (Complex.exp ((inner ℝ p.1.2 p.2 : ℂ) * Complex.I))))
      ((μ₁.prod μ₂).prod volume) :=
    hbound.mono' (by fun_prop) (ae_of_all _ fun p => by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl])
  have hlhs : ((∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁ : ℝ) : ℂ) =
      ∫ x, ∫ y, ((Real.exp (-t * ‖x - y‖ ^ 2) : ℝ) : ℂ) ∂μ₂ ∂μ₁ := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun _ => integral_complex_ofReal.symm)
  rw [hlhs]; simp_rw [hpt, integral_const_mul]; congr 1
  rw [← integral_prod _ hint_prod.integral_prod_left, integral_integral_swap hint_prod]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_); dsimp only
  have hi : Integrable (fun p : Ed m × Ed m =>
      Complex.exp ((inner ℝ p.1 ξ : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((inner ℝ p.2 ξ : ℂ) * Complex.I))) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun _ => by simp [Complex.norm_exp_ofReal_mul_I])
  rw [integral_const_mul]; congr 1; rw [integral_prod _ hi]
  simp_rw [integral_const_mul, integral_mul_const]
  rw [charFun_apply, charFun_apply]; congr 1; exact integral_conj

private lemma gaussian_quad_form_eq {m : ℕ} {t : ℝ} (ht : 0 < t)
    (μ ν : Measure (Ed m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ ∂μ) +
      (∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂ν ∂ν) -
      2 * (∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂ν ∂μ) =
    ((4 * Real.pi * t) ^ ((m : ℝ) / 2))⁻¹ *
      ∫ ξ : Ed m, Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2 := by
  have hgauss : Integrable (fun ξ : Ed m => Real.exp (-‖ξ‖ ^ 2 / (4 * t))) volume :=
    integrable_gaussian_ed_div ht
  have hsymm : ∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂ν ∂μ =
      ∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ ∂ν := by
    have hint : Integrable (fun p : Ed m × Ed m => Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) (μ.prod ν) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.1 - p.2‖]))
    rw [integral_integral_swap hint]
    exact integral_congr_ae (ae_of_all _ fun _ =>
      integral_congr_ae (ae_of_all _ fun _ => by dsimp only; rw [norm_sub_rev]))
  have hint_c : ∀ (μ₁ μ₂ : Measure (Ed m)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      Integrable (fun ξ : Ed m => ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) *
        (charFun μ₁ ξ * starRingEnd ℂ (charFun μ₂ ξ))) volume := by
    intro μ₁ μ₂ _ _
    refine (hgauss.const_mul ((μ₁ univ).toReal * (μ₂ univ).toReal)).mono'
      (AEStronglyMeasurable.mul (by fun_prop) (AEStronglyMeasurable.mul
        (continuous_charFun (μ := μ₁)).aestronglyMeasurable
        (continuous_star.comp (continuous_charFun (μ := μ₂))).aestronglyMeasurable))
      (ae_of_all _ fun ξ => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, RCLike.norm_conj]
    have hmul := mul_le_mul (norm_charFun_le_univ μ₁ ξ) (norm_charFun_le_univ μ₂ ξ)
      (norm_nonneg _) ENNReal.toReal_nonneg
    nlinarith [Real.exp_pos (-‖ξ‖ ^ 2 / (4 * t))]
  have hcomb :
      (((∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ ∂μ) +
        (∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂ν ∂ν) -
        2 * (∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂ν ∂μ) : ℝ) : ℂ) =
      (((4 * Real.pi * t) ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ ξ : Ed m, ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (2 : ℂ) * ↑(∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂ν ∂μ) =
        ↑(∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂ν ∂μ) +
        ↑(∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ ∂ν) by rw [hsymm]; ring,
      gaussian_bilin_eq ht μ μ, gaussian_bilin_eq ht ν ν, gaussian_bilin_eq ht μ ν,
      gaussian_bilin_eq ht ν μ, ← mul_add, ← mul_add, ← mul_sub]
    congr 1
    let g₁ : Ed m → ℂ := fun ξ => ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) * (charFun μ ξ * starRingEnd ℂ (charFun μ ξ))
    let g₂ : Ed m → ℂ := fun ξ => ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) * (charFun ν ξ * starRingEnd ℂ (charFun ν ξ))
    let g₃ : Ed m → ℂ := fun ξ => ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) * (charFun μ ξ * starRingEnd ℂ (charFun ν ξ))
    let g₄ : Ed m → ℂ := fun ξ => ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) : ℝ) : ℂ) * (charFun ν ξ * starRingEnd ℂ (charFun μ ξ))
    have hg1 : Integrable g₁ volume := hint_c μ μ; have hg2 : Integrable g₂ volume := hint_c ν ν
    have hg3 : Integrable g₃ volume := hint_c μ ν; have hg4 : Integrable g₄ volume := hint_c ν μ
    have h12 : (∫ ξ, g₁ ξ) + (∫ ξ, g₂ ξ) = ∫ ξ, (g₁ + g₂) ξ := (integral_add hg1 hg2).symm
    have h34 : (∫ ξ, g₃ ξ) + (∫ ξ, g₄ ξ) = ∫ ξ, (g₃ + g₄) ξ := (integral_add hg3 hg4).symm
    calc ((∫ ξ, g₁ ξ) + (∫ ξ, g₂ ξ)) - ((∫ ξ, g₃ ξ) + (∫ ξ, g₄ ξ))
        = ∫ ξ, ((g₁ + g₂) ξ - (g₃ + g₄) ξ) := by rw [h12, h34, ← integral_sub (hg1.add hg2) (hg3.add hg4)]
      _ = ∫ ξ : Ed m, ((Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2 : ℝ) : ℂ) := by
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          simp only [Pi.add_apply, g₁, g₂, g₃, g₄]
          rw [Complex.ofReal_mul, show ((‖charFun μ ξ - charFun ν ξ‖ ^ 2 : ℝ) : ℂ) =
              (charFun μ ξ - charFun ν ξ) * starRingEnd ℂ (charFun μ ξ - charFun ν ξ) by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq], map_sub]; ring
  have hre := congr_arg Complex.re hcomb
  simp only [Complex.ofReal_re, integral_complex_ofReal] at hre
  rw [hre, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma lintegral_gaussian_tonelli {m : ℕ} {s : ℝ} (hs : 0 < s)
    (μ₁ μ₂ : Measure (Ed m)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁) * t ^ (s / 2 - 1)) =
      ENNReal.ofReal (Real.Gamma (s / 2)) *
        ∫⁻ x, ∫⁻ y, (ENNReal.ofReal ‖x - y‖) ^ (-s) ∂μ₂ ∂μ₁ := by
  have h1 : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal ((∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁) * t ^ (s / 2 - 1)) =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-t * ‖x - y‖ ^ 2) * t ^ (s / 2 - 1)) ∂μ₂ ∂μ₁ := by
    intro t ht; have htp : 0 < t := ht
    have hxy : ∀ x, Integrable (fun y => Real.exp (-t * ‖x - y‖ ^ 2)) μ₂ := fun x =>
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y‖]))
    have hm_int : Measurable (fun x : Ed m => ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂) :=
      (by fun_prop : Measurable (fun p : Ed m × Ed m => Real.exp (-t * ‖p.1 - p.2‖ ^ 2))).stronglyMeasurable.integral_prod_right'.measurable
    have hx : Integrable (fun x => ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂) μ₁ :=
      (integrable_const (μ₂ univ).toReal).mono' hm_int.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
        calc ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂ ≤ ∫ _ : Ed m, (1 : ℝ) ∂μ₂ :=
              integral_mono (hxy x) (integrable_const 1) fun y =>
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y‖])
          _ = (μ₂ univ).toReal := by simp [Measure.real])
    have hm_of : Measurable (fun x : Ed m => ENNReal.ofReal (∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂)) :=
      ENNReal.continuous_ofReal.measurable.comp hm_int
    rw [ENNReal.ofReal_mul (integral_nonneg fun _ => integral_nonneg fun _ => (Real.exp_pos _).le),
      ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun _ => integral_nonneg fun _ => (Real.exp_pos _).le),
      ← lintegral_mul_const _ hm_of]
    refine lintegral_congr fun x => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hxy x) (ae_of_all _ fun _ => (Real.exp_pos _).le),
      ← lintegral_mul_const _ (by fun_prop)]
    exact lintegral_congr fun _ => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [setLIntegral_congr_fun measurableSet_Ioi h1,
    setLIntegral_congr_fun measurableSet_Ioi fun t _ =>
      (lintegral_prod (fun p : Ed m × Ed m =>
        ENNReal.ofReal (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) * t ^ (s / 2 - 1))) (by fun_prop)).symm,
    lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μ₁.prod μ₂)
      (f := fun t (p : Ed m × Ed m) => ENNReal.ofReal (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) * t ^ (s / 2 - 1)))
      (by fun_prop : Measurable (fun q : ℝ × (Ed m × Ed m) =>
        ENNReal.ofReal (Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2) * q.1 ^ (s / 2 - 1)))).aemeasurable,
    lintegral_congr fun _ => (ennreal_rpow_neg_eq_gamma_lintegral hs (norm_nonneg _)).symm,
    lintegral_const_mul _ (by fun_prop), lintegral_prod _ (by fun_prop)]

/-- Strict positive-definiteness of the Riesz kernel on compactly supported probability measures. -/
theorem riesz_strict_pos_def_prob {m : ℕ} (hm : 2 ≤ m) {s I : ℝ}
    (hs : 0 < s) (hs_lt : s < (m : ℝ))
    {K : Set (Ed m)} (hK : IsCompact K)
    {μ ν : Measure (Ed m)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0)
    (hν_pot : ∀ x ∈ K, ∫⁻ y, (ENNReal.ofReal ‖x - y‖) ^ (-s) ∂ν = ENNReal.ofReal I)
    (hμ_en : ∫⁻ x, ∫⁻ y, (ENNReal.ofReal ‖x - y‖) ^ (-s) ∂μ ∂μ ≤ ENNReal.ofReal I) :
    μ = ν := by
  let _ := hm; let _ := hs_lt; let _ := hK
  let f : Measure (Ed m) → Measure (Ed m) → ℝ → ℝ := fun μ₁ μ₂ t =>
    (∫ x, ∫ y, Real.exp (-t * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁) * t ^ (s / 2 - 1)
  have hfin : ENNReal.ofReal (Real.Gamma (s / 2)) * ENNReal.ofReal I < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hA : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f μ μ t) ≤
      ENNReal.ofReal (Real.Gamma (s / 2)) * ENNReal.ofReal I := by
    rw [lintegral_gaussian_tonelli hs μ μ]; exact mul_le_mul_right hμ_en _
  have hpot : ∀ (μ₁ : Measure (Ed m)) [IsProbabilityMeasure μ₁], μ₁ Kᶜ = 0 →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f μ₁ ν t) =
      ENNReal.ofReal (Real.Gamma (s / 2)) * ENNReal.ofReal I := by
    intro μ₁ _ hμ₁K
    rw [lintegral_gaussian_tonelli hs μ₁ ν]; congr 1
    have hae : ∀ᵐ x ∂μ₁, ∫⁻ y, (ENNReal.ofReal ‖x - y‖) ^ (-s) ∂ν = ENNReal.ofReal I := by
      filter_upwards [ae_iff.mpr hμ₁K] with x hx; exact hν_pot x hx
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hB := hpot μ hμK; have hC := hpot ν hνK
  have hnn : ∀ μ₁ μ₂ t, t ∈ Ioi (0 : ℝ) → 0 ≤ f μ₁ μ₂ t := fun _ _ t ht =>
    mul_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
      (Real.rpow_nonneg ht.le _)
  have hint_f : ∀ (μ₁ μ₂ : Measure (Ed m)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f μ₁ μ₂ t) < ⊤ → IntegrableOn (f μ₁ μ₂) (Ioi 0) volume := by
    intro μ₁ μ₂ _ _ hlt
    have h0 : Measurable (fun q : (ℝ × Ed m) × Ed m => Real.exp (-q.1.1 * ‖q.1.2 - q.2‖ ^ 2)) := by fun_prop
    refine ⟨((h0.stronglyMeasurable.integral_prod_right'.measurable.stronglyMeasurable.integral_prod_right'.measurable).mul
      (by fun_prop)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]; exact hlt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hnn μ₁ μ₂ t ht
  have hIntA := hint_f μ μ (lt_of_le_of_lt hA hfin)
  have hIntB := hint_f μ ν (hB ▸ hfin); have hIntC := hint_f ν ν (hC ▸ hfin)
  let Q : ℝ → ℝ := fun t => f μ μ t + f ν ν t - 2 * f μ ν t
  have hIntQ : IntegrableOn Q (Ioi 0) volume := (hIntA.add hIntC).sub (hIntB.const_mul 2)
  have hQ_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ Q t := by
    intro t ht; have htp : 0 < t := ht
    have hq : Q t = (((4 * Real.pi * t) ^ ((m : ℝ) / 2))⁻¹ *
        ∫ ξ : Ed m, Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2) *
        t ^ (s / 2 - 1) := by rw [← gaussian_quad_form_eq htp μ ν]; dsimp [Q, f]; ring
    rw [hq]
    have h2 : 0 ≤ ∫ ξ : Ed m, Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2 :=
      integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have h3 : 0 ≤ t ^ (s / 2 - 1) := Real.rpow_nonneg htp.le _
    positivity
  have hval : ∀ (μ₁ μ₂ : Measure (Ed m)), IntegrableOn (f μ₁ μ₂) (Ioi 0) volume →
      ∫ t in Ioi (0 : ℝ), f μ₁ μ₂ t = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f μ₁ μ₂ t)).toReal := fun μ₁ μ₂ hi => by
    rw [← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi (hnn μ₁ μ₂)),
      ofReal_integral_eq_lintegral_ofReal hi
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hnn μ₁ μ₂ t ht)]
  have hIntQ_zero : ∫ t in Ioi (0 : ℝ), Q t = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioi hQ_nn)
    have hAC : ∫ t in Ioi (0 : ℝ), (f μ μ + f ν ν) t =
        (∫ t in Ioi (0 : ℝ), f μ μ t) + ∫ t in Ioi (0 : ℝ), f ν ν t := by
      simpa only [Pi.add_apply] using integral_add hIntA hIntC
    have heq : ∫ t in Ioi (0 : ℝ), Q t =
        (∫ t in Ioi (0 : ℝ), f μ μ t) + (∫ t in Ioi (0 : ℝ), f ν ν t) - 2 * ∫ t in Ioi (0 : ℝ), f μ ν t := by
      change ∫ t in Ioi (0 : ℝ), (f μ μ + f ν ν) t - 2 * f μ ν t = _
      rw [integral_sub (hIntA.add hIntC) (hIntB.const_mul 2), hAC, integral_const_mul]
    rw [heq, hval μ μ hIntA, hval μ ν hIntB, hval ν ν hIntC, hB, hC]
    linarith [ENNReal.toReal_mono hfin.ne hA]
  have hQ_ae : Q =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hQ_nn t ht) hIntQ).mp hIntQ_zero
  have hex : ∃ t : ℝ, t ∈ Ioi (0 : ℝ) ∧ Q t = 0 := by
    have hne : (volume.restrict (Ioi (0 : ℝ))) ≠ 0 := fun h0 => by
      have h1 : (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) = 0 := by simp [h0]
      rw [Measure.restrict_apply_self] at h1; simp [Real.volume_Ioi] at h1
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.mpr hne
    have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ Ioi (0 : ℝ) ∧ Q t = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hQ_ae] with t ht hqt; exact ⟨ht, hqt⟩
    exact hae.exists
  rcases hex with ⟨t₀, ht₀, hQt₀⟩
  have ht₀p : 0 < t₀ := ht₀
  have hquad_zero : ∫ ξ : Ed m, Real.exp (-‖ξ‖ ^ 2 / (4 * t₀)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2 = 0 := by
    rw [show Q t₀ = (((4 * Real.pi * t₀) ^ ((m : ℝ) / 2))⁻¹ *
        ∫ ξ : Ed m, Real.exp (-‖ξ‖ ^ 2 / (4 * t₀)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2) *
        t₀ ^ (s / 2 - 1) by rw [← gaussian_quad_form_eq ht₀p μ ν]; dsimp [Q, f]; ring] at hQt₀
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hQt₀).resolve_right (Real.rpow_pos_of_pos ht₀p _).ne')).resolve_left (by positivity)
  have hcont : Continuous (fun ξ : Ed m => Real.exp (-‖ξ‖ ^ 2 / (4 * t₀)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2) :=
    (by fun_prop : Continuous fun ξ : Ed m => Real.exp (-‖ξ‖ ^ 2 / (4 * t₀))).mul
      (((continuous_charFun (μ := μ)).sub (continuous_charFun (μ := ν))).norm.pow 2)
  have hgauss : Integrable (fun ξ : Ed m => Real.exp (-‖ξ‖ ^ 2 / (4 * t₀))) volume :=
    integrable_gaussian_ed_div ht₀p
  have hint_ξ : Integrable (fun ξ : Ed m => Real.exp (-‖ξ‖ ^ 2 / (4 * t₀)) * ‖charFun μ ξ - charFun ν ξ‖ ^ 2) volume :=
    (hgauss.const_mul (4 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have h1 : ‖charFun μ ξ‖ ≤ 1 := by simpa using norm_charFun_le_univ μ ξ
      have h2 : ‖charFun ν ξ‖ ≤ 1 := by simpa using norm_charFun_le_univ ν ξ
      have h3 : ‖charFun μ ξ - charFun ν ξ‖ ≤ 2 := by linarith [norm_sub_le (charFun μ ξ) (charFun ν ξ)]
      have h4 : ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (charFun μ ξ - charFun ν ξ)]
      nlinarith [Real.exp_pos (-‖ξ‖ ^ 2 / (4 * t₀))])
  have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hint_ξ).mp hquad_zero
  exact Measure.ext_of_charFun (funext fun ξ =>
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (congr_fun ((hcont.ae_eq_iff_eq volume continuous_const).mp hzero_ae) ξ)).resolve_left
        (Real.exp_pos _).ne'))))

/-- Continuous truncated Riesz kernel `min M (r ^ (-s))` with value `M` at `r ≤ 0`. -/
noncomputable def rieszTrunc (M s r : ℝ) : ℝ :=
  if r ≤ 0 then M else min M (r ^ (-s))

theorem rieszTrunc_eq_max_rpow {M s r : ℝ} (hM : 0 < M) (hs : 0 < s) (hr : 0 ≤ r) :
    rieszTrunc M s r = (max r (M ^ (-s⁻¹))) ^ (-s) := by
  have hc : 0 < M ^ (-s⁻¹) := Real.rpow_pos_of_pos hM _
  have hcpow : (M ^ (-s⁻¹)) ^ (-s) = M := by
    rw [← Real.rpow_mul hM.le, show (-s⁻¹) * (-s) = 1 by field_simp [hs.ne'], Real.rpow_one]
  unfold rieszTrunc
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp [max_eq_right hc.le, hcpow]
  · simp only [not_le.mpr hrp, ite_false]
    rcases le_total r (M ^ (-s⁻¹)) with hle | hge
    · rw [max_eq_right hle, hcpow, min_eq_left]
      exact hcpow ▸ Real.rpow_le_rpow_of_nonpos hrp hle (neg_lt_zero.mpr hs).le
    · rw [max_eq_left hge, min_eq_right]
      exact (Real.rpow_le_rpow_of_nonpos hc hge (neg_lt_zero.mpr hs).le).trans hcpow.le

theorem continuous_rieszTrunc {M s : ℝ} (hM : 0 < M) (hs : 0 < s) :
    Continuous (fun r : ℝ => rieszTrunc M s |r|) := by
  rw [show (fun r : ℝ => rieszTrunc M s |r|) = fun r => (max |r| (M ^ (-s⁻¹))) ^ (-s) from
    funext fun r => rieszTrunc_eq_max_rpow hM hs (abs_nonneg r)]
  exact Continuous.rpow_const (continuous_abs.max continuous_const) fun _ =>
    Or.inl (lt_of_lt_of_le (Real.rpow_pos_of_pos hM _) (le_max_right _ _)).ne'

private lemma measure_singleton_of_noAtoms {m : ℕ} {μ : Measure (Ed m)} [NoAtoms μ] (x : Ed m) :
    μ {x} = 0 := by
  by_contra hne
  refine NoAtoms.not_isAtom (μ := μ) {x}
    ⟨measurableSet_singleton x, pos_iff_ne_zero.mpr hne, fun t hsub _ => ?_⟩
  rcases subset_singleton_iff_eq.mp hsub with rfl | rfl
  · exact Or.inl measure_empty
  · exact Or.inr (by simp)

theorem riesz_energy_eq_of_le_const_pot {m : ℕ} (hm : 2 ≤ m) {s I : ℝ}
    (hs : 0 < s) (hs_lt : s < (m : ℝ))
    {K : Set (Ed m)} (hK : IsCompact K)
    {μ ν : Measure (Ed m)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NoAtoms ν]
    (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0)
    (hν_int : ∀ x ∈ K, Integrable (fun y => ‖x - y‖ ^ (-s)) ν)
    (hν_pot : ∀ x ∈ K, ∫ y, ‖x - y‖ ^ (-s) ∂ν = I)
    (hμ_trunc : ∀ M : ℝ, 0 < M → ∫ x, ∫ y, rieszTrunc M s ‖x - y‖ ∂μ ∂μ ≤ I) :
    μ = ν := by
  have hν_enn : ∀ x ∈ K, ∫⁻ y, (ENNReal.ofReal ‖x - y‖) ^ (-s) ∂ν = ENNReal.ofReal I := by
    intro x hx; rw [← hν_pot x hx]
    have hne : ∀ᵐ y ∂ν, y ≠ x := by
      rw [ae_iff, show {y : Ed m | ¬ y ≠ x} = {x} by ext y; simp]
      exact measure_singleton_of_noAtoms x
    rw [lintegral_congr_ae (hne.mono fun y hy =>
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)))]
    exact (ofReal_integral_eq_lintegral_ofReal (hν_int x hx)
      (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
  have hμ_enn : ∫⁻ x, ∫⁻ y, (ENNReal.ofReal ‖x - y‖) ^ (-s) ∂μ ∂μ ≤ ENNReal.ofReal I := by
    have hsup : ∀ p : Ed m × Ed m, (ENNReal.ofReal ‖p.1 - p.2‖) ^ (-s) =
        ⨆ n : ℕ, ENNReal.ofReal (rieszTrunc ((n : ℝ) + 1) s ‖p.1 - p.2‖) := by
      intro p
      rcases eq_or_lt_of_le (norm_nonneg (p.1 - p.2)) with h0 | hpos
      · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)]
        symm; rw [iSup_eq_top]; intro b hb
        rcases ENNReal.exists_nat_gt hb.ne with ⟨n, hn⟩
        refine ⟨n, ?_⟩; simp only [rieszTrunc, le_refl, ite_true]
        calc b < (n : ℝ≥0∞) := hn
          _ ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast]; exact le_self_add
      · rw [ENNReal.ofReal_rpow_of_pos hpos]
        refine le_antisymm ?_ (iSup_le fun n => by
          simp only [rieszTrunc, not_le.mpr hpos, ite_false]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
        rcases exists_nat_gt (‖p.1 - p.2‖ ^ (-s)) with ⟨n, hn⟩
        refine le_iSup_of_le n ?_
        have hle : ‖p.1 - p.2‖ ^ (-s) ≤ (n : ℝ) + 1 := by linarith
        simp [rieszTrunc, not_le.mpr hpos, min_eq_right hle]
    have hmono : Monotone (fun n : ℕ => fun p : Ed m × Ed m =>
        ENNReal.ofReal (rieszTrunc ((n : ℝ) + 1) s ‖p.1 - p.2‖)) := by
      intro a b hab p; apply ENNReal.ofReal_le_ofReal; unfold rieszTrunc
      split_ifs
      · exact_mod_cast Nat.add_le_add_right hab 1
      · exact min_le_min (by exact_mod_cast Nat.add_le_add_right hab 1) le_rfl
    have hcont_n : ∀ n : ℕ, Continuous (fun p : Ed m × Ed m => rieszTrunc ((n : ℝ) + 1) s ‖p.1 - p.2‖) := fun n => by
      rw [show (fun p : Ed m × Ed m => rieszTrunc ((n : ℝ) + 1) s ‖p.1 - p.2‖) =
          fun p => rieszTrunc ((n : ℝ) + 1) s |‖p.1 - p.2‖| from funext fun p => by rw [abs_of_nonneg (norm_nonneg _)]]
      exact (continuous_rieszTrunc (by positivity) hs).comp (continuous_fst.sub continuous_snd).norm
    have hm : ∀ n : ℕ, Measurable (fun p : Ed m × Ed m =>
        ENNReal.ofReal (rieszTrunc ((n : ℝ) + 1) s ‖p.1 - p.2‖)) := fun n =>
      ENNReal.continuous_ofReal.measurable.comp (hcont_n n).measurable
    rw [← lintegral_prod (fun p : Ed m × Ed m => (ENNReal.ofReal ‖p.1 - p.2‖) ^ (-s)) (by fun_prop),
      show (fun p : Ed m × Ed m => (ENNReal.ofReal ‖p.1 - p.2‖) ^ (-s)) =
        fun p => ⨆ n : ℕ, ENNReal.ofReal (rieszTrunc ((n : ℝ) + 1) s ‖p.1 - p.2‖) from funext hsup,
      lintegral_iSup hm hmono]
    refine iSup_le fun n => ?_
    have hMpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnn : ∀ p : Ed m × Ed m, 0 ≤ rieszTrunc ((n : ℝ) + 1) s ‖p.1 - p.2‖ := fun p => by
      rw [rieszTrunc_eq_max_rpow hMpos hs (norm_nonneg _)]
      exact Real.rpow_nonneg (le_trans (Real.rpow_pos_of_pos hMpos _).le (le_max_right _ _)) _
    have hint_p : Integrable (fun p : Ed m × Ed m => rieszTrunc ((n : ℝ) + 1) s ‖p.1 - p.2‖) (μ.prod μ) :=
      (integrable_const ((n : ℝ) + 1)).mono' (hcont_n n).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (hnn p)]; unfold rieszTrunc; split_ifs; exacts [le_rfl, min_le_left _ _])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_p (ae_of_all _ hnn), integral_prod _ hint_p]
    exact ENNReal.ofReal_le_ofReal (hμ_trunc ((n : ℝ) + 1) hMpos)
  exact riesz_strict_pos_def_prob hm hs hs_lt hK hμK hνK hν_enn hμ_enn

/-! ## Section 3: Exact Real-Space Riesz Inversion -/

/-- Normalization constant for `L_α` on the Poisson profile `(1 + ‖w‖^2)^(-(d-α)/2)`. -/
noncomputable def c_prof (d : ℕ) (α : ℝ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) /
    (Real.Gamma (((d : ℝ) + α) / 2) * Real.Gamma (((d : ℝ) - α) / 2)) *
    ∫ w in Ioi (0 : ℝ), w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2))

/-- Exact real-space Riesz inversion constant. -/
noncomputable def invConst (d : ℕ) (α : ℝ) : ℝ :=
  c_prof d α * ∫ u : Ed d, (1 + ‖u‖ ^ 2) ^ (-((d : ℝ) + α) / 2)

private lemma one_sub_rpow_le_mul {p x : ℝ} (hp : 1 ≤ p) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (1 - x) ^ p ≤ p * x := by
  rcases eq_or_lt_of_le hx0 with rfl | hxp
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · simp [Real.zero_rpow (by linarith : p ≠ 0), hp]
  have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Icc (1 - x) 1) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by dsimp; linarith [ht.1])
  have hderiv : ∀ t ∈ Ioo (1 - x) 1, HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t :=
    fun t ht => by simpa [mul_one] using (hasDerivAt_id t).rpow_const (Or.inl (by dsimp; linarith [ht.1]))
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p) (fun t => p * t ^ (p - 1))
      (by linarith : 1 - x < 1) hcont hderiv with ⟨c, hc, hslope⟩
  have hc1 : c ^ (p - 1) ≤ 1 := Real.rpow_le_one (by linarith [hc.1]) hc.2.le (by linarith)
  have hle : (1 - (1 - x) ^ p) / x ≤ p := by
    have h1 : (1 - (1 - x) ^ p) / x = p * c ^ (p - 1) := by
      rw [hslope, Real.one_rpow]; congr 1; ring
    rw [h1]; nlinarith
  exact (div_le_iff₀ hxp).mp hle

private lemma integrableOn_rpow_div_one_add_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun τ : ℝ => τ ^ (α / 2 - 1) / (τ + 1)) (Ioi 0) volume := by
  have hmeas : Measurable (fun τ : ℝ => τ ^ (α / 2 - 1) / (τ + 1)) := by measurability
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hg : IntegrableOn (fun τ : ℝ => Real.exp 1 * (Real.exp (-τ) * τ ^ (α / 2 - 1))) (Ioc 0 1) volume :=
      ((Real.GammaIntegral_convergent (half_pos hα0)).mono_set Ioc_subset_Ioi_self).const_mul (Real.exp 1)
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτp : 0 < τ := hτ.1
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hτp.le _) (by linarith))]
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-τ) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hτ.2])
    calc τ ^ (α / 2 - 1) / (τ + 1) ≤ τ ^ (α / 2 - 1) := div_le_self (Real.rpow_nonneg hτp.le _) (by linarith)
      _ ≤ (Real.exp 1 * Real.exp (-τ)) * τ ^ (α / 2 - 1) := le_mul_of_one_le_left (Real.rpow_nonneg hτp.le _) hexp
      _ = Real.exp 1 * (Real.exp (-τ) * τ ^ (α / 2 - 1)) := by ring
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : α / 2 - 2 < -1) zero_lt_one).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτp : 0 < τ := lt_trans zero_lt_one hτ
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hτp.le _) (by linarith))]
    calc τ ^ (α / 2 - 1) / (τ + 1) ≤ τ ^ (α / 2 - 1) / τ :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hτp.le _) hτp (by linarith)
      _ = τ ^ (α / 2 - 2) := by
          conv_lhs => arg 2; rw [← Real.rpow_one τ]
          rw [← Real.rpow_sub hτp]; congr 1; ring

private lemma integrableOn_cprof_integrand {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun w : ℝ => w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2))) (Ioi 0) volume := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hmeas : Measurable (fun w : ℝ => w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2))) := by
    measurability
  refine ((integrableOn_rpow_div_one_add_Ioi hα0 hα1).const_mul ((d : ℝ) / 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hwp : 0 < w := hw
  have hw1 : w + 1 ≠ 0 := by linarith
  have h1w : 1 + w ≠ 0 := by linarith
  have hfrac : w / (1 + w) = 1 - 1 / (w + 1) := by field_simp [hw1, h1w]; ring
  have hnn : 0 ≤ 1 - (w / (1 + w)) ^ ((d : ℝ) / 2) := by
    have hle1 : w / (1 + w) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith [Real.rpow_le_one (div_nonneg hwp.le (by linarith)) hle1 (by linarith : (0 : ℝ) ≤ (d : ℝ) / 2)]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hwp.le _) hnn), hfrac]
  have h1 := one_sub_rpow_le_mul hd1 (x := 1 / (w + 1)) (by positivity)
    ((div_le_one (by linarith)).mpr (by linarith))
  calc w ^ (α / 2 - 1) * (1 - (1 - 1 / (w + 1)) ^ ((d : ℝ) / 2))
      ≤ w ^ (α / 2 - 1) * ((d : ℝ) / 2 * (1 / (w + 1))) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hwp.le _)
    _ = (d : ℝ) / 2 * (w ^ (α / 2 - 1) / (w + 1)) := by ring

theorem c_prof_pos {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < c_prof d α := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold c_prof
  have hpre : 0 < Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) /
      (Real.Gamma (((d : ℝ) + α) / 2) * Real.Gamma (((d : ℝ) - α) / 2)) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  refine mul_pos hpre ?_
  let g : ℝ → ℝ := fun w => w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2))
  have hg_int := integrableOn_cprof_integrand hd hα0 hα1
  have hg_nn : ∀ w ∈ Ioi (0 : ℝ), 0 ≤ g w := fun w hw => by
    have hwp : 0 < w := hw
    have hle1 : w / (1 + w) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact mul_nonneg (Real.rpow_nonneg hwp.le _)
      (sub_nonneg.mpr (Real.rpow_le_one (div_nonneg hwp.le (by linarith)) hle1 (by linarith)))
  have hc₀ : 0 < (2 : ℝ) ^ (α / 2 - 1) * (1 - (2 / 3 : ℝ) ^ ((d : ℝ) / 2)) := by
    have hlt1 : (2 / 3 : ℝ) ^ ((d : ℝ) / 2) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (by linarith)
  have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun w hw => lt_trans zero_lt_one hw.1
  have hle_int : ∫ w in Ioo (1 : ℝ) 2, g w ≤ ∫ w in Ioi (0 : ℝ), g w :=
    setIntegral_mono_set hg_int (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw; exact hg_nn w hw)
      (Eventually.of_forall hsub)
  have hlow : (2 : ℝ) ^ (α / 2 - 1) * (1 - (2 / 3 : ℝ) ^ ((d : ℝ) / 2)) ≤ ∫ w in Ioo (1 : ℝ) 2, g w := by
    calc (2 : ℝ) ^ (α / 2 - 1) * (1 - (2 / 3 : ℝ) ^ ((d : ℝ) / 2))
        = ∫ _ in Ioo (1 : ℝ) 2, ((2 : ℝ) ^ (α / 2 - 1) * (1 - (2 / 3 : ℝ) ^ ((d : ℝ) / 2))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by norm_num)]; norm_num
      _ ≤ ∫ w in Ioo (1 : ℝ) 2, g w := by
          refine setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
            (hg_int.mono_set hsub) measurableSet_Ioo fun w hw => ?_
          have hw1 : (2 : ℝ) ^ (α / 2 - 1) ≤ w ^ (α / 2 - 1) :=
            Real.rpow_le_rpow_of_nonpos (lt_trans zero_lt_one hw.1) hw.2.le (by linarith)
          have hfr : w / (1 + w) ≤ 2 / 3 := by
            rw [div_le_div_iff₀ (by linarith [hw.1]) (by norm_num)]; linarith [hw.2]
          have hw2 : 1 - (2 / 3 : ℝ) ^ ((d : ℝ) / 2) ≤ 1 - (w / (1 + w)) ^ ((d : ℝ) / 2) :=
            sub_le_sub_left (Real.rpow_le_rpow (div_nonneg (by linarith [hw.1]) (by linarith [hw.1])) hfr (by linarith)) 1
          exact mul_le_mul hw1 hw2 (sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)))
            (Real.rpow_nonneg (by linarith [hw.1]) _)
  exact lt_of_lt_of_le hc₀ (hlow.trans hle_int)

theorem invConst_pos {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < invConst d α := by
  unfold invConst
  refine mul_pos (c_prof_pos hd hα0 hα1) ?_
  have hint : Integrable (fun u : Ed d => (1 + ‖u‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) volume := by
    have hlt : (Module.finrank ℝ (Ed d) : ℝ) < (d : ℝ) + α := by
      rw [finrank_euclideanSpace_fin]; linarith
    exact integrable_rpow_neg_one_add_norm_sq hlt
  have hcont : Continuous (fun u : Ed d => (1 + ‖u‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) :=
    Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2)) fun u =>
      Or.inl (by positivity : 1 + ‖u‖ ^ 2 ≠ 0)
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun u => Real.rpow_nonneg (by positivity) _) (x := 0) (by positivity)

private lemma poisson_profile_bdd_lip {d : ℕ} {s : ℝ} (hs : 0 < s) :
    (∀ w : Ed d, |(1 + ‖w‖ ^ 2) ^ (-s / 2)| ≤ 1) ∧
    LipschitzWith (Real.toNNReal s) (fun w : Ed d => (1 + ‖w‖ ^ 2) ^ (-s / 2)) := by
  refine ⟨fun w => ?_, ?_⟩
  · rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖w‖]) (by linarith)
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal s hs.le, Real.dist_eq, dist_eq_norm]
    let g : ℝ → ℝ := fun r => (1 + r ^ 2) ^ (-s / 2)
    have hlip_g : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |g a - g b| ≤ s * |a - b| := by
      intro a b ha hb
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm (g a), abs_sub_comm a]; exact this b a hb ha (le_of_not_ge hab)
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      have hcont : ContinuousOn g (Icc a b) :=
        (Continuous.rpow_const (continuous_const.add (continuous_id.pow 2)) fun r =>
          Or.inl (by positivity : 1 + r ^ 2 ≠ 0)).continuousOn
      have hderiv : ∀ r ∈ Ioo a b, HasDerivAt g (-s * r * (1 + r ^ 2) ^ (-s / 2 - 1)) r := fun r _ => by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
          have h0 := ((hasDerivAt_id r).pow 2).const_add (1 : ℝ)
          simpa using h0
        have h2 := h1.rpow_const (p := -s / 2) (Or.inl (by positivity : 1 + r ^ 2 ≠ 0))
        convert h2 using 1; ring
      rcases exists_hasDerivAt_eq_slope g _ hlt hcont hderiv with ⟨c, hc, hslope⟩
      have hc0 : 0 ≤ c := le_trans ha hc.1.le
      have h1c : (1 : ℝ) ≤ 1 + c ^ 2 := by linarith [sq_nonneg c]
      have hc_le : c ≤ (1 + c ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_sq hc0).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      have hbd : |-s * c * (1 + c ^ 2) ^ (-s / 2 - 1)| ≤ s := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs, abs_of_nonneg hc0,
          abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), mul_assoc]
        have hprod : c * (1 + c ^ 2) ^ (-s / 2 - 1) ≤ 1 := by
          calc c * (1 + c ^ 2) ^ (-s / 2 - 1)
              ≤ (1 + c ^ 2) ^ (1 / 2 : ℝ) * (1 + c ^ 2) ^ (-s / 2 - 1) :=
                mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (by positivity) _)
            _ = (1 + c ^ 2) ^ (-s / 2 - 1 / 2) := by
                rw [← Real.rpow_add (by positivity)]; congr 1; ring
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1c (by linarith)
        nlinarith
      have hgb : g b - g a = (-s * c * (1 + c ^ 2) ^ (-s / 2 - 1)) * (b - a) := by
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [hslope, div_mul_cancel₀ _ hne]
      rw [abs_sub_comm (g a), hgb, abs_mul, abs_sub_comm a, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hbd (sub_pos.mpr hlt).le
    exact (hlip_g ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hs.le)

private lemma poisson_profile_H_integrable {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : Ed d) :
    Integrable (fun q : ℝ × ℝ =>
      q.1 ^ ((d : ℝ) / 2 - 1) * q.2 ^ (α / 2 - 1) *
        (Real.exp (-q.1 * (1 + ‖z‖ ^ 2)) - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) *
          Real.exp (-q.1 * ((1 + q.2 * (1 + ‖z‖ ^ 2)) / (q.2 + 1)))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let A : ℝ := 1 + ‖z‖ ^ 2
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [sq_nonneg ‖z‖]
  have hdom_t : IntegrableOn (fun t : ℝ => ((d : ℝ) / 2) * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1)) +
      ‖z‖ ^ 2 * (Real.exp (-t) * t ^ (((d : ℝ) + 2) / 2 - 1))) (Ioi 0) volume :=
    ((Real.GammaIntegral_convergent (by linarith : 0 < (d : ℝ) / 2)).const_mul _).add
      ((Real.GammaIntegral_convergent (by linarith : 0 < ((d : ℝ) + 2) / 2)).const_mul _)
  have hdom_τ := integrableOn_rpow_div_one_add_Ioi hα0 hα1
  have hmeas : Measurable (fun q : ℝ × ℝ =>
      q.1 ^ ((d : ℝ) / 2 - 1) * q.2 ^ (α / 2 - 1) *
        (Real.exp (-q.1 * A) - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) *
          Real.exp (-q.1 * ((1 + q.2 * A) / (q.2 + 1))))) := by
    measurability
  refine (hdom_t.mul_prod hdom_τ).mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
      q.1 ∈ Ioi (0 : ℝ) ∧ q.2 ∈ Ioi (0 : ℝ) :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
  filter_upwards [hae] with q hq
  have ht : 0 < q.1 := hq.1; have hτ : 0 < q.2 := hq.2
  have hτ1 : 0 < q.2 + 1 := by linarith
  let B : ℝ := (1 + q.2 * A) / (q.2 + 1)
  have hB_ge : 1 ≤ B := by dsimp [B]; rw [le_div_iff₀ hτ1]; nlinarith
  have hAB : A - B = ‖z‖ ^ 2 / (q.2 + 1) := by dsimp [B, A]; field_simp [hτ1.ne']; ring
  have hfrac_le1 : (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hτ.le hτ1.le) ((div_le_one hτ1).mpr (by linarith)) (by linarith)
  have h1 : |1 - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2)| ≤ ((d : ℝ) / 2) / (q.2 + 1) := by
    rw [abs_of_nonneg (by linarith), show q.2 / (q.2 + 1) = 1 - 1 / (q.2 + 1) by field_simp [hτ1.ne']; ring]
    have h := one_sub_rpow_le_mul (p := (d : ℝ) / 2) (x := 1 / (q.2 + 1)) (by linarith) (by positivity)
      ((div_le_one hτ1).mpr (by linarith))
    linarith [show (d : ℝ) / 2 * (1 / (q.2 + 1)) = (d : ℝ) / 2 / (q.2 + 1) by ring]
  have h2 : |Real.exp (-q.1 * B) - Real.exp (-q.1 * A)| ≤ q.1 * (‖z‖ ^ 2 / (q.2 + 1)) * Real.exp (-q.1) := by
    have hexp_ge : Real.exp (-q.1 * A) ≤ Real.exp (-q.1 * B) :=
      Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ A - B by rw [hAB]; positivity])
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge)]
    have hfac : Real.exp (-q.1 * B) - Real.exp (-q.1 * A) =
        Real.exp (-q.1 * B) * (1 - Real.exp (-(q.1 * (A - B)))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hlin : 1 - Real.exp (-(q.1 * (A - B))) ≤ q.1 * (A - B) := by
      linarith [Real.add_one_le_exp (-(q.1 * (A - B)))]
    have hB_exp : Real.exp (-q.1 * B) ≤ Real.exp (-q.1) := Real.exp_le_exp.mpr (by nlinarith)
    have hAB_nn : 0 ≤ q.1 * (A - B) := by rw [hAB]; positivity
    rw [hfac, ← hAB]
    calc Real.exp (-q.1 * B) * (1 - Real.exp (-(q.1 * (A - B))))
        ≤ Real.exp (-q.1) * (q.1 * (A - B)) :=
          mul_le_mul hB_exp hlin (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (Real.exp_pos _).le
      _ = q.1 * (A - B) * Real.exp (-q.1) := by ring
  have hsplit : Real.exp (-q.1 * A) - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) * Real.exp (-q.1 * B) =
      (1 - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2)) * Real.exp (-q.1 * A) -
        (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) * (Real.exp (-q.1 * B) - Real.exp (-q.1 * A)) := by ring
  have hdiff_bd : |Real.exp (-q.1 * A) - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) * Real.exp (-q.1 * B)| ≤
      (((d : ℝ) / 2) * Real.exp (-q.1) + ‖z‖ ^ 2 * (q.1 * Real.exp (-q.1))) / (q.2 + 1) := by
    rw [hsplit]
    have hA_exp : Real.exp (-q.1 * A) ≤ Real.exp (-q.1) := Real.exp_le_exp.mpr (by nlinarith)
    have ha1 : |(1 - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2)) * Real.exp (-q.1 * A)| ≤
        ((d : ℝ) / 2) / (q.2 + 1) * Real.exp (-q.1) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul h1 hA_exp (Real.exp_pos _).le (by positivity)
    have ha2 : |(q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) * (Real.exp (-q.1 * B) - Real.exp (-q.1 * A))| ≤
        q.1 * (‖z‖ ^ 2 / (q.2 + 1)) * Real.exp (-q.1) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg hτ.le hτ1.le) _)]
      exact (mul_le_mul_of_nonneg_right hfrac_le1 (abs_nonneg _)).trans (by simpa using h2)
    calc |(1 - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2)) * Real.exp (-q.1 * A) -
          (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) * (Real.exp (-q.1 * B) - Real.exp (-q.1 * A))|
        ≤ |(1 - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2)) * Real.exp (-q.1 * A)| +
          |(q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) * (Real.exp (-q.1 * B) - Real.exp (-q.1 * A))| := abs_sub _ _
      _ ≤ ((d : ℝ) / 2) / (q.2 + 1) * Real.exp (-q.1) + q.1 * (‖z‖ ^ 2 / (q.2 + 1)) * Real.exp (-q.1) := by
          exact add_le_add ha1 ha2
      _ = (((d : ℝ) / 2) * Real.exp (-q.1) + ‖z‖ ^ 2 * (q.1 * Real.exp (-q.1))) / (q.2 + 1) := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  have ht_pow : q.1 ^ ((d : ℝ) / 2 - 1) * q.1 = q.1 ^ (((d : ℝ) + 2) / 2 - 1) := by
    conv_lhs => arg 2; rw [← Real.rpow_one q.1]
    rw [← Real.rpow_add ht]; congr 1; ring
  calc q.1 ^ ((d : ℝ) / 2 - 1) * q.2 ^ (α / 2 - 1) *
        |Real.exp (-q.1 * A) - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) * Real.exp (-q.1 * B)|
      ≤ q.1 ^ ((d : ℝ) / 2 - 1) * q.2 ^ (α / 2 - 1) *
        ((((d : ℝ) / 2) * Real.exp (-q.1) + ‖z‖ ^ 2 * (q.1 * Real.exp (-q.1))) / (q.2 + 1)) :=
        mul_le_mul_of_nonneg_left hdiff_bd (by positivity)
    _ = (((d : ℝ) / 2) * (Real.exp (-q.1) * q.1 ^ ((d : ℝ) / 2 - 1)) +
          ‖z‖ ^ 2 * (Real.exp (-q.1) * (q.1 ^ ((d : ℝ) / 2 - 1) * q.1))) * (q.2 ^ (α / 2 - 1) / (q.2 + 1)) := by ring
    _ = (((d : ℝ) / 2) * (Real.exp (-q.1) * q.1 ^ ((d : ℝ) / 2 - 1)) +
          ‖z‖ ^ 2 * (Real.exp (-q.1) * q.1 ^ (((d : ℝ) + 2) / 2 - 1))) * (q.2 ^ (α / 2 - 1) / (q.2 + 1)) := by
        rw [ht_pow]

private lemma poisson_profile_y_integral {d : ℕ} {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (z : Ed d) :
    ∫ y : Ed d, ((1 + ‖z‖ ^ 2) ^ (-s / 2) - (1 + ‖y‖ ^ 2) ^ (-s / 2)) * Real.exp (-u * ‖z - y‖ ^ 2) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (s / 2) *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) *
          (u ^ (-((d : ℝ) / 2)) * Real.exp (-t * (1 + ‖z‖ ^ 2)) -
            (u + t) ^ (-((d : ℝ) / 2)) * Real.exp (-t * (1 + u / (u + t) * ‖z‖ ^ 2))) := by
  let A : ℝ := 1 + ‖z‖ ^ 2
  have hf_gamma : ∀ w : Ed d, (1 + ‖w‖ ^ 2) ^ (-s / 2) = (Real.Gamma (s / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), Real.exp (-t * (1 + ‖w‖ ^ 2)) * t ^ (s / 2 - 1) := fun w => by
    have hr : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 := rpow_neg_eq_gamma_integral hs hr
    rw [Real.sq_sqrt (by positivity)] at h1
    rw [← h1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hyt_meas : Measurable (fun p : Ed d × ℝ =>
      (Real.exp (-p.2 * (1 + ‖z‖ ^ 2)) - Real.exp (-p.2 * (1 + ‖p.1‖ ^ 2))) *
        Real.exp (-u * ‖z - p.1‖ ^ 2) * p.2 ^ (s / 2 - 1)) := by
    measurability
  have hyt_int : Integrable (fun p : Ed d × ℝ =>
      (Real.exp (-p.2 * (1 + ‖z‖ ^ 2)) - Real.exp (-p.2 * (1 + ‖p.1‖ ^ 2))) *
        Real.exp (-u * ‖z - p.1‖ ^ 2) * p.2 ^ (s / 2 - 1))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg1 : Integrable (fun y : Ed d => 2 * Real.exp (-u * ‖z - y‖ ^ 2)) volume :=
      ((integrable_gaussian_ed (m := d) hu).comp_sub_left z).const_mul 2
    have hg2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (s / 2 - 1)) (Ioi 0) volume :=
      Real.GammaIntegral_convergent (half_pos hs)
    refine (hg1.mul_prod hg2).mono' hyt_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : Ed d × ℝ ∂((volume : Measure (Ed d)).prod (volume.restrict (Ioi (0 : ℝ)))), p.2 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with p hp
    have ht : 0 < p.2 := hp
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    have hdiff : |Real.exp (-p.2 * (1 + ‖z‖ ^ 2)) - Real.exp (-p.2 * (1 + ‖p.1‖ ^ 2))| ≤ 2 * Real.exp (-p.2) := by
      have h1 : Real.exp (-p.2 * (1 + ‖z‖ ^ 2)) ≤ Real.exp (-p.2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z‖])
      have h2 : Real.exp (-p.2 * (1 + ‖p.1‖ ^ 2)) ≤ Real.exp (-p.2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖p.1‖])
      linarith [abs_sub (Real.exp (-p.2 * (1 + ‖z‖ ^ 2))) (Real.exp (-p.2 * (1 + ‖p.1‖ ^ 2))),
        abs_of_pos (Real.exp_pos (-p.2 * (1 + ‖z‖ ^ 2))), abs_of_pos (Real.exp_pos (-p.2 * (1 + ‖p.1‖ ^ 2)))]
    calc |Real.exp (-p.2 * (1 + ‖z‖ ^ 2)) - Real.exp (-p.2 * (1 + ‖p.1‖ ^ 2))| *
          Real.exp (-u * ‖z - p.1‖ ^ 2) * p.2 ^ (s / 2 - 1)
        ≤ (2 * Real.exp (-p.2)) * Real.exp (-u * ‖z - p.1‖ ^ 2) * p.2 ^ (s / 2 - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le)
            (Real.rpow_nonneg ht.le _)
      _ = 2 * Real.exp (-u * ‖z - p.1‖ ^ 2) * (Real.exp (-p.2) * p.2 ^ (s / 2 - 1)) := by ring
  have hrew : ∀ y : Ed d, ((1 + ‖z‖ ^ 2) ^ (-s / 2) - (1 + ‖y‖ ^ 2) ^ (-s / 2)) * Real.exp (-u * ‖z - y‖ ^ 2) =
      (Real.Gamma (s / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t * (1 + ‖z‖ ^ 2)) - Real.exp (-t * (1 + ‖y‖ ^ 2))) *
          Real.exp (-u * ‖z - y‖ ^ 2) * t ^ (s / 2 - 1) := fun y => by
    have hz_i : IntegrableOn (fun t : ℝ => Real.exp (-t * (1 + ‖z‖ ^ 2)) * t ^ (s / 2 - 1)) (Ioi 0) volume :=
      (integrableOn_exp_mul_rpow_Ioi hs (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ‖z‖ ^ 2))).congr
        (by filter_upwards with t; simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2)])
    have hy_i : IntegrableOn (fun t : ℝ => Real.exp (-t * (1 + ‖y‖ ^ 2)) * t ^ (s / 2 - 1)) (Ioi 0) volume :=
      (integrableOn_exp_mul_rpow_Ioi hs (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ‖y‖ ^ 2))).congr
        (by filter_upwards with t; simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)])
    rw [hf_gamma z, hf_gamma y, ← mul_sub, ← integral_sub hz_i hy_i, mul_assoc, ← integral_mul_const]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  simp_rw [hrew, integral_const_mul]
  rw [integral_integral_swap hyt_int,
    show Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (s / 2) = (Real.Gamma (s / 2))⁻¹ * Real.pi ^ ((d : ℝ) / 2) by ring,
    mul_assoc]
  congr 1; rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have htp : 0 < t := ht
  have hut : 0 < u + t := by linarith
  have hi1 : Integrable (fun y : Ed d => Real.exp (-t * A) * Real.exp (-u * ‖z - y‖ ^ 2)) volume :=
    ((integrable_gaussian_ed (m := d) hu).comp_sub_left z).const_mul _
  have hsq : ∀ y : Ed d, t * ‖y‖ ^ 2 + u * ‖z - y‖ ^ 2 =
      (u + t) * ‖y - (u / (u + t)) • z‖ ^ 2 + (u * t / (u + t)) * ‖z‖ ^ 2 := fun y => by
    rw [norm_sub_sq_real z y, norm_sub_sq_real y ((u / (u + t)) • z),
      inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ u / (u + t)),
      real_inner_comm z y]
    field_simp [hut.ne']; ring
  have heq2 : ∀ y : Ed d, Real.exp (-t * (1 + ‖y‖ ^ 2)) * Real.exp (-u * ‖z - y‖ ^ 2) =
      Real.exp (-t * (1 + u / (u + t) * ‖z‖ ^ 2)) * Real.exp (-(u + t) * ‖y - (u / (u + t)) • z‖ ^ 2) := fun y => by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have h := hsq y; linarith [show t * (u / (u + t) * ‖z‖ ^ 2) = u * t / (u + t) * ‖z‖ ^ 2 by ring]
  have hi2 : Integrable (fun y : Ed d => Real.exp (-t * (1 + ‖y‖ ^ 2)) * Real.exp (-u * ‖z - y‖ ^ 2)) volume := by
    simp_rw [heq2]
    exact ((integrable_gaussian_ed (m := d) hut).comp_sub_right ((u / (u + t)) • z)).const_mul _
  have hsub_y : ∫ y : Ed d, (Real.exp (-t * (1 + ‖z‖ ^ 2)) - Real.exp (-t * (1 + ‖y‖ ^ 2))) *
        Real.exp (-u * ‖z - y‖ ^ 2) * t ^ (s / 2 - 1) =
      ((∫ y : Ed d, Real.exp (-t * A) * Real.exp (-u * ‖z - y‖ ^ 2)) -
        ∫ y : Ed d, Real.exp (-t * (1 + ‖y‖ ^ 2)) * Real.exp (-u * ‖z - y‖ ^ 2)) * t ^ (s / 2 - 1) := by
    rw [integral_mul_const]; congr 1
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [A]; ring)
  rw [hsub_y, integral_const_mul, integral_sub_left_eq_self (fun y : Ed d => Real.exp (-u * ‖y‖ ^ 2)) volume z,
    integral_gaussian_ed hu]
  simp_rw [heq2, integral_const_mul]
  rw [integral_sub_right_eq_self (fun y : Ed d => Real.exp (-(u + t) * ‖y‖ ^ 2)) ((u / (u + t)) • z),
    integral_gaussian_ed hut,
    show (Real.pi / u) ^ ((d : ℝ) / 2) = Real.pi ^ ((d : ℝ) / 2) * u ^ (-((d : ℝ) / 2)) by
      rw [Real.div_rpow Real.pi_pos.le hu.le, div_eq_mul_inv, Real.rpow_neg hu.le],
    show (Real.pi / (u + t)) ^ ((d : ℝ) / 2) = Real.pi ^ ((d : ℝ) / 2) * (u + t) ^ (-((d : ℝ) / 2)) by
      rw [Real.div_rpow Real.pi_pos.le hut.le, div_eq_mul_inv, Real.rpow_neg hut.le]]
  dsimp only [A]; ring

theorem fracOp_poisson_profile {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : Ed d) :
    fracOp d α (fun w : Ed d => (1 + ‖w‖ ^ 2) ^ (-((d : ℝ) - α) / 2)) z =
      c_prof d α * (1 + ‖z‖ ^ 2) ^ (-((d : ℝ) + α) / 2) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let s : ℝ := (d : ℝ) - α
  have hs : 0 < s := by dsimp [s]; linarith
  have hda : 0 < (d : ℝ) + α := by linarith
  let f : Ed d → ℝ := fun w => (1 + ‖w‖ ^ 2) ^ (-s / 2)
  let A : ℝ := 1 + ‖z‖ ^ 2
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [sq_nonneg ‖z‖]
  have hAp : 0 < A := by linarith
  have hGda : 0 < Real.Gamma (((d : ℝ) + α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGs : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rcases poisson_profile_bdd_lip (d := d) hs with ⟨hf_bdd, hf_lip⟩
  have hf_int : Integrable (fun y : Ed d => (f z - f y) / ‖z - y‖ ^ ((d : ℝ) + α)) volume :=
    fracOp_integrable hd hα0 hα1 ⟨1, hf_bdd⟩ ⟨Real.toNNReal s, hf_lip⟩ z
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n => (n : ℝ) + 2
  have ha_pos : ∀ n, 0 < a n := fun n => by dsimp [a]; positivity
  let Kn : ℕ → ℝ → ℝ := fun n r =>
    (Real.Gamma (((d : ℝ) + α) / 2))⁻¹ *
      ∫ u in Ioo (a n) (b n), Real.exp (-u * r ^ 2) * u ^ (((d : ℝ) + α) / 2 - 1)
  have hKn_bd : ∀ n {r : ℝ}, 0 < r → 0 ≤ Kn n r ∧ Kn n r ≤ r ^ (-((d : ℝ) + α)) := by
    intro n r hr
    have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-u * r ^ 2) * u ^ (((d : ℝ) + α) / 2 - 1) :=
      fun u (hu : 0 < u) => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
    have hsub : Ioo (a n) (b n) ⊆ Ioi (0 : ℝ) := fun u hu => lt_trans (ha_pos n) hu.1
    refine ⟨mul_nonneg (inv_nonneg.mpr hGda.le) (setIntegral_nonneg measurableSet_Ioo fun u hu => hnn u (hsub hu)), ?_⟩
    rw [rpow_neg_eq_gamma_integral hda hr]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (integrableOn_exp_mul_rpow_Ioi hda hr)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hnn u hu)
        (Eventually.of_forall hsub)) (inv_nonneg.mpr hGda.le)
  have hKn_tendsto : ∀ {r : ℝ}, 0 < r → Tendsto (fun n => Kn n r) atTop (nhds (r ^ (-((d : ℝ) + α)))) := by
    intro r hr
    rw [rpow_neg_eq_gamma_integral hda hr]
    refine tendsto_const_nhds.mul ?_
    have hint_u := integrableOn_exp_mul_rpow_Ioi hda hr
    have heq : ∀ n, ∫ u in Ioo (a n) (b n), Real.exp (-u * r ^ 2) * u ^ (((d : ℝ) + α) / 2 - 1) =
        ∫ u in Ioi (0 : ℝ), indicator (Ioo (a n) (b n))
          (fun u => Real.exp (-u * r ^ 2) * u ^ (((d : ℝ) + α) / 2 - 1)) u := fun n => by
      have hsub_ab : Ioi (0 : ℝ) ∩ Ioo (a n) (b n) = Ioo (a n) (b n) :=
        inter_eq_right.mpr fun u hu => lt_trans (ha_pos n) hu.1
      rw [setIntegral_indicator measurableSet_Ioo, hsub_ab]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence
      (fun u => Real.exp (-u * r ^ 2) * u ^ (((d : ℝ) + α) / 2 - 1))
      (fun n => (hint_u.aestronglyMeasurable).indicator measurableSet_Ioo) hint_u
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hup : 0 < u := hu
        have hnn : 0 ≤ Real.exp (-u * r ^ 2) * u ^ (((d : ℝ) + α) / 2 - 1) :=
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hup.le _)
        by_cases hmem : u ∈ Ioo (a n) (b n)
        · rw [indicator_of_mem hmem, Real.norm_of_nonneg hnn]
        · rw [indicator_of_notMem hmem, norm_zero]; exact hnn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hev : ∀ᶠ n : ℕ in atTop, u ∈ Ioo (a n) (b n) := by
      have h1 : ∀ᶠ n : ℕ in atTop, a n < u := by
        have ht : Tendsto a atTop (nhds 0) := by
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          exact (this.comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp [a]; push_cast; ring_nf
        exact ht.eventually (Iio_mem_nhds hu)
      have h2 : ∀ᶠ n : ℕ in atTop, u < b n := by
        rcases exists_nat_gt u with ⟨N, hN⟩
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [b]; linarith
      filter_upwards [h1, h2] with n hn1 hn2; exact ⟨hn1, hn2⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => (indicator_of_mem hn _).symm)
  have hstep1 : Tendsto (fun n : ℕ => ∫ y : Ed d, (f z - f y) * Kn n ‖z - y‖)
      atTop (nhds (fracOp d α f z)) := by
    unfold fracOp
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖(f z - f y) / ‖z - y‖ ^ ((d : ℝ) + α)‖) (fun n => ?_) hf_int.norm (fun n => ?_) ?_
    · have hmeas_kn : Measurable (fun y : Ed d => Kn n ‖z - y‖) := by
        have h1 : Measurable (fun p : Ed d × ℝ => Real.exp (-p.2 * ‖z - p.1‖ ^ 2) * p.2 ^ (((d : ℝ) + α) / 2 - 1)) :=
          (Real.continuous_exp.measurable.comp
            (measurable_snd.neg.mul ((continuous_const.sub continuous_fst).norm.pow 2).measurable)).mul
            (measurable_snd.pow_const _)
        exact measurable_const.mul h1.stronglyMeasurable.integral_prod_right'.measurable
      exact ((continuous_const.sub hf_lip.continuous).aestronglyMeasurable).mul hmeas_kn.aestronglyMeasurable
    · refine ae_of_all _ fun y => ?_
      rcases eq_or_lt_of_le (norm_nonneg (z - y)) with h0 | hpos
      · rw [sub_eq_zero.mp (norm_eq_zero.mp h0.symm)]; simp
      · rcases hKn_bd n hpos with ⟨hnn, hle⟩
        rw [norm_mul, Real.norm_of_nonneg hnn, norm_div, Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le,
          div_eq_mul_inv, ← Real.rpow_neg hpos.le]
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    · have hne : ∀ᵐ y : Ed d ∂volume, y ≠ z := by
        rw [ae_iff, show {y : Ed d | ¬ y ≠ z} = {z} by ext y; simp]
        exact volume_singleton_ed (by omega) z
      filter_upwards [hne] with y hy
      have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
      rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
      exact tendsto_const_nhds.mul (hKn_tendsto hpos)
  let H : ℝ × ℝ → ℝ := fun q =>
    q.1 ^ ((d : ℝ) / 2 - 1) * q.2 ^ (α / 2 - 1) *
      (Real.exp (-q.1 * A) - (q.2 / (q.2 + 1)) ^ ((d : ℝ) / 2) *
        Real.exp (-q.1 * ((1 + q.2 * A) / (q.2 + 1))))
  let pre : ℝ := Real.pi ^ ((d : ℝ) / 2) / (Real.Gamma (((d : ℝ) + α) / 2) * Real.Gamma (s / 2))
  have hH_int : Integrable H ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    poisson_profile_H_integrable hd hα0 hα1 z
  have hstep2 : ∀ n : ℕ, ∫ y : Ed d, (f z - f y) * Kn n ‖z - y‖ =
      pre * ∫ q : ℝ × ℝ, indicator {p : ℝ × ℝ | a n < p.1 * p.2 ∧ p.1 * p.2 < b n} H q
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro n
    have ha0 : 0 < a n := ha_pos n
    have hvol_ab : volume (Ioo (a n) (b n)) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
    let M_u : ℝ := max ((a n) ^ (((d : ℝ) + α) / 2 - 1)) ((b n) ^ (((d : ℝ) + α) / 2 - 1))
    have h_yu_meas : Measurable (fun p : Ed d × ℝ =>
        (f z - f p.1) * (Real.exp (-p.2 * ‖z - p.1‖ ^ 2) * p.2 ^ (((d : ℝ) + α) / 2 - 1))) :=
      ((continuous_const.sub hf_lip.continuous).comp continuous_fst).measurable.mul (by measurability)
    have h_yu_int : Integrable (fun p : Ed d × ℝ =>
        (f z - f p.1) * (Real.exp (-p.2 * ‖z - p.1‖ ^ 2) * p.2 ^ (((d : ℝ) + α) / 2 - 1)))
        (volume.prod (volume.restrict (Ioo (a n) (b n)))) := by
      have hg_y : Integrable (fun y : Ed d => (2 * M_u) * Real.exp (-a n * ‖z - y‖ ^ 2)) volume :=
        ((integrable_gaussian_ed (m := d) ha0).comp_sub_left z).const_mul (2 * M_u)
      refine (hg_y.mul_prod (integrableOn_const (hs := hvol_ab) (C := (1 : ℝ)))).mono'
        h_yu_meas.aestronglyMeasurable ?_
      have hae : ∀ᵐ p : Ed d × ℝ ∂((volume : Measure (Ed d)).prod (volume.restrict (Ioo (a n) (b n)))),
          p.2 ∈ Ioo (a n) (b n) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hae] with p hp
      have hup : 0 < p.2 := lt_trans ha0 hp.1
      have hf2 : |f z - f p.1| ≤ 2 := by linarith [abs_sub (f z) (f p.1), hf_bdd z, hf_bdd p.1]
      have hexp_le : Real.exp (-p.2 * ‖z - p.1‖ ^ 2) ≤ Real.exp (-a n * ‖z - p.1‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hp.1, sq_nonneg ‖z - p.1‖])
      have hu_le : p.2 ^ (((d : ℝ) + α) / 2 - 1) ≤ M_u := by
        dsimp [M_u]
        exact (Real.rpow_le_rpow hup.le hp.2.le (by linarith)).trans (le_max_right _ _)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hup.le _), mul_one]
      calc |f z - f p.1| * (Real.exp (-p.2 * ‖z - p.1‖ ^ 2) * p.2 ^ (((d : ℝ) + α) / 2 - 1))
          ≤ 2 * (Real.exp (-a n * ‖z - p.1‖ ^ 2) * M_u) :=
            mul_le_mul hf2 (mul_le_mul hexp_le hu_le (Real.rpow_nonneg hup.le _) (Real.exp_pos _).le)
              (by positivity) zero_le_two
        _ = 2 * M_u * Real.exp (-a n * ‖z - p.1‖ ^ 2) := by ring
    have hswap1 : ∫ y : Ed d, (f z - f y) * Kn n ‖z - y‖ =
        (Real.Gamma (((d : ℝ) + α) / 2))⁻¹ *
          ∫ u in Ioo (a n) (b n), u ^ (((d : ℝ) + α) / 2 - 1) *
            ∫ y : Ed d, (f z - f y) * Real.exp (-u * ‖z - y‖ ^ 2) := by
      have h1 : ∫ y : Ed d, (f z - f y) * Kn n ‖z - y‖ =
          (Real.Gamma (((d : ℝ) + α) / 2))⁻¹ *
            ∫ y : Ed d, ∫ u in Ioo (a n) (b n),
              (f z - f y) * (Real.exp (-u * ‖z - y‖ ^ 2) * u ^ (((d : ℝ) + α) / 2 - 1)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only [Kn]
        rw [← mul_assoc, mul_comm (f z - f y), mul_assoc, ← integral_const_mul]
      rw [h1, integral_integral_swap h_yu_int]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only; ring
    rw [hswap1]
    have hsub_y : ∫ u in Ioo (a n) (b n), u ^ (((d : ℝ) + α) / 2 - 1) *
          ∫ y : Ed d, (f z - f y) * Real.exp (-u * ‖z - y‖ ^ 2) =
        (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (s / 2)) *
          ∫ u in Ioo (a n) (b n), u ^ (((d : ℝ) + α) / 2 - 1) *
            ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) *
              (u ^ (-((d : ℝ) / 2)) * Real.exp (-t * A) -
                (u + t) ^ (-((d : ℝ) / 2)) * Real.exp (-t * (1 + u / (u + t) * ‖z‖ ^ 2))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [poisson_profile_y_integral hs (lt_trans ha0 hu.1) z]; dsimp only [A]; ring
    rw [hsub_y, ← mul_assoc, show (Real.Gamma (((d : ℝ) + α) / 2))⁻¹ *
      (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (s / 2)) = pre by dsimp [pre]; ring]
    congr 1
    let G : ℝ × ℝ → ℝ := fun p =>
      p.2 ^ (s / 2 - 1) * p.1 ^ (α / 2 - 1) *
        (Real.exp (-p.2 * A) - (p.1 / (p.1 + p.2)) ^ ((d : ℝ) / 2) *
          Real.exp (-p.2 * (1 + p.1 / (p.1 + p.2) * ‖z‖ ^ 2)))
    have hrew_u : ∀ u ∈ Ioo (a n) (b n),
        u ^ (((d : ℝ) + α) / 2 - 1) *
          ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) *
            (u ^ (-((d : ℝ) / 2)) * Real.exp (-t * A) -
              (u + t) ^ (-((d : ℝ) / 2)) * Real.exp (-t * (1 + u / (u + t) * ‖z‖ ^ 2))) =
        ∫ t in Ioi (0 : ℝ), G (u, t) := by
      intro u hu; have hup : 0 < u := lt_trans ha0 hu.1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htp : 0 < t := ht; have hut : 0 < u + t := by linarith
      dsimp only [G]
      have hp1 : u ^ (((d : ℝ) + α) / 2 - 1) * u ^ (-((d : ℝ) / 2)) = u ^ (α / 2 - 1) := by
        rw [← Real.rpow_add hup]; congr 1; ring
      have hp2 : u ^ (((d : ℝ) + α) / 2 - 1) * (u + t) ^ (-((d : ℝ) / 2)) =
          u ^ (α / 2 - 1) * (u / (u + t)) ^ ((d : ℝ) / 2) := by
        rw [Real.div_rpow hup.le hut.le,
          show u ^ ((d : ℝ) / 2) / (u + t) ^ ((d : ℝ) / 2) = u ^ ((d : ℝ) / 2) * (u + t) ^ (-((d : ℝ) / 2)) by
            rw [div_eq_mul_inv, Real.rpow_neg hut.le],
          ← mul_assoc, ← Real.rpow_add hup]; congr 2; ring
      calc u ^ (((d : ℝ) + α) / 2 - 1) * (t ^ (s / 2 - 1) *
            (u ^ (-((d : ℝ) / 2)) * Real.exp (-t * A) -
              (u + t) ^ (-((d : ℝ) / 2)) * Real.exp (-t * (1 + u / (u + t) * ‖z‖ ^ 2))))
          = t ^ (s / 2 - 1) * ((u ^ (((d : ℝ) + α) / 2 - 1) * u ^ (-((d : ℝ) / 2))) * Real.exp (-t * A) -
              (u ^ (((d : ℝ) + α) / 2 - 1) * (u + t) ^ (-((d : ℝ) / 2))) *
                Real.exp (-t * (1 + u / (u + t) * ‖z‖ ^ 2))) := by ring
        _ = t ^ (s / 2 - 1) * u ^ (α / 2 - 1) *
              (Real.exp (-t * A) - (u / (u + t)) ^ ((d : ℝ) / 2) *
                Real.exp (-t * (1 + u / (u + t) * ‖z‖ ^ 2))) := by rw [hp1, hp2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hrew_u]
    have hG_meas : Measurable G := by dsimp only [G]; measurability
    have hG_int : Integrable G ((volume.restrict (Ioo (a n) (b n))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hg1 : IntegrableOn (fun _ : ℝ => 2 * (a n) ^ (α / 2 - 1)) (Ioo (a n) (b n)) volume :=
        integrableOn_const (hs := hvol_ab)
      have hg2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (s / 2 - 1)) (Ioi 0) volume :=
        Real.GammaIntegral_convergent (half_pos hs)
      refine (hg1.mul_prod hg2).mono' hG_meas.aestronglyMeasurable ?_
      have hae : ∀ᵐ p ∂((volume.restrict (Ioo (a n) (b n))).prod (volume.restrict (Ioi (0 : ℝ)))),
          p.1 ∈ Ioo (a n) (b n) ∧ p.2 ∈ Ioi (0 : ℝ) :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
      filter_upwards [hae] with p hp
      have hup : 0 < p.1 := lt_trans ha0 hp.1.1; have htp : 0 < p.2 := hp.2
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htp _),
        abs_of_pos (Real.rpow_pos_of_pos hup _)]
      have hu_le : p.1 ^ (α / 2 - 1) ≤ (a n) ^ (α / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos ha0 hp.1.1.le (by linarith)
      have hfrac_le : (p.1 / (p.1 + p.2)) ^ ((d : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hup.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
      have he1 : Real.exp (-p.2 * A) ≤ Real.exp (-p.2) := Real.exp_le_exp.mpr (by nlinarith)
      have he2 : Real.exp (-p.2 * (1 + p.1 / (p.1 + p.2) * ‖z‖ ^ 2)) ≤ Real.exp (-p.2) :=
        Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ p.1 / (p.1 + p.2) * ‖z‖ ^ 2 by positivity])
      have hdiff : |Real.exp (-p.2 * A) - (p.1 / (p.1 + p.2)) ^ ((d : ℝ) / 2) *
            Real.exp (-p.2 * (1 + p.1 / (p.1 + p.2) * ‖z‖ ^ 2))| ≤ 2 * Real.exp (-p.2) := by
        have hpos2 : 0 ≤ (p.1 / (p.1 + p.2)) ^ ((d : ℝ) / 2) * Real.exp (-p.2 * (1 + p.1 / (p.1 + p.2) * ‖z‖ ^ 2)) := by
          positivity
        have hle2 : (p.1 / (p.1 + p.2)) ^ ((d : ℝ) / 2) * Real.exp (-p.2 * (1 + p.1 / (p.1 + p.2) * ‖z‖ ^ 2)) ≤
            Real.exp (-p.2) := (mul_le_mul_of_nonneg_right hfrac_le (Real.exp_pos _).le).trans (by simpa using he2)
        linarith [abs_sub (Real.exp (-p.2 * A)) ((p.1 / (p.1 + p.2)) ^ ((d : ℝ) / 2) *
          Real.exp (-p.2 * (1 + p.1 / (p.1 + p.2) * ‖z‖ ^ 2))),
          abs_of_pos (Real.exp_pos (-p.2 * A)), abs_of_nonneg hpos2]
      calc p.2 ^ (s / 2 - 1) * p.1 ^ (α / 2 - 1) *
            |Real.exp (-p.2 * A) - (p.1 / (p.1 + p.2)) ^ ((d : ℝ) / 2) *
              Real.exp (-p.2 * (1 + p.1 / (p.1 + p.2) * ‖z‖ ^ 2))|
          ≤ p.2 ^ (s / 2 - 1) * (a n) ^ (α / 2 - 1) * (2 * Real.exp (-p.2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg htp.le _)) hdiff (abs_nonneg _) (by positivity)
        _ = 2 * (a n) ^ (α / 2 - 1) * (Real.exp (-p.2) * p.2 ^ (s / 2 - 1)) := by ring
    rw [integral_integral_swap hG_int]
    have hsub_t : ∀ t ∈ Ioi (0 : ℝ),
        ∫ u in Ioo (a n) (b n), G (u, t) =
          ∫ τ in Ioi (0 : ℝ), indicator {p : ℝ × ℝ | a n < p.1 * p.2 ∧ p.1 * p.2 < b n} H (t, τ) := by
      intro t ht; have htp : 0 < t := ht
      have hsub_ab : Ioi (0 : ℝ) ∩ Ioo (a n) (b n) = Ioo (a n) (b n) :=
        inter_eq_right.mpr fun u hu => lt_trans ha0 hu.1
      rw [← hsub_ab, ← setIntegral_indicator measurableSet_Ioo]
      have hsc := integral_comp_mul_left_Ioi (fun u => indicator (Ioo (a n) (b n)) (fun u => G (u, t)) u) 0 htp
      simp only [mul_zero, smul_eq_mul] at hsc
      rw [← mul_inv_cancel_left₀ htp.ne' (∫ u in Ioi (0 : ℝ), _), ← hsc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      have hτp : 0 < τ := hτ
      have hmem : t * τ ∈ Ioo (a n) (b n) ↔ (t, τ) ∈ {p : ℝ × ℝ | a n < p.1 * p.2 ∧ p.1 * p.2 < b n} := Iff.rfl
      by_cases h : t * τ ∈ Ioo (a n) (b n)
      · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
        dsimp only [G, H]
        have hpow : t * (t ^ (s / 2 - 1) * (t * τ) ^ (α / 2 - 1)) = t ^ ((d : ℝ) / 2 - 1) * τ ^ (α / 2 - 1) := by
          rw [Real.mul_rpow htp.le hτp.le, ← mul_assoc, ← mul_assoc]
          congr 1
          conv_lhs => arg 1; arg 1; rw [← Real.rpow_one t]
          rw [← Real.rpow_add htp, ← Real.rpow_add htp]; congr 1; dsimp [s]; ring
        have hfr : t * τ / (t * τ + t) = τ / (τ + 1) := by
          field_simp [htp.ne', (by linarith : τ + 1 ≠ 0), (by nlinarith : t * τ + t ≠ 0)]
        have hB : 1 + t * τ / (t * τ + t) * ‖z‖ ^ 2 = (1 + τ * A) / (τ + 1) := by
          rw [hfr]; dsimp [A]; field_simp [(by linarith : τ + 1 ≠ 0)]; ring
        rw [hB, hfr, ← mul_assoc, hpow]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mpr h), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hsub_t]
    have hS : MeasurableSet {p : ℝ × ℝ | a n < p.1 * p.2 ∧ p.1 * p.2 < b n} :=
      measurableSet_Ioo.preimage (measurable_fst.mul measurable_snd)
    rw [integral_prod _ (hH_int.indicator hS)]
  have hstep3 : Tendsto (fun n : ℕ => pre * ∫ q : ℝ × ℝ,
      indicator {p : ℝ × ℝ | a n < p.1 * p.2 ∧ p.1 * p.2 < b n} H q
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))
      atTop (nhds (pre * ∫ q : ℝ × ℝ, H q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))) := by
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun q => ‖H q‖)
      (fun n => hH_int.aestronglyMeasurable.indicator
        (measurableSet_Ioo.preimage (measurable_fst.mul measurable_snd)))
      hH_int.norm (fun n => ae_of_all _ fun q => by
        by_cases hq : q ∈ {p : ℝ × ℝ | a n < p.1 * p.2 ∧ p.1 * p.2 < b n}
        · rw [indicator_of_mem hq]
        · rw [indicator_of_notMem hq, norm_zero]; exact norm_nonneg _) ?_)
    have hae : ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
        q.1 ∈ Ioi (0 : ℝ) ∧ q.2 ∈ Ioi (0 : ℝ) :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
    filter_upwards [hae] with q hq
    have hqp : 0 < q.1 * q.2 := mul_pos hq.1 hq.2
    have hev : ∀ᶠ n : ℕ in atTop, q ∈ {p : ℝ × ℝ | a n < p.1 * p.2 ∧ p.1 * p.2 < b n} := by
      have h1 : ∀ᶠ n : ℕ in atTop, a n < q.1 * q.2 :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr fun n => by
          dsimp [a]; push_cast; ring_nf).eventually (Iio_mem_nhds hqp)
      have h2 : ∀ᶠ n : ℕ in atTop, q.1 * q.2 < b n := by
        rcases exists_nat_gt (q.1 * q.2) with ⟨N, hN⟩
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [b]; linarith
      filter_upwards [h1, h2] with n hn1 hn2; exact ⟨hn1, hn2⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => (indicator_of_mem hn _).symm)
  have hlim : fracOp d α f z = pre * ∫ q : ℝ × ℝ, H q
      ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    simp_rw [hstep2] at hstep1
    exact tendsto_nhds_unique hstep1 hstep3
  rw [hlim, integral_prod_symm _ hH_int]
  have hinner : ∀ τ ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H (t, τ) =
      Real.Gamma ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2)) *
        (τ ^ (α / 2 - 1) * (1 - (A * τ / (1 + A * τ)) ^ ((d : ℝ) / 2))) := by
    intro τ hτ; have hτp : 0 < τ := hτ; have hτ1 : 0 < τ + 1 := by linarith
    let B : ℝ := (1 + τ * A) / (τ + 1)
    have hBp : 0 < B := by dsimp [B]; positivity
    have hΓ : ∀ C : ℝ, 0 < C →
        ∫ t in Ioi (0 : ℝ), Real.exp (-t * C) * t ^ ((d : ℝ) / 2 - 1) =
          Real.Gamma ((d : ℝ) / 2) * C ^ (-((d : ℝ) / 2)) := fun C hC => by
      have hr : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
      have h1 := rpow_neg_eq_gamma_integral (by linarith : (0 : ℝ) < d) hr
      rw [Real.sq_sqrt hC.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hC.le] at h1
      have h2 := congr_arg (fun v => Real.Gamma ((d : ℝ) / 2) * v) h1
      rw [mul_inv_cancel_left₀ hGd.ne'] at h2
      rw [← h2]; congr 2; ring
    have hiA : IntegrableOn (fun t : ℝ => Real.exp (-t * A) * t ^ ((d : ℝ) / 2 - 1)) (Ioi 0) volume :=
      (integrableOn_exp_mul_rpow_Ioi (by linarith : (0 : ℝ) < d) (Real.sqrt_pos.mpr hAp)).congr
        (by filter_upwards with t; simp [Real.sq_sqrt hAp.le])
    have hiB : IntegrableOn (fun t : ℝ => Real.exp (-t * B) * t ^ ((d : ℝ) / 2 - 1)) (Ioi 0) volume :=
      (integrableOn_exp_mul_rpow_Ioi (by linarith : (0 : ℝ) < d) (Real.sqrt_pos.mpr hBp)).congr
        (by filter_upwards with t; simp [Real.sq_sqrt hBp.le])
    have hrew_t : ∫ t in Ioi (0 : ℝ), H (t, τ) = τ ^ (α / 2 - 1) *
        ((∫ t in Ioi (0 : ℝ), Real.exp (-t * A) * t ^ ((d : ℝ) / 2 - 1)) -
          (τ / (τ + 1)) ^ ((d : ℝ) / 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-t * B) * t ^ ((d : ℝ) / 2 - 1)) := by
      rw [← integral_const_mul, ← integral_sub hiA (hiB.const_mul _), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp only [H, B]; ring
    rw [hrew_t, hΓ A hAp, hΓ B hBp]
    have hcancel : (τ / (τ + 1)) ^ ((d : ℝ) / 2) * B ^ (-((d : ℝ) / 2)) =
        A ^ (-((d : ℝ) / 2)) * (A * τ / (1 + A * τ)) ^ ((d : ℝ) / 2) := by
      have hB_eq : B = (1 + τ * A) / (τ + 1) := rfl
      rw [Real.rpow_neg hBp.le, hB_eq, Real.div_rpow hτ.le hτ1.le,
        Real.div_rpow (by positivity : 0 ≤ 1 + τ * A) hτ1.le, inv_div,
        div_mul_div_cancel₀ (Real.rpow_pos_of_pos hτ1 _).ne',
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hAp.le hτ.le,
        mul_div_assoc, ← mul_assoc, ← Real.rpow_add hAp, neg_add_cancel, Real.rpow_zero, one_mul,
        show 1 + A * τ = 1 + τ * A by ring]
    calc τ ^ (α / 2 - 1) * (Real.Gamma ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2)) -
            (τ / (τ + 1)) ^ ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2) * B ^ (-((d : ℝ) / 2))))
        = τ ^ (α / 2 - 1) * (Real.Gamma ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2)) -
            Real.Gamma ((d : ℝ) / 2) * ((τ / (τ + 1)) ^ ((d : ℝ) / 2) * B ^ (-((d : ℝ) / 2)))) := by ring
      _ = Real.Gamma ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2)) *
            (τ ^ (α / 2 - 1) * (1 - (A * τ / (1 + A * τ)) ^ ((d : ℝ) / 2))) := by rw [hcancel]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  have hchg := integral_comp_mul_left_Ioi
    (fun w : ℝ => w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2))) 0 hAp
  simp only [mul_zero, smul_eq_mul] at hchg
  have hsub_w : ∫ τ in Ioi (0 : ℝ), τ ^ (α / 2 - 1) * (1 - (A * τ / (1 + A * τ)) ^ ((d : ℝ) / 2)) =
      A ^ (-(α / 2)) * ∫ w in Ioi (0 : ℝ), w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2)) := by
    have hmul : ∫ τ in Ioi (0 : ℝ), (A * τ) ^ (α / 2 - 1) * (1 - (A * τ / (1 + A * τ)) ^ ((d : ℝ) / 2)) =
        A ^ (α / 2 - 1) * ∫ τ in Ioi (0 : ℝ), τ ^ (α / 2 - 1) * (1 - (A * τ / (1 + A * τ)) ^ ((d : ℝ) / 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by
        have hτp : 0 < τ := hτ
        rw [Real.mul_rpow hAp.le hτp.le]; ring
    rw [hmul] at hchg
    have h1 := congr_arg (fun v => (A ^ (α / 2 - 1))⁻¹ * v) hchg
    rw [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hAp _).ne', ← mul_assoc] at h1
    rw [h1]; congr 1
    rw [← Real.rpow_neg hAp.le, ← Real.rpow_neg_one, ← Real.rpow_add hAp]; congr 1; ring
  rw [hsub_w]
  have hApow : A ^ (-((d : ℝ) / 2)) * A ^ (-(α / 2)) = A ^ (-((d : ℝ) + α) / 2) := by
    rw [← Real.rpow_add hAp]; congr 1; ring
  dsimp only [c_prof, pre, s]
  calc Real.pi ^ ((d : ℝ) / 2) / (Real.Gamma (((d : ℝ) + α) / 2) * Real.Gamma (((d : ℝ) - α) / 2)) *
        (Real.Gamma ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2)) *
          (A ^ (-(α / 2)) * ∫ w in Ioi (0 : ℝ), w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2))))
      = (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) /
          (Real.Gamma (((d : ℝ) + α) / 2) * Real.Gamma (((d : ℝ) - α) / 2)) *
          ∫ w in Ioi (0 : ℝ), w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2))) *
          (A ^ (-((d : ℝ) / 2)) * A ^ (-(α / 2))) := by ring
    _ = (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) /
          (Real.Gamma (((d : ℝ) + α) / 2) * Real.Gamma (((d : ℝ) - α) / 2)) *
          ∫ w in Ioi (0 : ℝ), w ^ (α / 2 - 1) * (1 - (w / (1 + w)) ^ ((d : ℝ) / 2))) *
          A ^ (-((d : ℝ) + α) / 2) := by rw [hApow]

theorem fracOp_riesz_inversion {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {φ : Ed d → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (w : Ed d) :
    Integrable (fun x : Ed d => ‖x - w‖ ^ (-((d : ℝ) - α)) * fracOp d α φ x) volume ∧
    ∫ x : Ed d, ‖x - w‖ ^ (-((d : ℝ) - α)) * fracOp d α φ x = invConst d α * φ w := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let s : ℝ := (d : ℝ) - α
  have hs : 0 < s := by dsimp [s]; linarith
  rcases c1_compactSupport_bdd_lip hφ_c1 hφ_supp with ⟨⟨Mφ, hMφ0, hMφ⟩, ⟨Lφ, hLφ⟩⟩
  have hLφ_int := fracOp_integrable_of_c1_compact hd hα0 hα1 hφ_c1 hφ_supp
  let Cφ : ℝ := (Lφ : ℝ) * (∫ u in ball (0 : Ed d) 1, ‖u‖ ^ (-((d : ℝ) + α - 1))) +
      2 * Mφ * (∫ u in (ball (0 : Ed d) 1)ᶜ, ‖u‖ ^ (-((d : ℝ) + α)))
  have hLφ_bd : ∀ x : Ed d, |fracOp d α φ x| ≤ Cφ := fracOp_abs_le hd hα0 hα1 hMφ hLφ
  have hCφ0 : 0 ≤ Cφ := (abs_nonneg _).trans (hLφ_bd 0)
  have hint : Integrable (fun x : Ed d => ‖x - w‖ ^ (-s) * fracOp d α φ x) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball w 1)]
    refine IntegrableOn.union ?_ ?_
    · have hball : IntegrableOn (fun x : Ed d => ‖x - w‖ ^ (-s)) (ball w 1) volume := by
        have h0 := integrableOn_norm_rpow_ball (d := d) (p := s) (by dsimp [s]; linarith) zero_lt_one
        rw [← integrable_indicator_iff measurableSet_ball] at h0 ⊢
        refine (h0.comp_sub_right w).congr (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ ball w 1
        · have hx' : x - w ∈ ball (0 : Ed d) 1 := by simpa [mem_ball, dist_eq_norm] using hx
          simp [indicator_of_mem hx, indicator_of_mem hx']
        · have hx' : x - w ∉ ball (0 : Ed d) 1 := by simpa [mem_ball, dist_eq_norm] using hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      refine (hball.const_mul Cφ).mono'
        (((continuous_id.sub continuous_const).norm.measurable.pow_const (-s)).aestronglyMeasurable.mul
          hLφ_int.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hLφ_bd x) (Real.rpow_nonneg (norm_nonneg _) _)
    · refine hLφ_int.norm.integrableOn.mono'
        (((continuous_id.sub continuous_const).norm.measurable.pow_const (-s)).aestronglyMeasurable.mul
          hLφ_int.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      have hge1 : 1 ≤ ‖x - w‖ := by simpa [mem_ball, dist_eq_norm] using hx
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith))
  refine ⟨hint, ?_⟩
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεp : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  let fn : ℕ → Ed d → ℝ := fun n x => (ε n ^ 2 + ‖x - w‖ ^ 2) ^ (-s / 2)
  have hlhs : Tendsto (fun n : ℕ => ∫ x : Ed d, fn n x * fracOp d α φ x)
      atTop (nhds (∫ x : Ed d, ‖x - w‖ ^ (-s) * fracOp d α φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖‖x - w‖ ^ (-s) * fracOp d α φ x‖)
      (fun n => ((Continuous.rpow_const (continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2))
        fun _ => Or.inl (by positivity : ε n ^ 2 + ‖_‖ ^ 2 ≠ 0)).aestronglyMeasurable).mul hLφ_int.aestronglyMeasurable)
      hint.norm (fun n => ?_) ?_
    · have hne : ∀ᵐ x : Ed d ∂volume, x ≠ w := by
        rw [ae_iff, show {x : Ed d | ¬ x ≠ w} = {w} by ext x; simp]
        exact volume_singleton_ed (by omega) w
      filter_upwards [hne] with x hx
      have hpos : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc (ε n ^ 2 + ‖x - w‖ ^ 2) ^ (-s / 2) ≤ (‖x - w‖ ^ 2) ^ (-s / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos) (by linarith [sq_nonneg (ε n)]) (by linarith)
        _ = ‖x - w‖ ^ (-s) := by rw [← Real.rpow_natCast ‖x - w‖ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
    · have hne : ∀ᵐ x : Ed d ∂volume, x ≠ w := by
        rw [ae_iff, show {x : Ed d | ¬ x ≠ w} = {w} by ext x; simp]
        exact volume_singleton_ed (by omega) w
      filter_upwards [hne] with x hx
      have hpos : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have hpow : (‖x - w‖ ^ 2) ^ (-s / 2) = ‖x - w‖ ^ (-s) := by
        rw [← Real.rpow_natCast ‖x - w‖ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
      rw [← hpow]
      have hε0 : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hsq0 : Tendsto (fun n => ε n ^ 2 + ‖x - w‖ ^ 2) atTop (nhds (‖x - w‖ ^ 2)) := by
        simpa using (hε0.pow 2).add tendsto_const_nhds
      exact (hsq0.rpow_const (Or.inl (sq_pos_of_pos hpos).ne')).mul tendsto_const_nhds
  rcases poisson_profile_bdd_lip (d := d) hs with ⟨hp_bdd, hp_lip⟩
  have hsym_eq : ∀ n : ℕ, ∫ x : Ed d, fn n x * fracOp d α φ x =
      c_prof d α * ∫ u : Ed d, (1 + ‖u‖ ^ 2) ^ (-((d : ℝ) + α) / 2) * φ (w + ε n • u) := by
    intro n
    have hεn : 0 < ε n := hεp n
    have hfn_eq : ∀ x : Ed d, fn n x = (ε n) ^ (-s) * (1 + ‖(ε n)⁻¹ • (x - w)‖ ^ 2) ^ (-s / 2) := fun x => by
      dsimp only [fn]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hεn.le), mul_pow,
        show ε n ^ 2 + ‖x - w‖ ^ 2 = ε n ^ 2 * (1 + (ε n)⁻¹ ^ 2 * ‖x - w‖ ^ 2) by field_simp [hεn.ne'],
        Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast (ε n) 2,
        ← Real.rpow_mul hεn.le]; congr 2; push_cast; ring
    have hfn_bdd : ∃ M, ∀ x : Ed d, |fn n x| ≤ M := ⟨(ε n) ^ (-s), fun x => by
      rw [hfn_eq x, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hεn _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hεn.le _) (hp_bdd _)⟩
    have hfn_lip : ∃ L : ℝ≥0, LipschitzWith L (fn n) := by
      refine ⟨Real.toNNReal ((ε n) ^ (-s) * (Real.toNNReal s : ℝ) * (ε n)⁻¹),
        LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, hfn_eq x, hfn_eq y, ← mul_sub, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hεn _)]
      have h1 := hp_lip.dist_le_mul ((ε n)⁻¹ • (x - w)) ((ε n)⁻¹ • (y - w))
      have hdist : dist ((ε n)⁻¹ • (x - w)) ((ε n)⁻¹ • (y - w)) = (ε n)⁻¹ * ‖x - y‖ := by
        rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hεn.le)]
      rw [Real.dist_eq, hdist] at h1
      calc (ε n) ^ (-s) * |(1 + ‖(ε n)⁻¹ • (x - w)‖ ^ 2) ^ (-s / 2) - (1 + ‖(ε n)⁻¹ • (y - w)‖ ^ 2) ^ (-s / 2)|
          ≤ (ε n) ^ (-s) * ((Real.toNNReal s : ℝ) * ((ε n)⁻¹ * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hεn.le _)
        _ = (ε n) ^ (-s) * (Real.toNNReal s : ℝ) * (ε n)⁻¹ * dist x y := by rw [dist_eq_norm]; ring
    rw [(fracOp_symm hd hα0 hα1 hfn_bdd hfn_lip hφ_c1 hφ_supp).2.2]
    have hLfn : ∀ x : Ed d, fracOp d α (fn n) x =
        (ε n) ^ (-(d : ℝ)) * (c_prof d α * (1 + ‖(ε n)⁻¹ • (x - w)‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) := fun x => by
      have h1 : fracOp d α (fn n) x = (ε n) ^ (-s) * fracOp d α (fun y => (1 + ‖(ε n)⁻¹ • (y - w)‖ ^ 2) ^ (-s / 2)) x := by
        unfold fracOp; simp_rw [hfn_eq, ← mul_sub, mul_div_assoc, integral_const_mul]
      have h2 : fracOp d α (fun y => (1 + ‖(ε n)⁻¹ • (y - w)‖ ^ 2) ^ (-s / 2)) x =
          fracOp d α (fun y => (1 + ‖(ε n)⁻¹ • y‖ ^ 2) ^ (-s / 2)) (x - w) :=
        fracOp_translate (fun y => (1 + ‖(ε n)⁻¹ • y‖ ^ 2) ^ (-s / 2)) w x
      have h3 : fracOp d α (fun y => (1 + ‖(ε n)⁻¹ • y‖ ^ 2) ^ (-s / 2)) (x - w) =
          (ε n)⁻¹ ^ α * fracOp d α (fun y => (1 + ‖y‖ ^ 2) ^ (-s / 2)) ((ε n)⁻¹ • (x - w)) :=
        fracOp_scaling (inv_pos.mpr hεn) (fun y => (1 + ‖y‖ ^ 2) ^ (-s / 2)) (x - w)
      rw [h1, h2, h3, fracOp_poisson_profile hd hα0 hα1 ((ε n)⁻¹ • (x - w)), ← mul_assoc]
      congr 1; rw [Real.inv_rpow hεn.le, ← Real.rpow_neg hεn.le, ← Real.rpow_add hεn]; congr 1; dsimp [s]; ring
    simp_rw [hLfn]
    have hchg := Measure.integral_comp_smul (volume : Measure (Ed d))
      (fun y : Ed d => (1 + ‖(ε n)⁻¹ • y‖ ^ 2) ^ (-((d : ℝ) + α) / 2) * φ (w + y)) (ε n)
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hεn d)), smul_eq_mul] at hchg
    have hrew : ∫ x : Ed d, (ε n) ^ (-(d : ℝ)) * (c_prof d α * (1 + ‖(ε n)⁻¹ • (x - w)‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) * φ x =
        c_prof d α * ((ε n ^ d)⁻¹ * ∫ y : Ed d, (1 + ‖(ε n)⁻¹ • y‖ ^ 2) ^ (-((d : ℝ) + α) / 2) * φ (w + y)) := by
      rw [← integral_add_left_eq_self (fun y : Ed d =>
        (ε n) ^ (-(d : ℝ)) * (c_prof d α * (1 + ‖(ε n)⁻¹ • (y - w)‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) * φ y) w]
      simp_rw [add_sub_cancel_left]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only
      rw [Real.rpow_neg hεn.le, Real.rpow_natCast]; ring
    rw [hrew, ← hchg]
    congr 1; refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only
    rw [smul_smul, inv_mul_cancel₀ hεn.ne', one_smul]
  have hrhs : Tendsto (fun n : ℕ => c_prof d α * ∫ u : Ed d, (1 + ‖u‖ ^ 2) ^ (-((d : ℝ) + α) / 2) * φ (w + ε n • u))
      atTop (nhds (invConst d α * φ w)) := by
    have hprof_int : Integrable (fun u : Ed d => (1 + ‖u‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) volume := by
      have hlt : (Module.finrank ℝ (Ed d) : ℝ) < (d : ℝ) + α := by rw [finrank_euclideanSpace_fin]; linarith
      exact integrable_rpow_neg_one_add_norm_sq hlt
    rw [show invConst d α * φ w = c_prof d α * ∫ u : Ed d, (1 + ‖u‖ ^ 2) ^ (-((d : ℝ) + α) / 2) * φ w by
      rw [integral_mul_const]; dsimp [invConst]; ring]
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun u => (1 + ‖u‖ ^ 2) ^ (-((d : ℝ) + α) / 2) * Mφ)
      (fun n => hprof_int.aestronglyMeasurable.mul
        (hφ_c1.continuous.comp ((continuous_id.const_smul (ε n)).const_add w)).aestronglyMeasurable)
      (hprof_int.mul_const Mφ) (fun n => ae_of_all _ fun u => by
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMφ _) (Real.rpow_nonneg (by positivity) _))
      (ae_of_all _ fun u => by
        have hε0 : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hpt : Tendsto (fun n => w + ε n • u) atTop (nhds w) := by
          have h1 : Tendsto (fun n => ε n • u) atTop (nhds ((0 : ℝ) • u)) := hε0.smul tendsto_const_nhds
          rw [zero_smul] at h1
          simpa only [add_zero] using tendsto_const_nhds.add h1
        exact tendsto_const_nhds.mul ((hφ_c1.continuous.tendsto w).comp hpt)))
  simp_rw [hsym_eq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv
