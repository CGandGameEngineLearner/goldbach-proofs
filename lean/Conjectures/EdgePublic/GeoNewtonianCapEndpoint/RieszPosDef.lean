import Mathlib

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology ENNReal NNReal BigOperators

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.RieszPosDef

private abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Section 0: Shared elementary integral helpers -/

lemma integrableOn_rpow_Ioo {p B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    IntegrableOn (fun a : ℝ => a ^ (p - 1)) (Ioo 0 B) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := B) (r := p - 1) (by linarith))

lemma integral_rpow_Ioo {p B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    ∫ a in Ioo (0 : ℝ) B, a ^ (p - 1) = B ^ p / p := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hB.le]
  have h := integral_rpow (a := (0 : ℝ)) (b := B) (r := p - 1) (Or.inl (by linarith))
  rwa [show p - 1 + 1 = p by ring, zero_rpow hp.ne', sub_zero] at h

lemma exp_neg_mul_le_one {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) : exp (-a * w) ≤ 1 :=
  exp_le_one_iff.mpr (by nlinarith)

lemma integrableOn_exp_mul_rpow_Ioo {p B w : ℝ} (hp : 0 < p) (hB : 0 < B) (hw : 0 ≤ w)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSB : S ⊆ Ioo 0 B) :
    IntegrableOn (fun a : ℝ => exp (-a * w) * a ^ (p - 1)) S volume := by
  have hbase := (integrableOn_rpow_Ioo hp hB).mono_set hSB
  refine hbase.mono'
    ((continuous_exp.comp ((continuous_id.neg).mul continuous_const)).aestronglyMeasurable.mul
      hbase.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hSm] with a ha
  have ha0 : 0 < a := (hSB ha).1
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ha0.le _))]
  nlinarith [exp_neg_mul_le_one ha0.le hw, rpow_nonneg ha0.le (p - 1)]

private lemma integrable_exp_pair {m : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (ρ₁ ρ₂ : Measure (Vec m)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    Integrable (fun p : Vec m × Vec m => exp (-a * ‖p.1 - p.2‖ ^ 2)) (ρ₁.prod ρ₂) :=
  (integrable_const (1 : ℝ)).mono'
    (continuous_exp.comp (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))).aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [norm_eq_abs, abs_of_nonneg (exp_pos _).le]; exact exp_neg_mul_le_one ha (sq_nonneg _))

lemma nullSingletonClass_of_noAtoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ρ : Measure α) [NoAtoms ρ] : NullSingletonClass ρ :=
  ⟨fun x => by
    by_contra hne
    exact NoAtoms.not_isAtom (μ := ρ) {x}
      ⟨measurableSet_singleton x, pos_iff_ne_zero.mpr hne, fun t hts _ => by
        rcases subset_singleton_iff_eq.mp hts with rfl | rfl
        · exact Or.inl measure_empty
        · exact Or.inr (by simp)⟩⟩

/-! ### Section 1: Gamma integral representation and Gaussian/Riesz positive-definiteness -/

lemma integrableOn_exp_mul_rpow_w {p w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    IntegrableOn (fun a : ℝ => exp (-a * w) * a ^ (p - 1)) (Ioi 0) volume := by
  have h1 : Integrable (indicator (Ioi (0 : ℝ)) (fun x : ℝ => exp (-x) * x ^ (p - 1))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (GammaIntegral_convergent hp)
  have h3 : IntegrableOn (fun a : ℝ => exp (-(w * a)) * (w * a) ^ (p - 1)) (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (h1.comp_mul_left' hw.ne').congr (Eventually.of_forall fun a => ?_)
    by_cases ha : 0 < a
    · simp [indicator_of_mem, mem_Ioi, ha, mul_pos hw ha]
    · have hwa : ¬ 0 < w * a := fun h => ha (pos_of_mul_pos_right h hw.le)
      simp [indicator_of_notMem, mem_Ioi, ha, hwa]
  refine (h3.const_mul (w ^ (1 - p))).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  have ha0 : 0 < a := ha
  dsimp only
  rw [mul_rpow hw.le ha0.le, show -(w * a) = -a * w by ring]
  have hwpow : w ^ (1 - p) * w ^ (p - 1) = 1 := by
    rw [← rpow_add hw, show (1 - p) + (p - 1) = 0 by ring, rpow_zero]
  linear_combination (exp (-a * w) * a ^ (p - 1)) * hwpow

lemma integral_exp_mul_rpow_w {p w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    ∫ a in Ioi (0 : ℝ), exp (-a * w) * a ^ (p - 1) = Gamma p * w ^ (-p) := by
  have hcomp := integral_comp_mul_left_Ioi (fun x : ℝ => exp (-x) * x ^ (p - 1)) (0 : ℝ) hw
  simp only [mul_zero] at hcomp
  rw [← Gamma_eq_integral hp] at hcomp
  have hEq : ∫ a in Ioi (0 : ℝ), exp (-a * w) * a ^ (p - 1) =
      w ^ (1 - p) * ∫ a in Ioi (0 : ℝ), exp (-(w * a)) * (w * a) ^ (p - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    have ha0 : 0 < a := ha
    rw [mul_rpow hw.le ha0.le, show -(w * a) = -a * w by ring]
    have hwpow : w ^ (1 - p) * w ^ (p - 1) = 1 := by
      rw [← rpow_add hw, show (1 - p) + (p - 1) = 0 by ring, rpow_zero]
    linear_combination -(exp (-a * w) * a ^ (p - 1)) * hwpow
  rw [hEq, hcomp]
  have hpow : w ^ (1 - p) * w⁻¹ = w ^ (-p) := by
    rw [← rpow_neg_one w, ← rpow_add hw]; congr 1; ring
  linear_combination Gamma p * hpow

theorem integrableOn_exp_mul_rpow {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun a : ℝ => Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1)) (Set.Ioi 0) volume :=
  integrableOn_exp_mul_rpow_w (half_pos hs) (sq_pos_of_pos hr)

theorem rpow_neg_eq_gamma_integral {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    r ^ (-s) = (Real.Gamma (s / 2))⁻¹ *
      ∫ a in Set.Ioi (0 : ℝ), Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1) := by
  have hs2 : 0 < s / 2 := half_pos hs
  rw [integral_exp_mul_rpow_w hs2 (sq_pos_of_pos hr),
    show (r ^ 2) ^ (-(s / 2)) = r ^ (-s) by
      rw [show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← rpow_mul hr.le]; congr 1; ring,
    ← mul_assoc, inv_mul_cancel₀ (Gamma_pos_of_pos hs2).ne', one_mul]

lemma integrable_exp_neg_mul_sq_norm {m : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin m) => Real.exp (-c * ‖ξ‖ ^ 2)) volume := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin m) (show 0 < (c : ℂ).re by simpa using hc) 0 (0 : Vec m)).norm
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1; simp [Complex.mul_re, ← Complex.ofReal_pow]

theorem gaussian_fourier_rep {m : ℕ} {a : ℝ} (ha : 0 < a) (w : EuclideanSpace ℝ (Fin m)) :
    Real.exp (-a * ‖w‖ ^ 2) = (4 * Real.pi * a) ^ (-(m : ℝ) / 2) *
      ∫ ξ : EuclideanSpace ℝ (Fin m),
        Real.exp (-‖ξ‖ ^ 2 / (4 * a)) * Real.cos (inner ℝ ξ w) := by
  let b : ℂ := ((4 * a)⁻¹ : ℝ)
  have hb_re : 0 < b.re := by simp [b]; positivity
  have hintC := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin m) hb_re Complex.I w
  have hval := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin m) hb_re Complex.I w
  have hre : (∫ ξ : Vec m, Complex.exp (-b * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (inner ℝ w ξ : ℂ))).re =
      ∫ ξ : Vec m, exp (-‖ξ‖ ^ 2 / (4 * a)) * cos (inner ℝ ξ w) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hintC]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change (Complex.exp (-b * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (inner ℝ w ξ : ℂ))).re = _
    rw [Complex.exp_re]
    have h1 : (-b * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (inner ℝ w ξ : ℂ)).re = -‖ξ‖ ^ 2 / (4 * a) := by
      simp only [b, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq, Complex.mul_im]; ring
    have h2 : (-b * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (inner ℝ w ξ : ℂ)).im = inner ℝ ξ w := by
      simp only [b, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq, Complex.mul_re]
      rw [real_inner_comm]; ring
    rw [h1, h2]
  have hrhs_re : ((Real.pi / b) ^ (Fintype.card (Fin m) / 2 : ℂ) *
      Complex.exp (Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * b))).re =
      (4 * Real.pi * a) ^ ((m : ℝ) / 2) * exp (-a * ‖w‖ ^ 2) := by
    have hpb : (Real.pi : ℂ) / b = ((4 * Real.pi * a : ℝ) : ℂ) := by
      simp only [b, div_eq_mul_inv, ← Complex.ofReal_inv, inv_inv]; push_cast; ring
    have hpow : (Real.pi / b) ^ (Fintype.card (Fin m) / 2 : ℂ) =
        (((4 * Real.pi * a) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
      rw [hpb, show (Fintype.card (Fin m) / 2 : ℂ) = (((m : ℝ) / 2 : ℝ) : ℂ) by simp,
        ← Complex.ofReal_cpow (by positivity)]
    have hexp_arg : Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * b) = ((-a * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.I_sq]
      have h4b : (4 : ℂ) * b = ((a : ℂ))⁻¹ := by
        dsimp [b]; push_cast; field_simp [show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne']
      rw [h4b, div_inv_eq_mul]; push_cast; ring
    rw [hpow, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre, hval, hrhs_re, ← mul_assoc, ← rpow_add (by positivity),
    show -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 by ring, rpow_zero, one_mul]

private lemma bdd_inner_integral_props {m : ℕ} (ρ : Measure (Vec m)) [IsFiniteMeasure ρ]
    {g : ℝ → ℝ} (hg : Continuous g) (hbd : ∀ t, |g t| ≤ 1) :
    Continuous (fun ξ : Vec m => ∫ x, g (inner ℝ ξ x) ∂ρ) ∧
    ∀ ξ : Vec m, |∫ x, g (inner ℝ ξ x) ∂ρ| ≤ ρ.real univ := by
  have hi : Continuous (fun p : Vec m × Vec m => inner ℝ p.1 p.2) := continuous_inner
  refine ⟨continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun _ => (hg.comp (hi.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun x => by rw [norm_eq_abs]; exact hbd _)
    (integrable_const 1)
    (Eventually.of_forall fun _ => hg.comp (hi.comp (continuous_id.prodMk continuous_const))),
    fun ξ => ?_⟩
  calc |∫ x, g (inner ℝ ξ x) ∂ρ| = ‖∫ x, g (inner ℝ ξ x) ∂ρ‖ := (norm_eq_abs _).symm
    _ ≤ ∫ x, ‖g (inner ℝ ξ x)‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Vec m, (1 : ℝ) ∂ρ := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const 1) (Eventually.of_forall fun x => by dsimp only; rw [norm_eq_abs]; exact hbd _)
    _ = ρ.real univ := by simp [Measure.real]

private lemma gaussian_double_integral_fourier {m : ℕ} {a : ℝ} (ha : 0 < a)
    (ρ₁ ρ₂ : Measure (Vec m)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    ∫ x, ∫ y, exp (-a * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁ =
      (4 * Real.pi * a) ^ (-(m : ℝ) / 2) *
        ∫ ξ : Vec m, exp (-‖ξ‖ ^ 2 / (4 * a)) *
          ((∫ x, cos (inner ℝ ξ x) ∂ρ₁) * (∫ y, cos (inner ℝ ξ y) ∂ρ₂) +
           (∫ x, sin (inner ℝ ξ x) ∂ρ₁) * (∫ y, sin (inner ℝ ξ y) ∂ρ₂)) := by
  let w : Vec m → ℝ := fun ξ => exp (-‖ξ‖ ^ 2 / (4 * a))
  have hw_int : Integrable w volume :=
    (integrable_exp_neg_mul_sq_norm (m := m) (c := (4 * a)⁻¹) (by positivity)).congr
      (Eventually.of_forall fun ξ => by dsimp only [w]; congr 1; ring)
  have hi : Continuous (fun p : Vec m × Vec m => inner ℝ p.1 p.2) := continuous_inner
  have hF_int : Integrable
      (fun p : (Vec m × Vec m) × Vec m => w p.2 * cos (inner ℝ p.2 (p.1.1 - p.1.2)))
      ((ρ₁.prod ρ₂).prod volume) := by
    have hcont : Continuous
        (fun p : (Vec m × Vec m) × Vec m => w p.2 * cos (inner ℝ p.2 (p.1.1 - p.1.2))) :=
      ((continuous_exp.comp (((continuous_norm.pow 2).neg).div_const _)).comp continuous_snd).mul
        (continuous_cos.comp (hi.comp (continuous_snd.prodMk
          ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))))
    have hdom : Integrable (fun p : (Vec m × Vec m) × Vec m => w p.2) ((ρ₁.prod ρ₂).prod volume) := by
      simpa using (integrable_const (1 : ℝ) (μ := ρ₁.prod ρ₂)).mul_prod hw_int
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le]
    nlinarith [abs_cos_le_one (inner ℝ p.2 (p.1.1 - p.1.2)), exp_pos (-‖p.2‖ ^ 2 / (4 * a))]
  rw [← integral_prod _ (integrable_exp_pair ha.le ρ₁ ρ₂)]
  have hstep1 : ∫ p : Vec m × Vec m, exp (-a * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂) =
      (4 * Real.pi * a) ^ (-(m : ℝ) / 2) *
        ∫ p : Vec m × Vec m, (∫ ξ : Vec m, w ξ * cos (inner ℝ ξ (p.1 - p.2)) ∂volume) ∂(ρ₁.prod ρ₂) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => gaussian_fourier_rep ha (p.1 - p.2))
  rw [hstep1, integral_integral_swap hF_int]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only; rw [integral_const_mul]; congr 1
  have hint_g : ∀ (g : ℝ → ℝ), Continuous g → (∀ t, |g t| ≤ 1) →
      ∀ (ρ : Measure (Vec m)) [IsFiniteMeasure ρ], Integrable (fun x => g (inner ℝ ξ x)) ρ :=
    fun g hg hbd ρ _ => (integrable_const (1 : ℝ)).mono'
      (hg.comp (hi.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_eq_abs]; exact hbd _)
  have hexp : (fun p : Vec m × Vec m => cos (inner ℝ ξ (p.1 - p.2))) =
      fun p => cos (inner ℝ ξ p.1) * cos (inner ℝ ξ p.2) + sin (inner ℝ ξ p.1) * sin (inner ℝ ξ p.2) := by
    ext p; rw [inner_sub_right, cos_sub]
  rw [hexp, integral_add ((hint_g cos continuous_cos abs_cos_le_one ρ₁).mul_prod
      (hint_g cos continuous_cos abs_cos_le_one ρ₂))
    ((hint_g sin continuous_sin abs_sin_le_one ρ₁).mul_prod
      (hint_g sin continuous_sin abs_sin_le_one ρ₂)),
    integral_prod_mul (fun x => cos (inner ℝ ξ x)) (fun y => cos (inner ℝ ξ y)),
    integral_prod_mul (fun x => sin (inner ℝ ξ x)) (fun y => sin (inner ℝ ξ y))]

private lemma integrable_fourier_pair {m : ℕ} {a : ℝ} (ha : 0 < a)
    (ρ₁ ρ₂ : Measure (Vec m)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    Integrable (fun ξ : Vec m => exp (-‖ξ‖ ^ 2 / (4 * a)) *
      ((∫ x, cos (inner ℝ ξ x) ∂ρ₁) * (∫ y, cos (inner ℝ ξ y) ∂ρ₂) +
       (∫ x, sin (inner ℝ ξ x) ∂ρ₁) * (∫ y, sin (inner ℝ ξ y) ∂ρ₂))) volume := by
  have hw_int : Integrable (fun ξ : Vec m => exp (-‖ξ‖ ^ 2 / (4 * a))) volume :=
    (integrable_exp_neg_mul_sq_norm (m := m) (c := (4 * a)⁻¹) (by positivity)).congr
      (Eventually.of_forall fun _ => by dsimp only; congr 1; ring)
  have hc1 := bdd_inner_integral_props ρ₁ continuous_cos abs_cos_le_one
  have hs1 := bdd_inner_integral_props ρ₁ continuous_sin abs_sin_le_one
  have hc2 := bdd_inner_integral_props ρ₂ continuous_cos abs_cos_le_one
  have hs2 := bdd_inner_integral_props ρ₂ continuous_sin abs_sin_le_one
  let M : ℝ := 2 * (ρ₁.real univ * ρ₂.real univ)
  refine (hw_int.const_mul M).mono'
    ((continuous_exp.comp (((continuous_norm.pow 2).neg).div_const _)).mul
      ((hc1.1.mul hc2.1).add (hs1.1.mul hs2.1))).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le]
  have hm1 := mul_le_mul (hc1.2 ξ) (hc2.2 ξ) (abs_nonneg _) ENNReal.toReal_nonneg
  have hm2 := mul_le_mul (hs1.2 ξ) (hs2.2 ξ) (abs_nonneg _) ENNReal.toReal_nonneg
  have hadd := abs_add_le ((∫ x, cos (inner ℝ ξ x) ∂ρ₁) * (∫ y, cos (inner ℝ ξ y) ∂ρ₂))
    ((∫ x, sin (inner ℝ ξ x) ∂ρ₁) * (∫ y, sin (inner ℝ ξ y) ∂ρ₂))
  rw [abs_mul, abs_mul] at hadd
  have htri : |(∫ x, cos (inner ℝ ξ x) ∂ρ₁) * (∫ y, cos (inner ℝ ξ y) ∂ρ₂) +
      (∫ x, sin (inner ℝ ξ x) ∂ρ₁) * (∫ y, sin (inner ℝ ξ y) ∂ρ₂)| ≤ M := by dsimp [M]; linarith
  nlinarith [exp_pos (-‖ξ‖ ^ 2 / (4 * a))]

theorem gaussian_pos_def_measures {m : ℕ} {a : ℝ} (ha : 0 < a)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ (∫ x, ∫ y, Real.exp (-a * ‖x - y‖ ^ 2) ∂μ ∂μ) -
        2 * (∫ x, ∫ y, Real.exp (-a * ‖x - y‖ ^ 2) ∂ν ∂μ) +
        (∫ x, ∫ y, Real.exp (-a * ‖x - y‖ ^ 2) ∂ν ∂ν) := by
  rw [gaussian_double_integral_fourier ha μ μ, gaussian_double_integral_fourier ha μ ν,
    gaussian_double_integral_fourier ha ν ν]
  let fμμ : Vec m → ℝ := fun ξ => exp (-‖ξ‖ ^ 2 / (4 * a)) *
    ((∫ x, cos (inner ℝ ξ x) ∂μ) * (∫ y, cos (inner ℝ ξ y) ∂μ) +
     (∫ x, sin (inner ℝ ξ x) ∂μ) * (∫ y, sin (inner ℝ ξ y) ∂μ))
  let fμν : Vec m → ℝ := fun ξ => exp (-‖ξ‖ ^ 2 / (4 * a)) *
    ((∫ x, cos (inner ℝ ξ x) ∂μ) * (∫ y, cos (inner ℝ ξ y) ∂ν) +
     (∫ x, sin (inner ℝ ξ x) ∂μ) * (∫ y, sin (inner ℝ ξ y) ∂ν))
  let fνν : Vec m → ℝ := fun ξ => exp (-‖ξ‖ ^ 2 / (4 * a)) *
    ((∫ x, cos (inner ℝ ξ x) ∂ν) * (∫ y, cos (inner ℝ ξ y) ∂ν) +
     (∫ x, sin (inner ℝ ξ x) ∂ν) * (∫ y, sin (inner ℝ ξ y) ∂ν))
  have h1 : Integrable fμμ volume := integrable_fourier_pair ha μ μ
  have h2 : Integrable (fun ξ => 2 * fμν ξ) volume := (integrable_fourier_pair ha μ ν).const_mul 2
  have h3 : Integrable fνν volume := integrable_fourier_pair ha ν ν
  have h12 : Integrable (fun ξ => fμμ ξ - 2 * fμν ξ) volume := h1.sub h2
  have hlin : (∫ ξ, fμμ ξ) - 2 * (∫ ξ, fμν ξ) + (∫ ξ, fνν ξ) =
      ∫ ξ, exp (-‖ξ‖ ^ 2 / (4 * a)) *
        (((∫ x, cos (inner ℝ ξ x) ∂μ) - (∫ x, cos (inner ℝ ξ x) ∂ν)) ^ 2 +
         ((∫ x, sin (inner ℝ ξ x) ∂μ) - (∫ x, sin (inner ℝ ξ x) ∂ν)) ^ 2) := by
    rw [← integral_const_mul 2, ← integral_sub h1 h2, ← integral_add h12 h3]
    exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp [fμμ, fμν, fνν]; ring)
  change 0 ≤ (4 * Real.pi * a) ^ (-(m : ℝ) / 2) * (∫ ξ, fμμ ξ) -
      2 * ((4 * Real.pi * a) ^ (-(m : ℝ) / 2) * (∫ ξ, fμν ξ)) +
      (4 * Real.pi * a) ^ (-(m : ℝ) / 2) * (∫ ξ, fνν ξ)
  rw [show (4 * Real.pi * a) ^ (-(m : ℝ) / 2) * (∫ ξ, fμμ ξ) -
      2 * ((4 * Real.pi * a) ^ (-(m : ℝ) / 2) * (∫ ξ, fμν ξ)) +
      (4 * Real.pi * a) ^ (-(m : ℝ) / 2) * (∫ ξ, fνν ξ) =
      (4 * Real.pi * a) ^ (-(m : ℝ) / 2) * ((∫ ξ, fμμ ξ) - 2 * (∫ ξ, fμν ξ) + (∫ ξ, fνν ξ)) by ring, hlin]
  exact mul_nonneg (rpow_nonneg (by positivity) _)
    (integral_nonneg fun _ => mul_nonneg (exp_pos _).le (by positivity))

private def truncK (s : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (Gamma (s / 2))⁻¹ * ∫ a in Ioo ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1), exp (-a * r ^ 2) * a ^ (s / 2 - 1)

private lemma truncK_Ioo_subset (n : ℕ) :
    Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ⊆ Ioo (0 : ℝ) ((n : ℝ) + 1) :=
  fun _ ha => ⟨lt_trans (by positivity) ha.1, ha.2⟩

private lemma truncK_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) (r : ℝ) : 0 ≤ truncK s n r :=
  mul_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos (half_pos hs)).le)
    (setIntegral_nonneg measurableSet_Ioo fun _ ha =>
      mul_nonneg (exp_pos _).le (rpow_nonneg (lt_trans (by positivity) ha.1).le _))

private lemma truncK_continuous_and_le {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Continuous (truncK s n) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, truncK s n r ≤ M := by
  have hG := Gamma_pos_of_pos (half_pos hs)
  let S := Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)
  have hint_a : IntegrableOn (fun a : ℝ => a ^ (s / 2 - 1)) S volume :=
    (integrableOn_rpow_Ioo (half_pos hs) (by positivity)).mono_set (truncK_Ioo_subset n)
  refine ⟨Continuous.const_mul (continuous_of_dominated (bound := fun a => a ^ (s / 2 - 1))
    (fun r => (integrableOn_exp_mul_rpow_Ioo (half_pos hs) (by positivity) (sq_nonneg r)
      measurableSet_Ioo (truncK_Ioo_subset n)).aestronglyMeasurable)
    (fun r => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
      have ha0 : 0 < a := (truncK_Ioo_subset n ha).1
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg ha0.le _))]
      nlinarith [exp_neg_mul_le_one ha0.le (sq_nonneg r), rpow_nonneg ha0.le (s / 2 - 1)])
    hint_a
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ _
        exact (continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul continuous_const)) _,
    ⟨(Gamma (s / 2))⁻¹ * ∫ a in S, a ^ (s / 2 - 1),
      mul_nonneg (inv_nonneg.mpr hG.le) (setIntegral_nonneg measurableSet_Ioo fun _ ha =>
        rpow_nonneg (truncK_Ioo_subset n ha).1.le _),
      fun r => mul_le_mul_of_nonneg_left (setIntegral_mono_on
        (integrableOn_exp_mul_rpow_Ioo (half_pos hs) (by positivity) (sq_nonneg r)
          measurableSet_Ioo (truncK_Ioo_subset n))
        hint_a measurableSet_Ioo fun a ha => by
          have ha0 : 0 < a := (truncK_Ioo_subset n ha).1
          nlinarith [exp_neg_mul_le_one ha0.le (sq_nonneg r), rpow_nonneg ha0.le (s / 2 - 1)])
        (inv_nonneg.mpr hG.le)⟩⟩

private lemma truncK_monotone_tendsto {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Monotone (fun n : ℕ => truncK s n r) ∧
    Tendsto (fun n : ℕ => truncK s n r) atTop (nhds (r ^ (-s))) := by
  have hGpos := Gamma_pos_of_pos (half_pos hs)
  have hint := integrableOn_exp_mul_rpow hs hr
  have hsub : ∀ n : ℕ, Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ⊆ Ioi (0 : ℝ) :=
    fun n _ ha => (truncK_Ioo_subset n ha).1
  constructor
  · intro m n hmn
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hGpos.le)
    have hsub_mn : Ioo (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1) ⊆ Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) := by
      intro _ ha
      have hmnR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact ⟨lt_of_le_of_lt (inv_anti₀ (by positivity) hmnR) ha.1, lt_of_lt_of_le ha.2 hmnR⟩
    exact integral_mono_measure (Measure.restrict_mono hsub_mn le_rfl)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ ha
          exact mul_nonneg (exp_pos _).le (rpow_nonneg (hsub n ha).le _))
      (hint.mono_set (hsub n))
  · rw [rpow_neg_eq_gamma_integral hs hr]
    refine Tendsto.const_mul _ ?_
    let f : ℝ → ℝ := fun a => exp (-a * r ^ 2) * a ^ (s / 2 - 1)
    have hlim : Tendsto
        (fun n : ℕ => ∫ a in Ioi (0 : ℝ), indicator (Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)) f a)
        atTop (nhds (∫ a in Ioi (0 : ℝ), f a)) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun a => |f a|)
        (fun _ => hint.aestronglyMeasurable.indicator measurableSet_Ioo) hint.norm ?_ ?_
      · intro n; filter_upwards with a; rw [norm_eq_abs]
        by_cases ha : a ∈ Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)
        · rw [indicator_of_mem ha]
        · rw [indicator_of_notMem ha, abs_zero]; exact abs_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
        have ha0 : 0 < a := ha
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt a⁻¹
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt a
        filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
        have hn1 : (N₁ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
        have hn2 : (N₂ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
        exact (indicator_of_mem (show a ∈ Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) from
          ⟨by rw [inv_lt_comm₀ (by positivity) ha0]; linarith, by linarith⟩) f).symm
    exact hlim.congr fun n => by rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (hsub n)]

private lemma truncK_double_integral {m : ℕ} {s : ℝ} (hs : 0 < s) (n : ℕ)
    (ρ₁ ρ₂ : Measure (Vec m)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    ∫ x, ∫ y, truncK s n ‖x - y‖ ∂ρ₂ ∂ρ₁ =
      (Gamma (s / 2))⁻¹ * ∫ a in Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1),
        a ^ (s / 2 - 1) * (∫ x, ∫ y, exp (-a * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁) := by
  let S := Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)
  obtain ⟨hK_cont, M, _, hM⟩ := truncK_continuous_and_le hs n
  have hint_a : IntegrableOn (fun a : ℝ => a ^ (s / 2 - 1)) S volume :=
    (integrableOn_rpow_Ioo (half_pos hs) (by positivity)).mono_set (truncK_Ioo_subset n)
  have hK_int : Integrable (fun p : Vec m × Vec m => truncK s n ‖p.1 - p.2‖) (ρ₁.prod ρ₂) :=
    (integrable_const M).mono' (hK_cont.comp (continuous_fst.sub continuous_snd).norm).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [norm_eq_abs, abs_of_nonneg (truncK_nonneg hs n _)]; exact hM _)
  have hF_int : Integrable
      (fun q : (Vec m × Vec m) × ℝ => exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) * q.2 ^ (s / 2 - 1))
      ((ρ₁.prod ρ₂).prod (volume.restrict S)) := by
    have hdom : Integrable (fun q : (Vec m × Vec m) × ℝ => q.2 ^ (s / 2 - 1))
        ((ρ₁.prod ρ₂).prod (volume.restrict S)) := by
      simpa using (integrable_const (1 : ℝ) (μ := ρ₁.prod ρ₂)).mul_prod hint_a
    have hm1 : Measurable (fun q : (Vec m × Vec m) × ℝ => exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2)) :=
      (continuous_exp.comp ((continuous_snd.neg).mul
        (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).norm.pow 2))).measurable
    refine hdom.mono' (hm1.mul ((measurable_id.pow_const _).comp measurable_snd)).aestronglyMeasurable ?_
    have hae : ∀ᵐ q ∂((ρ₁.prod ρ₂).prod (volume.restrict S)), q.2 ∈ S := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)]
      exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae] with q hq
    have hq0 : 0 < q.2 := (truncK_Ioo_subset n hq).1
    rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg hq0.le _))]
    nlinarith [exp_neg_mul_le_one hq0.le (sq_nonneg ‖q.1.1 - q.1.2‖), rpow_nonneg hq0.le (s / 2 - 1)]
  rw [← integral_prod _ hK_int]
  change ∫ p : Vec m × Vec m, ((Gamma (s / 2))⁻¹ *
      ∫ a in S, exp (-a * ‖p.1 - p.2‖ ^ 2) * a ^ (s / 2 - 1)) ∂(ρ₁.prod ρ₂) = _
  rw [integral_const_mul, integral_integral_swap hF_int]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ha => by
    rw [integral_mul_const, mul_comm, integral_prod _ (integrable_exp_pair (truncK_Ioo_subset n ha).1.le ρ₁ ρ₂)]

private lemma truncK_lintegral_tendsto {m : ℕ} {s : ℝ} (hs : 0 < s)
    (ρ₁ ρ₂ : Measure (Vec m)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [NullSingletonClass ρ₂]
    (hfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ρ₂ ∂ρ₁ ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ x, ∫ y, truncK s n ‖x - y‖ ∂ρ₂ ∂ρ₁) atTop
      (nhds (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ρ₂ ∂ρ₁).toReal) := by
  have hK_eq_lint : ∀ n : ℕ, ∫ x, ∫ y, truncK s n ‖x - y‖ ∂ρ₂ ∂ρ₁ =
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (truncK s n ‖x - y‖) ∂ρ₂ ∂ρ₁).toReal := by
    intro n
    obtain ⟨hK_cont, M, _, hM⟩ := truncK_continuous_and_le hs n
    have hinner : ∀ x, Integrable (fun y => truncK s n ‖x - y‖) ρ₂ := fun _ =>
      (integrable_const M).mono'
        (hK_cont.comp (continuous_const.sub continuous_id).norm).aestronglyMeasurable
        (Eventually.of_forall fun _ => by rw [norm_eq_abs, abs_of_nonneg (truncK_nonneg hs n _)]; exact hM _)
    have houter : Integrable (fun x => ∫ y, truncK s n ‖x - y‖ ∂ρ₂) ρ₁ := by
      have hc : Continuous (fun x => ∫ y, truncK s n ‖x - y‖ ∂ρ₂) :=
        continuous_of_dominated (bound := fun _ => M)
          (fun _ => (hK_cont.comp (continuous_const.sub continuous_id).norm).aestronglyMeasurable)
          (fun _ => Eventually.of_forall fun _ => by rw [norm_eq_abs, abs_of_nonneg (truncK_nonneg hs n _)]; exact hM _)
          (integrable_const M)
          (Eventually.of_forall fun _ => hK_cont.comp (continuous_id.sub continuous_const).norm)
      refine (integrable_const (M * ρ₂.real univ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => truncK_nonneg hs n _)]
      calc ∫ y, truncK s n ‖x - y‖ ∂ρ₂ ≤ ∫ _ : Vec m, M ∂ρ₂ :=
            integral_mono (hinner x) (integrable_const M) fun _ => hM _
        _ = M * ρ₂.real univ := by simp [Measure.real, mul_comm]
    simp_rw [fun x => (ofReal_integral_eq_lintegral_ofReal (hinner x)
      (Eventually.of_forall fun _ => truncK_nonneg hs n _)).symm]
    rw [← ofReal_integral_eq_lintegral_ofReal houter
      (Eventually.of_forall fun _ => integral_nonneg fun _ => truncK_nonneg hs n _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => integral_nonneg fun _ => truncK_nonneg hs n _)]
  simp_rw [hK_eq_lint]
  refine (ENNReal.continuousAt_toReal hfin).tendsto.comp ?_
  let f : ℕ → Vec m → Vec m → ℝ≥0∞ := fun n x y => if x = y then 0 else ENNReal.ofReal (truncK s n ‖x - y‖)
  have hf_eq : ∀ n x, ∫⁻ y, ENNReal.ofReal (truncK s n ‖x - y‖) ∂ρ₂ = ∫⁻ y, f n x y ∂ρ₂ := fun n x =>
    lintegral_congr_ae <| by
      have hne : ∀ᵐ y ∂ρ₂, y ≠ x := by
        rw [ae_iff, show {y : Vec m | ¬ y ≠ x} = {x} by ext y; simp]
        exact measure_singleton x
      filter_upwards [hne] with y hy; simp [f, hy.symm]
  have hf_mono : ∀ x y, Monotone (fun n => f n x y) := fun x y _ _ hab => by
    by_cases hxy : x = y
    · simp [f, hxy]
    · simp only [f, hxy, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal ((truncK_monotone_tendsto hs (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).1 hab)
  have hf_iSup : ∀ x y, (⨆ n, f n x y) = ENNReal.ofReal (‖x - y‖ ^ (-s)) := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp [f, zero_rpow (neg_ne_zero.mpr hs.ne')]
    · exact tendsto_nhds_unique (tendsto_atTop_iSup (hf_mono x y)) (by
        simp only [f, hxy, ↓reduceIte]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (truncK_monotone_tendsto hs (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).2)
  have hf_meas : ∀ n x, Measurable (f n x) := fun n x =>
    Measurable.ite (by convert measurableSet_singleton x using 1; ext y; simp [eq_comm]) measurable_const
      (ENNReal.measurable_ofReal.comp ((truncK_continuous_and_le hs n).1.comp
        (continuous_const.sub continuous_id).norm).measurable)
  have hf_outer_meas : ∀ n, Measurable (fun x => ∫⁻ y, f n x y ∂ρ₂) := fun n =>
    (Measurable.ite isClosed_diagonal.measurableSet measurable_const
      (ENNReal.measurable_ofReal.comp ((truncK_continuous_and_le hs n).1.comp
        (continuous_fst.sub continuous_snd).norm).measurable) : Measurable (uncurry (f n))).lintegral_prod_right'
  rw [show (fun n => ∫⁻ x, ∫⁻ y, ENNReal.ofReal (truncK s n ‖x - y‖) ∂ρ₂ ∂ρ₁) =
      fun n => ∫⁻ x, ∫⁻ y, f n x y ∂ρ₂ ∂ρ₁ from funext fun n => lintegral_congr fun x => hf_eq n x]
  have hSup : (⨆ n, ∫⁻ x, ∫⁻ y, f n x y ∂ρ₂ ∂ρ₁) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ρ₂ ∂ρ₁ := by
    rw [← lintegral_iSup hf_outer_meas (fun _ _ hab _ => lintegral_mono fun y => hf_mono _ y hab)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_iSup (fun n => hf_meas n x) (fun _ _ hab y => hf_mono x y hab)]
    exact lintegral_congr fun y => hf_iSup x y
  rw [← hSup]
  exact tendsto_atTop_iSup fun _ _ hab => lintegral_mono fun _ => lintegral_mono fun _ => hf_mono _ _ hab

private lemma integrableOn_truncK_gaussian {m : ℕ} {s : ℝ} (hs : 0 < s) (n : ℕ)
    (ρ₁ ρ₂ : Measure (Vec m)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    IntegrableOn (fun a : ℝ => a ^ (s / 2 - 1) * ∫ x, ∫ y, exp (-a * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁)
      (Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)) volume := by
  let S := Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)
  have hint_a : IntegrableOn (fun a : ℝ => a ^ (s / 2 - 1)) S volume :=
    (integrableOn_rpow_Ioo (half_pos hs) (by positivity)).mono_set (truncK_Ioo_subset n)
  have hpt : ∀ p : Vec m × Vec m, ContinuousOn (fun a : ℝ => exp (-a * ‖p.1 - p.2‖ ^ 2)) S := fun p =>
    (continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousOn
  have hcont_prod : ContinuousOn (fun a : ℝ => ∫ p : Vec m × Vec m, exp (-a * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂)) S :=
    continuousOn_of_dominated (F := fun a (p : Vec m × Vec m) => exp (-a * ‖p.1 - p.2‖ ^ 2))
      (bound := fun _ => (1 : ℝ))
      (fun a ha => (integrable_exp_pair (truncK_Ioo_subset n ha).1.le ρ₁ ρ₂).aestronglyMeasurable)
      (fun a ha => Eventually.of_forall fun p => by
        rw [norm_eq_abs, abs_of_nonneg (exp_pos _).le]
        exact exp_neg_mul_le_one (truncK_Ioo_subset n ha).1.le (sq_nonneg _))
      (integrable_const 1)
      (Eventually.of_forall hpt)
  have hcont_on : ContinuousOn (fun a : ℝ => ∫ x, ∫ y, exp (-a * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁) S :=
    hcont_prod.congr fun _ ha => (integral_prod _ (integrable_exp_pair (truncK_Ioo_subset n ha).1.le ρ₁ ρ₂)).symm
  refine (hint_a.mul_const (ρ₁.real univ * ρ₂.real univ)).mono'
    (hint_a.aestronglyMeasurable.mul (hcont_on.aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  have ha0 : 0 < a := (truncK_Ioo_subset n ha).1
  have hinner_nn : 0 ≤ ∫ x, ∫ y, exp (-a * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁ :=
    integral_nonneg fun _ => integral_nonneg fun _ => (exp_pos _).le
  have hinner_le : ∫ x, ∫ y, exp (-a * ‖x - y‖ ^ 2) ∂ρ₂ ∂ρ₁ ≤ ρ₁.real univ * ρ₂.real univ := by
    rw [← integral_prod _ (integrable_exp_pair ha0.le ρ₁ ρ₂)]
    calc ∫ p : Vec m × Vec m, exp (-a * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂)
        ≤ ∫ _ : Vec m × Vec m, (1 : ℝ) ∂(ρ₁.prod ρ₂) :=
          integral_mono (integrable_exp_pair ha0.le ρ₁ ρ₂) (integrable_const 1) fun _ =>
            exp_neg_mul_le_one ha0.le (sq_nonneg _)
      _ = ρ₁.real univ * ρ₂.real univ := by
          simp only [integral_const, smul_eq_mul, mul_one, Measure.real]
          rw [← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg ha0.le _) hinner_nn)]
  exact mul_le_mul_of_nonneg_left hinner_le (rpow_nonneg ha0.le _)

theorem riesz_pos_def_measures {m : ℕ} {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hμμ : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂μ ∂μ ≠ ⊤)
    (hνμ : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ν ∂μ ≠ ⊤)
    (hνν : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ν ∂ν ≠ ⊤) :
    2 * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ν ∂μ).toReal ≤
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂μ ∂μ).toReal +
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ν ∂ν).toReal := by
  have hGpos := Gamma_pos_of_pos (half_pos hs)
  have hstep_n : ∀ n : ℕ, 2 * (∫ x, ∫ y, truncK s n ‖x - y‖ ∂ν ∂μ) ≤
      (∫ x, ∫ y, truncK s n ‖x - y‖ ∂μ ∂μ) + (∫ x, ∫ y, truncK s n ‖x - y‖ ∂ν ∂ν) := by
    intro n
    rw [truncK_double_integral hs n μ ν, truncK_double_integral hs n μ μ,
      truncK_double_integral hs n ν ν]
    have hIμν := integrableOn_truncK_gaussian hs n μ ν
    have hIμμ := integrableOn_truncK_gaussian hs n μ μ
    have hIνν := integrableOn_truncK_gaussian hs n ν ν
    have hsum : IntegrableOn (fun a : ℝ =>
        a ^ (s / 2 - 1) * (∫ x, ∫ y, exp (-a * ‖x - y‖ ^ 2) ∂μ ∂μ) +
        a ^ (s / 2 - 1) * (∫ x, ∫ y, exp (-a * ‖x - y‖ ^ 2) ∂ν ∂ν))
        (Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)) volume := hIμμ.add hIνν
    have hlin := mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (hIμν.const_mul 2) hsum measurableSet_Ioo fun a ha => by
        have ha0 : 0 < a := (truncK_Ioo_subset n ha).1
        have hpd := gaussian_pos_def_measures ha0 μ ν
        have hpow : 0 ≤ a ^ (s / 2 - 1) := rpow_nonneg ha0.le _
        nlinarith)
      (inv_nonneg.mpr hGpos.le)
    rw [integral_const_mul, integral_add hIμμ hIνν] at hlin
    linarith
  exact le_of_tendsto_of_tendsto ((truncK_lintegral_tendsto hs μ ν hνμ).const_mul 2)
    ((truncK_lintegral_tendsto hs μ μ hμμ).add (truncK_lintegral_tendsto hs ν ν hνν))
    (Eventually.of_forall hstep_n)

theorem riesz_pos_def_measures_of_noAtoms {m : ℕ} {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NoAtoms μ] [NoAtoms ν]
    (hμμ : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂μ ∂μ ≠ ⊤)
    (hνμ : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ν ∂μ ≠ ⊤)
    (hνν : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ν ∂ν ≠ ⊤) :
    2 * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ν ∂μ).toReal ≤
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂μ ∂μ).toReal +
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ν ∂ν).toReal := by
  have : NullSingletonClass μ := nullSingletonClass_of_noAtoms μ
  have : NullSingletonClass ν := nullSingletonClass_of_noAtoms ν
  exact riesz_pos_def_measures hs μ ν hμμ hνμ hνν

theorem riesz_pos_def_measures_real {m : ℕ} {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hμμ₁ : ∀ᵐ x ∂μ, Integrable (fun y => ‖x - y‖ ^ (-s)) μ)
    (hμμ₂ : Integrable (fun x => ∫ y, ‖x - y‖ ^ (-s) ∂μ) μ)
    (hνμ₁ : ∀ᵐ x ∂μ, Integrable (fun y => ‖x - y‖ ^ (-s)) ν)
    (hνμ₂ : Integrable (fun x => ∫ y, ‖x - y‖ ^ (-s) ∂ν) μ)
    (hνν₁ : ∀ᵐ x ∂ν, Integrable (fun y => ‖x - y‖ ^ (-s)) ν)
    (hνν₂ : Integrable (fun x => ∫ y, ‖x - y‖ ^ (-s) ∂ν) ν) :
    2 * (∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂ν ∂μ) ≤
      (∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂μ ∂μ) + (∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂ν ∂ν) := by
  have hconv : ∀ (ρ₁ ρ₂ : Measure (Vec m)),
      (∀ᵐ x ∂ρ₁, Integrable (fun y => ‖x - y‖ ^ (-s)) ρ₂) →
      Integrable (fun x => ∫ y, ‖x - y‖ ^ (-s) ∂ρ₂) ρ₁ →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ρ₂ ∂ρ₁ =
        ENNReal.ofReal (∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂ρ₂ ∂ρ₁) := fun ρ₁ ρ₂ h1 h2 => by
    have hae : ∀ᵐ x ∂ρ₁, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) ∂ρ₂ =
        ENNReal.ofReal (∫ y, ‖x - y‖ ^ (-s) ∂ρ₂) := by
      filter_upwards [h1] with _ hx
      exact (ofReal_integral_eq_lintegral_ofReal hx
        (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)).symm
    rw [lintegral_congr_ae hae]
    exact (ofReal_integral_eq_lintegral_ofReal h2
      (Eventually.of_forall fun _ => integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _)).symm
  have h1 := hconv μ μ hμμ₁ hμμ₂; have h2 := hconv μ ν hνμ₁ hνμ₂; have h3 := hconv ν ν hνν₁ hνν₂
  have hmain := riesz_pos_def_measures hs μ ν (by rw [h1]; exact ENNReal.ofReal_ne_top)
    (by rw [h2]; exact ENNReal.ofReal_ne_top) (by rw [h3]; exact ENNReal.ofReal_ne_top)
  have hnn : ∀ (ρ₁ ρ₂ : Measure (Vec m)), 0 ≤ ∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂ρ₂ ∂ρ₁ := fun _ _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  rwa [h1, h2, h3, ENNReal.toReal_ofReal (hnn μ ν), ENNReal.toReal_ofReal (hnn μ μ),
    ENNReal.toReal_ofReal (hnn ν ν)] at hmain

theorem riesz_pos_def_measures_real_of_noAtoms {m : ℕ} {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NoAtoms μ] [NoAtoms ν]
    (hμμ₁ : ∀ᵐ x ∂μ, Integrable (fun y => ‖x - y‖ ^ (-s)) μ)
    (hμμ₂ : Integrable (fun x => ∫ y, ‖x - y‖ ^ (-s) ∂μ) μ)
    (hνμ₁ : ∀ᵐ x ∂μ, Integrable (fun y => ‖x - y‖ ^ (-s)) ν)
    (hνμ₂ : Integrable (fun x => ∫ y, ‖x - y‖ ^ (-s) ∂ν) μ)
    (hνν₁ : ∀ᵐ x ∂ν, Integrable (fun y => ‖x - y‖ ^ (-s)) ν)
    (hνν₂ : Integrable (fun x => ∫ y, ‖x - y‖ ^ (-s) ∂ν) ν) :
    2 * (∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂ν ∂μ) ≤
      (∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂μ ∂μ) + (∫ x, ∫ y, ‖x - y‖ ^ (-s) ∂ν ∂ν) := by
  have : NullSingletonClass μ := nullSingletonClass_of_noAtoms μ
  have : NullSingletonClass ν := nullSingletonClass_of_noAtoms ν
  exact riesz_pos_def_measures_real hs μ ν hμμ₁ hμμ₂ hνμ₁ hνμ₂ hνν₁ hνν₂

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.RieszPosDef
