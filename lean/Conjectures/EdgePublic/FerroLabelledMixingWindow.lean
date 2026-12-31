import Mathlib
import Conjectures.EdgePublic.FerroLabelledMixingWindow.SixModesLikelihood

namespace FerroPermCmp

open Finset BigOperators MeasureTheory

section GaussianTVProfile

private noncomputable def stdNormalCDF (u : ℝ) : ℝ :=
  (∫ x in Set.Iic u, Real.exp (-x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)

private lemma stdNormalCDF_eq_gaussPDF (u : ℝ) :
    stdNormalCDF u = ∫ x in Set.Iic u, gaussPDF 1 0 x := by
  unfold stdNormalCDF gaussPDF
  have hfun : (fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(x - 0) ^ 2 / (2 * 1))) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2) := by
    funext x; simp only [mul_one, sub_zero]
  rw [hfun, integral_const_mul]
  ring

private lemma gaussPDF_Iic_eq_stdNormalCDF {σ : ℝ} (hσ : 0 < σ) (m a : ℝ) :
    ∫ y in Set.Iic a, gaussPDF (σ ^ 2) m y = stdNormalCDF ((a - m) / σ) := by
  rw [stdNormalCDF_eq_gaussPDF]
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ => (Set.Iic a).indicator (gaussPDF (σ ^ 2) m) y) m
  rw [← hshift]
  have hscale := Measure.integral_comp_mul_left
    (fun y : ℝ => (Set.Iic a).indicator (gaussPDF (σ ^ 2) m) (y + m)) σ
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hinv : |σ⁻¹| = σ⁻¹ := abs_of_pos (inv_pos.mpr hσ)
  rw [hinv, smul_eq_mul] at hscale
  have hrew : ∫ y : ℝ, (Set.Iic a).indicator (gaussPDF (σ ^ 2) m) (y + m) =
      σ * ∫ x : ℝ, (Set.Iic a).indicator (gaussPDF (σ ^ 2) m) (σ * x + m) := by
    have h1 := congr_arg (σ * ·) hscale
    rw [← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul] at h1
    exact h1.symm
  rw [hrew, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hiff : σ * x + m ≤ a ↔ x ≤ (a - m) / σ := by
    rw [le_div_iff₀ hσ]; constructor <;> intro h <;> linarith
  by_cases hx : x ≤ (a - m) / σ
  · have hx' : σ * x + m ∈ Set.Iic a := hiff.mpr hx
    have hx0 : x ∈ Set.Iic ((a - m) / σ) := hx
    simp only [Set.indicator_of_mem hx', Set.indicator_of_mem hx0]
    unfold gaussPDF
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq_eq : Real.sqrt (2 * Real.pi * σ ^ 2) = σ * Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]; ring
    have hexp_eq : -((σ * x + m - m) ^ 2) / (2 * σ ^ 2) = -((x - 0) ^ 2) / (2 * 1) := by
      field_simp; ring
    rw [hsq_eq, hexp_eq, mul_one]
    have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  · have hx' : σ * x + m ∉ Set.Iic a := fun h => hx (hiff.mp h)
    have hx0 : x ∉ Set.Iic ((a - m) / σ) := hx
    simp only [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx0, mul_zero]

private lemma stdNormalCDF_neg (u : ℝ) : stdNormalCDF (-u) = 1 - stdNormalCDF u := by
  rw [stdNormalCDF_eq_gaussPDF, stdNormalCDF_eq_gaussPDF]
  have hsplit := integral_add_compl (s := Set.Iic u) measurableSet_Iic (gaussPDF_integrable (by norm_num : (0 : ℝ) < 1) 0)
  rw [gaussPDF_integral_one (by norm_num : (0 : ℝ) < 1) 0] at hsplit
  have hcompl : ∫ x in (Set.Iic u)ᶜ, gaussPDF 1 0 x = ∫ x in Set.Iic (-u), gaussPDF 1 0 x := by
    rw [← integral_indicator measurableSet_Iic.compl, ← integral_indicator measurableSet_Iic]
    have hneg := Measure.integral_comp_mul_left (fun x : ℝ => (Set.Iic (-u)).indicator (gaussPDF 1 0) x) (-1)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    rw [← hneg]
    apply integral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ u := by
      rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    by_cases hlt : u < x
    · have h1 : x ∈ (Set.Iic u)ᶜ := by simp [hlt]
      have h2 : -x ∈ Set.Iic (-u) := by simp; linarith
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      unfold gaussPDF; congr 2; ring
    · have hle : x ≤ u := le_of_not_gt hlt
      have hlt' : x < u := lt_of_le_of_ne hle hx
      have h1 : x ∉ (Set.Iic u)ᶜ := by simp [hle]
      have h2 : -x ∉ Set.Iic (-u) := by simp; linarith
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  linarith

private noncomputable def hTV (z y : ℝ) : ℝ :=
  |Real.exp (z * y - 3 * z ^ 2) - 1|

private lemma hTV_nonneg (z y : ℝ) : 0 ≤ hTV z y := abs_nonneg _

private lemma hTV_le_exp_add_one (z y : ℝ) :
    hTV z y ≤ Real.exp (z * y - 3 * z ^ 2) + 1 := by
  unfold hTV
  exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one])

private lemma hTV_gauss_integrable {v : ℝ} (hv : 0 < v) (z m : ℝ) :
    Integrable (fun y : ℝ => hTV z y * gaussPDF v m y) volume := by
  have hdom : Integrable (fun y : ℝ =>
      Real.exp (-3 * z ^ 2) * (Real.exp (z * y) * gaussPDF v m y) + gaussPDF v m y) volume :=
    ((gaussPDF_exp_integrable hv z m).const_mul _).add (gaussPDF_integrable hv m)
  have hcont : Continuous (fun y : ℝ => hTV z y * gaussPDF v m y) := by
    unfold hTV gaussPDF; fun_prop
  refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have h1 := hTV_le_exp_add_one z y
  have h2 : Real.exp (z * y - 3 * z ^ 2) = Real.exp (-3 * z ^ 2) * Real.exp (z * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hg_nn : 0 ≤ gaussPDF v m y := gaussPDF_nonneg m y
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hTV_nonneg z y) hg_nn),
    abs_of_nonneg (by positivity)]
  rw [h2] at h1
  nlinarith

private lemma gauss_tv_integral_eq {z : ℝ} (hz : 0 < z) :
    (∫ y : ℝ, hTV z y * gaussPDF 6 0 y) / 2 = 2 * stdNormalCDF (Real.sqrt 6 * z / 2) - 1 := by
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr h6
  have hs6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt h6.le
  have hsplit := integral_add_compl (s := Set.Iic (3 * z)) measurableSet_Iic (hTV_gauss_integrable h6 z 0)
  have hexp_shift : ∀ y : ℝ, Real.exp (z * y - 3 * z ^ 2) * gaussPDF 6 0 y = gaussPDF 6 (6 * z) y := by
    intro y
    have h1 := gaussPDF_exp_eq h6 z 0 y
    have h2 : Real.exp (z * y - 3 * z ^ 2) = Real.exp (-3 * z ^ 2) * Real.exp (z * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, mul_assoc, h1, ← mul_assoc, ← Real.exp_add]
    have h0 : -3 * z ^ 2 + (z * 0 + z ^ 2 * 6 / 2) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
    congr 1; ring
  have hratio : 3 * z / Real.sqrt 6 = Real.sqrt 6 * z / 2 := by
    have hne : Real.sqrt 6 ≠ 0 := hs6_pos.ne'
    field_simp
    nlinarith [hs6_sq]
  have h6eq : ∀ m : ℝ, ∫ y in Set.Iic (3 * z), gaussPDF 6 m y = stdNormalCDF ((3 * z - m) / Real.sqrt 6) := by
    intro m
    conv_lhs => rw [← hs6_sq]
    exact gaussPDF_Iic_eq_stdNormalCDF hs6_pos m (3 * z)
  have hIic : ∫ y in Set.Iic (3 * z), hTV z y * gaussPDF 6 0 y =
      2 * stdNormalCDF (Real.sqrt 6 * z / 2) - 1 := by
    have heq : Set.EqOn (fun y : ℝ => hTV z y * gaussPDF 6 0 y)
        (fun y : ℝ => gaussPDF 6 0 y - gaussPDF 6 (6 * z) y) (Set.Iic (3 * z)) := by
      intro y hy
      have hle : z * y - 3 * z ^ 2 ≤ 0 := by nlinarith [Set.mem_Iic.mp hy]
      have hexp_le : Real.exp (z * y - 3 * z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr hle
      dsimp only
      unfold hTV
      rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, one_mul, hexp_shift]
    rw [setIntegral_congr_fun measurableSet_Iic heq,
      integral_sub (gaussPDF_integrable h6 0).integrableOn (gaussPDF_integrable h6 (6 * z)).integrableOn,
      h6eq 0, h6eq (6 * z)]
    have ha1 : (3 * z - 0) / Real.sqrt 6 = Real.sqrt 6 * z / 2 := by rw [sub_zero, hratio]
    have ha2 : (3 * z - 6 * z) / Real.sqrt 6 = -(Real.sqrt 6 * z / 2) := by
      rw [show (3 * z - 6 * z) / Real.sqrt 6 = -(3 * z / Real.sqrt 6) by ring, hratio]
    rw [ha1, ha2, stdNormalCDF_neg]
    ring
  have hCompl : ∫ y in (Set.Iic (3 * z))ᶜ, hTV z y * gaussPDF 6 0 y =
      2 * stdNormalCDF (Real.sqrt 6 * z / 2) - 1 := by
    have heq : Set.EqOn (fun y : ℝ => hTV z y * gaussPDF 6 0 y)
        (fun y : ℝ => gaussPDF 6 (6 * z) y - gaussPDF 6 0 y) (Set.Iic (3 * z))ᶜ := by
      intro y hy
      have hgt : 3 * z < y := lt_of_not_ge (by simpa using hy)
      have hge : 0 ≤ z * y - 3 * z ^ 2 := by nlinarith
      have hexp_ge : 1 ≤ Real.exp (z * y - 3 * z ^ 2) := Real.one_le_exp hge
      dsimp only
      unfold hTV
      rw [abs_of_nonneg (by linarith), sub_mul, one_mul, hexp_shift]
    rw [setIntegral_congr_fun measurableSet_Iic.compl heq,
      integral_sub (gaussPDF_integrable h6 (6 * z)).integrableOn (gaussPDF_integrable h6 0).integrableOn]
    have hc1 := integral_add_compl (s := Set.Iic (3 * z)) measurableSet_Iic (gaussPDF_integrable h6 (6 * z))
    have hc0 := integral_add_compl (s := Set.Iic (3 * z)) measurableSet_Iic (gaussPDF_integrable h6 0)
    rw [gaussPDF_integral_one h6 (6 * z), h6eq (6 * z)] at hc1
    rw [gaussPDF_integral_one h6 0, h6eq 0] at hc0
    have ha1 : (3 * z - 0) / Real.sqrt 6 = Real.sqrt 6 * z / 2 := by rw [sub_zero, hratio]
    have ha2 : (3 * z - 6 * z) / Real.sqrt 6 = -(Real.sqrt 6 * z / 2) := by
      rw [show (3 * z - 6 * z) / Real.sqrt 6 = -(3 * z / Real.sqrt 6) by ring, hratio]
    rw [ha2, stdNormalCDF_neg] at hc1
    rw [ha1] at hc0
    linarith
  rw [← hsplit, hIic, hCompl]
  ring

end GaussianTVProfile

section MollifiedTVLimit

private noncomputable def mollTV (z M δ x : ℝ) : ℝ :=
  ∫ y in Set.Icc (-M) M, hTV z y * gaussPDF (δ ^ 2) x y

private noncomputable def hatTV (z M u : ℝ) : ℂ :=
  ∫ y in Set.Icc (-M) M, (hTV z y : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))

private lemma hTV_bound_on_Icc {z M : ℝ} (hz : 0 < z) {y : ℝ} (hy : y ∈ Set.Icc (-M) M) :
    hTV z y ≤ Real.exp (z * M) + 1 := by
  refine (hTV_le_exp_add_one z y).trans ?_
  have h1 : Real.exp (z * y - 3 * z ^ 2) ≤ Real.exp (z * M) :=
    Real.exp_le_exp.mpr (by nlinarith [hy.2])
  linarith

private lemma hatTV_norm_le {z M : ℝ} (hz : 0 < z) (hM : 0 ≤ M) (u : ℝ) :
    ‖hatTV z M u‖ ≤ (2 * M) * (Real.exp (z * M) + 1) := by
  unfold hatTV
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ y ∈ Set.Icc (-M) M,
      ‖(hTV z y : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))‖ ≤ Real.exp (z * M) + 1 := by
    intro y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hTV_nonneg z y)]
    have hneg : -(((u * y : ℝ) : ℂ) * Complex.I) = (((-(u * y) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hneg, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hTV_bound_on_Icc hz hy
  have hfi : IntegrableOn (fun y : ℝ => ‖(hTV z y : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))‖)
      (Set.Icc (-M) M) volume := by
    have hcont : Continuous (fun y : ℝ => ‖(hTV z y : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))‖) := by
      unfold hTV; fun_prop
    exact hcont.continuousOn.integrableOn_Icc
  have hci : IntegrableOn (fun _ : ℝ => Real.exp (z * M) + 1) (Set.Icc (-M) M) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine (setIntegral_mono_on hfi hci measurableSet_Icc hle).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma hatTV_aestronglyMeasurable {z M : ℝ} (hz : 0 < z) :
    AEStronglyMeasurable (hatTV z M) volume := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-M) M)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hcont : Continuous (hatTV z M) := by
    apply continuous_of_dominated (bound := fun _ : ℝ => Real.exp (z * M) + 1)
    · intro u
      have hc : Continuous (fun y : ℝ => (hTV z y : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))) := by
        unfold hTV; fun_prop
      exact hc.aestronglyMeasurable
    · intro u
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hTV_nonneg z y)]
      have hneg : -(((u * y : ℝ) : ℂ) * Complex.I) = (((-(u * y) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hneg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hTV_bound_on_Icc hz hy
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun y =>
        (by fun_prop : Continuous fun u : ℝ =>
          (hTV z y : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I)))
  exact hcont.aestronglyMeasurable

private lemma fourier_mollTV_conv {z M v : ℝ} (hz : 0 < z) (hv : 0 < v) (m : ℝ) :
    ∫ y in Set.Icc (-M) M, hTV z y * gaussPDF v m y =
      (1 / (2 * Real.pi)) *
        (∫ u : ℝ, hatTV z M u *
          Complex.exp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (((m * u : ℝ) : ℂ) * Complex.I)).re := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-M) M)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let g : ℝ → ℝ → ℂ := fun y u =>
    (hTV z y : ℂ) *
      (Complex.exp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (((u * (m - y) : ℝ) : ℂ) * Complex.I))
  have hg_cont : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g hTV; fun_prop
  have hdom_int : Integrable (fun p : ℝ × ℝ => (Real.exp (z * M) + 1) * Real.exp (-(v / 2) * p.2 ^ 2)) (μ.prod volume) := by
    have h1 : Integrable (fun _ : ℝ => Real.exp (z * M) + 1) μ := integrable_const _
    have h2 : Integrable (fun u : ℝ => Real.exp (-(v / 2) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    exact h1.mul_prod h2
  have hg_int : Integrable (Function.uncurry g) (μ.prod volume) := by
    refine hdom_int.mono hg_cont.aestronglyMeasurable ?_
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod volume), p.1 ∈ Set.Icc (-M) M := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬ p.1 ∈ Set.Icc (-M) M} = (Set.Icc (-M) M)ᶜ ×ˢ Set.univ := by ext p; simp
      rw [hset, Measure.prod_prod]
      have hμc : μ (Set.Icc (-M) M)ᶜ = 0 := by simp [μ, Measure.restrict_apply measurableSet_Icc.compl]
      rw [hμc, zero_mul]
    filter_upwards [hae_prod] with p hp
    dsimp only [Function.uncurry, g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hTV_nonneg z p.1),
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have harg : -(v * p.2 ^ 2 / 2) = -(v / 2) * p.2 ^ 2 := by ring
    rw [harg]
    exact mul_le_mul_of_nonneg_right (hTV_bound_on_Icc hz hp) (Real.exp_pos _).le
  have hinner_eq : ∀ y : ℝ, hTV z y * gaussPDF v m y =
      (1 / (2 * Real.pi)) * (∫ u : ℝ, g y u).re := by
    intro y
    rw [gaussPDF_symm v m y, gaussPDF_eq_fourier hv y m]
    dsimp only [g]
    rw [integral_const_mul, Complex.re_ofReal_mul]
    ring
  have houter_int : Integrable (fun y : ℝ => ∫ u : ℝ, g y u) μ := hg_int.integral_prod_left
  have hLHS : ∫ y in Set.Icc (-M) M, hTV z y * gaussPDF v m y =
      (1 / (2 * Real.pi)) * (∫ y : ℝ, (∫ u : ℝ, g y u) ∂μ).re := by
    change ∫ y : ℝ, hTV z y * gaussPDF v m y ∂μ = _
    simp_rw [hinner_eq]
    rw [integral_const_mul]
    congr 1
    exact (Complex.reCLM.integral_comp_comm houter_int)
  rw [hLHS, integral_integral_swap hg_int]
  apply congrArg ((1 / (2 * Real.pi)) * ·)
  apply congrArg Complex.re
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  have hsplit : ∀ y : ℝ, g y u =
      ((hTV z y : ℂ) * Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I))) *
        (Complex.exp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (((m * u : ℝ) : ℂ) * Complex.I)) := by
    intro y
    dsimp only [g]
    have hexp : Complex.exp (((u * (m - y) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(((u * y : ℝ) : ℂ) * Complex.I)) * Complex.exp (((m * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hsplit]
  rw [integral_mul_const]
  change hatTV z M u * _ = _
  ring

private lemma mollTV_eq_fourier {z M δ : ℝ} (hz : 0 < z) (hδ : 0 < δ) (x : ℝ) :
    mollTV z M δ x =
      (1 / (2 * Real.pi)) *
        (∫ u : ℝ, hatTV z M u *
          Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)).re := by
  unfold mollTV
  rw [fourier_mollTV_conv hz (sq_pos_of_pos hδ) x]
  apply congrArg ((1 / (2 * Real.pi)) * ·)
  apply congrArg Complex.re
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by dsimp only; rw [mul_comm x u]

private lemma tendsto_U_mollTV {z M δ : ℝ} (hz : 0 < z) (hM : 0 ≤ M) (hδ : 0 < δ) :
    Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        (∑ σ : Equiv.Perm (Torus l), mollTV z M δ (F_modes l σ)) / (N.factorial : ℝ))
      Filter.atTop (nhds (∫ y in Set.Icc (-M) M, hTV z y * gaussPDF (6 + δ ^ 2) 0 y)) := by
  have hhat_meas := hatTV_aestronglyMeasurable (M := M) hz
  let bound : ℝ → ℝ := fun u => (2 * M * (Real.exp (z * M) + 1)) * Real.exp (-(δ ^ 2 / 2) * u ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)).const_mul _
  let F_seq : ℕ → ℝ → ℂ := fun l u =>
    hatTV z M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
      ((∑ σ : Equiv.Perm (Torus l), Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) /
        ((((l + 3) ^ 3).factorial : ℕ) : ℂ))
  let F_lim : ℝ → ℂ := fun u =>
    hatTV z M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (-((3 * u ^ 2 : ℝ) : ℂ))
  have hF_meas : ∀ l : ℕ, AEStronglyMeasurable (F_seq l) volume := fun l => by
    have h2 : Continuous (fun u : ℝ => Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))) := by fun_prop
    have h3 : Continuous (fun u : ℝ =>
        (∑ σ : Equiv.Perm (Torus l), Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) /
          ((((l + 3) ^ 3).factorial : ℕ) : ℂ)) := by fun_prop
    exact (hhat_meas.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  have hF_bd : ∀ l : ℕ, ∀ᵐ u : ℝ ∂volume, ‖F_seq l u‖ ≤ bound u := fun l =>
    Filter.Eventually.of_forall fun u => by
      dsimp only [F_seq, bound]
      rw [norm_mul, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hchar_bd : ‖(∑ σ : Equiv.Perm (Torus l), Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) /
            ((((l + 3) ^ 3).factorial : ℕ) : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast]
        have hNf_pos : (0 : ℝ) < ((((l + 3) ^ 3).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
        rw [div_le_one hNf_pos]
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∑ σ : Equiv.Perm (Torus l), ‖Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)‖ =
            ((((l + 3) ^ 3).factorial : ℕ) : ℝ) := by
          simp_rw [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          exact card_perm_torus_eq_fact l
        exact h1.le
      have harg : -(δ ^ 2 * u ^ 2 / 2) = -(δ ^ 2 / 2) * u ^ 2 := by ring
      rw [harg]
      have h1 := mul_le_mul_of_nonneg_right (hatTV_norm_le hz hM u) (Real.exp_pos (-(δ ^ 2 / 2) * u ^ 2)).le
      have h2 := mul_le_mul h1 hchar_bd (norm_nonneg _) (by positivity)
      exact h2.trans (le_of_eq (by ring))
  have hF_pt : ∀ᵐ u : ℝ ∂volume, Filter.Tendsto (fun l => F_seq l u) Filter.atTop (nhds (F_lim u)) :=
    Filter.Eventually.of_forall fun u => (tendsto_charfun_U u).const_mul _
  have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd hF_pt
  have hre_lim := (Complex.continuous_re.continuousAt.tendsto.comp hdct).const_mul (1 / (2 * Real.pi))
  have htarget : (1 / (2 * Real.pi)) * (∫ u : ℝ, F_lim u).re =
      ∫ y in Set.Icc (-M) M, hTV z y * gaussPDF (6 + δ ^ 2) 0 y := by
    rw [fourier_mollTV_conv hz (by positivity : 0 < 6 + δ ^ 2) 0]
    apply congrArg ((1 / (2 * Real.pi)) * ·)
    apply congrArg Complex.re
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp only [F_lim]
    rw [mul_assoc, ← Complex.exp_add]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    congr 2; push_cast; ring
  rw [htarget] at hre_lim
  refine hre_lim.congr fun l => ?_
  dsimp only [Function.comp_apply]
  have hterm_int : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Torus l))),
      Integrable (fun u : ℝ =>
        hatTV z M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) volume := by
    intro σ _
    have h2 : Continuous (fun u : ℝ => Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))) := by fun_prop
    have h3 : Continuous (fun u : ℝ => Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) := by fun_prop
    refine hbound_int.mono ((hhat_meas.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : -(δ ^ 2 * u ^ 2 / 2) = -(δ ^ 2 / 2) * u ^ 2 := by ring
    rw [harg]
    dsimp only [bound]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hatTV_norm_le hz hM u) (Real.exp_pos (-(δ ^ 2 / 2) * u ^ 2)).le
  have hF_split : (fun u : ℝ => F_seq l u) =
      fun u : ℝ => (1 / ((((l + 3) ^ 3).factorial : ℕ) : ℂ)) *
        ∑ σ : Equiv.Perm (Torus l),
          hatTV z M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I) := by
    funext u; dsimp only [F_seq]; rw [← Finset.mul_sum]; ring
  have hinv_c : (1 / ((((l + 3) ^ 3).factorial : ℕ) : ℂ)) =
      ((1 / ((((l + 3) ^ 3).factorial : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hF_split, integral_const_mul, hinv_c, Complex.re_ofReal_mul,
    integral_finset_sum_complex _ _ hterm_int, Complex.re_sum]
  have hsum_eq : ∑ σ : Equiv.Perm (Torus l), mollTV z M δ (F_modes l σ) =
      (1 / (2 * Real.pi)) * ∑ σ : Equiv.Perm (Torus l),
        (∫ u : ℝ, hatTV z M u * Complex.exp (-((δ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    exact mollTV_eq_fourier hz hδ (F_modes l σ)
  rw [hsum_eq]; ring

private lemma hTV_lip_on_Icc {z M : ℝ} (hz : 0 < z) {x y : ℝ}
    (hx : x ∈ Set.Icc (-M) M) (hy : y ∈ Set.Icc (-M) M) :
    |hTV z x - hTV z y| ≤ z * Real.exp (z * M) * |x - y| := by
  have h1 : |hTV z x - hTV z y| ≤ |Real.exp (z * x - 3 * z ^ 2) - Real.exp (z * y - 3 * z ^ 2)| := by
    unfold hTV
    have htri := abs_abs_sub_abs_le_abs_sub (Real.exp (z * x - 3 * z ^ 2) - 1) (Real.exp (z * y - 3 * z ^ 2) - 1)
    simpa [sub_sub_sub_cancel_right] using htri
  refine h1.trans ?_
  have hdiff : ∀ s ∈ Set.Icc (-M) M,
      HasDerivWithinAt (fun r : ℝ => Real.exp (z * r - 3 * z ^ 2))
        (z * Real.exp (z * s - 3 * z ^ 2)) (Set.Icc (-M) M) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ => z * r - 3 * z ^ 2) z s := by
      have h0 := ((hasDerivAt_id s).const_mul z).sub_const (3 * z ^ 2)
      rw [mul_one] at h0
      exact h0
    have hexp := hlin.exp
    have hmul : Real.exp (z * s - 3 * z ^ 2) * z = z * Real.exp (z * s - 3 * z ^ 2) := mul_comm _ _
    rw [hmul] at hexp
    exact hexp.hasDerivWithinAt
  have hbd : ∀ s ∈ Set.Icc (-M) M, ‖z * Real.exp (z * s - 3 * z ^ 2)‖ ≤ z * Real.exp (z * M) := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hz, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.2])) hz.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_Icc (-M) M) hy hx
  simpa only [Real.norm_eq_abs] using hmvt

private lemma gaussPDF_abs_sub_integral_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ y : ℝ, |y - x| * gaussPDF (δ ^ 2) x y ≤ 2 * Real.exp (1 / 2) * δ := by
  have hdom : Integrable (fun y : ℝ =>
      δ * ((Real.exp ((1 / δ) * y) * Real.exp (-x / δ)) * gaussPDF (δ ^ 2) x y +
           (Real.exp (-(1 / δ) * y) * Real.exp (x / δ)) * gaussPDF (δ ^ 2) x y)) volume := by
    have h1 : Integrable (fun y : ℝ => Real.exp (-x / δ) * (Real.exp ((1 / δ) * y) * gaussPDF (δ ^ 2) x y)) volume :=
      (gaussPDF_exp_integrable (sq_pos_of_pos hδ) (1 / δ) x).const_mul _
    have h2 : Integrable (fun y : ℝ => Real.exp (x / δ) * (Real.exp (-(1 / δ) * y) * gaussPDF (δ ^ 2) x y)) volume :=
      (gaussPDF_exp_integrable (sq_pos_of_pos hδ) (-(1 / δ)) x).const_mul _
    have h12 := (h1.add h2).const_mul δ
    refine h12.congr (Filter.Eventually.of_forall fun y => ?_); dsimp only [Pi.add_apply]; ring
  have hpt : ∀ y : ℝ, |y - x| * gaussPDF (δ ^ 2) x y ≤
      δ * ((Real.exp ((1 / δ) * y) * Real.exp (-x / δ)) * gaussPDF (δ ^ 2) x y +
           (Real.exp (-(1 / δ) * y) * Real.exp (x / δ)) * gaussPDF (δ ^ 2) x y) := by
    intro y
    have hle1 : |y - x| / δ ≤ Real.exp ((y - x) / δ) + Real.exp (-(y - x) / δ) := by
      rcases le_total 0 (y - x) with h | h
      · rw [abs_of_nonneg h]
        have := Real.add_one_le_exp ((y - x) / δ)
        linarith [Real.exp_pos (-(y - x) / δ)]
      · rw [abs_of_nonpos h]
        have := Real.add_one_le_exp (-(y - x) / δ)
        have hrew : -(y - x) / δ = (-(y - x)) / δ := rfl
        linarith [Real.exp_pos ((y - x) / δ)]
    have hle2 : |y - x| ≤ δ * (Real.exp ((y - x) / δ) + Real.exp (-(y - x) / δ)) := by
      have h1 := mul_le_mul_of_nonneg_left hle1 hδ.le
      have hδ_ne : δ ≠ 0 := hδ.ne'
      have hcancel : δ * (|y - x| / δ) = |y - x| := by field_simp
      linarith
    have he1 : Real.exp ((y - x) / δ) = Real.exp ((1 / δ) * y) * Real.exp (-x / δ) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(y - x) / δ) = Real.exp (-(1 / δ) * y) * Real.exp (x / δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1, he2] at hle2
    have hmul := mul_le_mul_of_nonneg_right hle2 (gaussPDF_nonneg (v := δ ^ 2) x y)
    refine hmul.trans (le_of_eq (by ring))
  have hint : Integrable (fun y : ℝ => |y - x| * gaussPDF (δ ^ 2) x y) volume := by
    have hcont : Continuous (fun y : ℝ => |y - x| * gaussPDF (δ ^ 2) x y) := by unfold gaussPDF; fun_prop
    refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    have hg_nn : 0 ≤ gaussPDF (δ ^ 2) x y := gaussPDF_nonneg x y
    have hL_nn : 0 ≤ |y - x| * gaussPDF (δ ^ 2) x y := mul_nonneg (abs_nonneg _) hg_nn
    have hR_nn : 0 ≤ δ * ((Real.exp ((1 / δ) * y) * Real.exp (-x / δ)) * gaussPDF (δ ^ 2) x y +
        (Real.exp (-(1 / δ) * y) * Real.exp (x / δ)) * gaussPDF (δ ^ 2) x y) :=
      mul_nonneg hδ.le (add_nonneg (mul_nonneg (by positivity) hg_nn) (mul_nonneg (by positivity) hg_nn))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL_nn, abs_of_nonneg hR_nn]
    exact hpt y
  have hle := integral_mono hint hdom hpt
  refine hle.trans (le_of_eq ?_)
  have h1 : ∫ y : ℝ, (Real.exp ((1 / δ) * y) * Real.exp (-x / δ)) * gaussPDF (δ ^ 2) x y = Real.exp (1 / 2) := by
    have hfun : (fun y : ℝ => (Real.exp ((1 / δ) * y) * Real.exp (-x / δ)) * gaussPDF (δ ^ 2) x y) =
        fun y : ℝ => Real.exp (-x / δ) * (Real.exp ((1 / δ) * y) * gaussPDF (δ ^ 2) x y) := by
      funext y; ring
    rw [hfun, integral_const_mul, gaussPDF_exp_integral (sq_pos_of_pos hδ) (1 / δ) x, ← Real.exp_add]
    congr 1; have hδ_ne : δ ≠ 0 := hδ.ne'; field_simp; ring
  have h2 : ∫ y : ℝ, (Real.exp (-(1 / δ) * y) * Real.exp (x / δ)) * gaussPDF (δ ^ 2) x y = Real.exp (1 / 2) := by
    have hfun : (fun y : ℝ => (Real.exp (-(1 / δ) * y) * Real.exp (x / δ)) * gaussPDF (δ ^ 2) x y) =
        fun y : ℝ => Real.exp (x / δ) * (Real.exp (-(1 / δ) * y) * gaussPDF (δ ^ 2) x y) := by
      funext y; ring
    rw [hfun, integral_const_mul, gaussPDF_exp_integral (sq_pos_of_pos hδ) (-(1 / δ)) x, ← Real.exp_add]
    congr 1; have hδ_ne : δ ≠ 0 := hδ.ne'; field_simp; ring
  have hi1 : Integrable (fun y : ℝ => (Real.exp ((1 / δ) * y) * Real.exp (-x / δ)) * gaussPDF (δ ^ 2) x y) volume := by
    have h := (gaussPDF_exp_integrable (sq_pos_of_pos hδ) (1 / δ) x).const_mul (Real.exp (-x / δ))
    exact h.congr (Filter.Eventually.of_forall fun y => by ring)
  have hi2 : Integrable (fun y : ℝ => (Real.exp (-(1 / δ) * y) * Real.exp (x / δ)) * gaussPDF (δ ^ 2) x y) volume := by
    have h := (gaussPDF_exp_integrable (sq_pos_of_pos hδ) (-(1 / δ)) x).const_mul (Real.exp (x / δ))
    exact h.congr (Filter.Eventually.of_forall fun y => by ring)
  rw [integral_const_mul, integral_add hi1 hi2, h1, h2]; ring

private lemma gaussPDF_compl_tail_le {M δ x : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hx : |x| ≤ M / 2) :
    ∫ y in (Set.Icc (-M) M)ᶜ, gaussPDF (δ ^ 2) x y ≤ Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) := by
  have hdom : Integrable (fun y : ℝ =>
      Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) * gaussPDF (2 * δ ^ 2) x y) volume :=
    (gaussPDF_integrable (by positivity : 0 < 2 * δ ^ 2) x).const_mul _
  have hpt : ∀ y ∈ (Set.Icc (-M) M)ᶜ,
      gaussPDF (δ ^ 2) x y ≤ Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) * gaussPDF (2 * δ ^ 2) x y := by
    intro y hy
    have hy_abs : M < |y| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
      rcases hy with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hdiff_ge : M / 2 ≤ |y - x| := by linarith [abs_sub_abs_le_abs_sub y x]
    have hsq_ge : M ^ 2 / 4 ≤ (y - x) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ M / 2) hdiff_ge 2
      rw [sq_abs] at h1; linarith [show (M / 2) ^ 2 = M ^ 2 / 4 by ring]
    have hexp_le : Real.exp (-(y - x) ^ 2 / (2 * δ ^ 2)) ≤
        Real.exp (-M ^ 2 / (16 * δ ^ 2)) * Real.exp (-(y - x) ^ 2 / (2 * (2 * δ ^ 2))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hrew1 : -(y - x) ^ 2 / (2 * δ ^ 2) = -(y - x) ^ 2 / (4 * δ ^ 2) + -(y - x) ^ 2 / (2 * (2 * δ ^ 2)) := by
        field_simp; ring
      rw [hrew1]
      have hdiv : M ^ 2 / (16 * δ ^ 2) ≤ (y - x) ^ 2 / (4 * δ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      rw [neg_div, neg_div, neg_div]; linarith
    have hsqrt_eq : 1 / Real.sqrt (2 * Real.pi * δ ^ 2) =
        Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi * (2 * δ ^ 2))) := by
      have h1 : 2 * Real.pi * (2 * δ ^ 2) = 2 * (2 * Real.pi * δ ^ 2) := by ring
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsp : Real.sqrt (2 * Real.pi * δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    unfold gaussPDF
    rw [hsqrt_eq]
    have hmul := mul_le_mul_of_nonneg_left hexp_le
      (by positivity : 0 ≤ Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi * (2 * δ ^ 2))))
    refine hmul.trans (le_of_eq (by ring))
  have h1 := setIntegral_mono_on (gaussPDF_integrable (sq_pos_of_pos hδ) x).integrableOn
    hdom.integrableOn measurableSet_Icc.compl hpt
  have h2 := setIntegral_le_integral (s := (Set.Icc (-M) M)ᶜ) hdom (Filter.Eventually.of_forall fun y =>
    mul_nonneg (by positivity) (gaussPDF_nonneg x y))
  refine (h1.trans h2).trans (le_of_eq ?_)
  rw [integral_const_mul, gaussPDF_integral_one (by positivity : 0 < 2 * δ ^ 2) x, mul_one]

private lemma abs_hTV_sub_mollTV_le {z M δ : ℝ} (hz : 0 < z) (hM : 0 < M) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) :
    |hTV z x - mollTV z M δ x| ≤
      (z * Real.exp (z * M) * (2 * Real.exp (1 / 2) * δ) +
        (Real.exp (z * M) + 1) * Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2))) +
      Real.exp (-M / 2) *
        ((1 + Real.exp (z ^ 2 / 2)) * (Real.exp ((z + 1) * x) + Real.exp ((z - 1) * x)) +
          2 * (Real.exp x + Real.exp (-x))) := by
  by_cases hx : |x| ≤ M / 2
  · have hx_mem : x ∈ Set.Icc (-M) M := by
      have habs := abs_le.mp hx
      exact ⟨by linarith, by linarith⟩
    have h1 : hTV z x - mollTV z M δ x =
        (∫ y in Set.Icc (-M) M, (hTV z x - hTV z y) * gaussPDF (δ ^ 2) x y) +
        hTV z x * (∫ y in (Set.Icc (-M) M)ᶜ, gaussPDF (δ ^ 2) x y) := by
      have htot' := integral_add_compl (s := Set.Icc (-M) M) measurableSet_Icc
        (gaussPDF_integrable (sq_pos_of_pos hδ) x)
      rw [gaussPDF_integral_one (sq_pos_of_pos hδ) x] at htot'
      have hi1 : IntegrableOn (fun y : ℝ => hTV z x * gaussPDF (δ ^ 2) x y) (Set.Icc (-M) M) volume :=
        ((gaussPDF_integrable (sq_pos_of_pos hδ) x).const_mul _).integrableOn
      have hi2 : IntegrableOn (fun y : ℝ => hTV z y * gaussPDF (δ ^ 2) x y) (Set.Icc (-M) M) volume :=
        (hTV_gauss_integrable (sq_pos_of_pos hδ) z x).integrableOn
      have hsub : ∫ y in Set.Icc (-M) M, (hTV z x - hTV z y) * gaussPDF (δ ^ 2) x y =
          hTV z x * (∫ y in Set.Icc (-M) M, gaussPDF (δ ^ 2) x y) - mollTV z M δ x := by
        have hfun : (fun y : ℝ => (hTV z x - hTV z y) * gaussPDF (δ ^ 2) x y) =
            fun y : ℝ => hTV z x * gaussPDF (δ ^ 2) x y - hTV z y * gaussPDF (δ ^ 2) x y := by
          funext y; ring
        rw [hfun, integral_sub hi1 hi2, integral_const_mul]; rfl
      rw [hsub]
      linarith [show hTV z x * (∫ y in Set.Icc (-M) M, gaussPDF (δ ^ 2) x y) +
          hTV z x * (∫ y in (Set.Icc (-M) M)ᶜ, gaussPDF (δ ^ 2) x y) = hTV z x by
        rw [← mul_add, htot', mul_one]]
    have hA : |∫ y in Set.Icc (-M) M, (hTV z x - hTV z y) * gaussPDF (δ ^ 2) x y| ≤
        z * Real.exp (z * M) * (2 * Real.exp (1 / 2) * δ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : Integrable (fun y : ℝ => z * Real.exp (z * M) * (|y - x| * gaussPDF (δ ^ 2) x y)) volume := by
        have h0 : Integrable (fun y : ℝ =>
            δ * ((Real.exp ((1 / δ) * y) * Real.exp (-x / δ)) * gaussPDF (δ ^ 2) x y +
                 (Real.exp (-(1 / δ) * y) * Real.exp (x / δ)) * gaussPDF (δ ^ 2) x y)) volume := by
          have ha := (gaussPDF_exp_integrable (sq_pos_of_pos hδ) (1 / δ) x).const_mul (Real.exp (-x / δ))
          have hb := (gaussPDF_exp_integrable (sq_pos_of_pos hδ) (-(1 / δ)) x).const_mul (Real.exp (x / δ))
          exact ((ha.add hb).const_mul δ).congr (Filter.Eventually.of_forall fun y => by dsimp only [Pi.add_apply]; ring)
        have hcont : Continuous (fun y : ℝ => |y - x| * gaussPDF (δ ^ 2) x y) := by unfold gaussPDF; fun_prop
        have hi : Integrable (fun y : ℝ => |y - x| * gaussPDF (δ ^ 2) x y) volume := by
          refine h0.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
          have hg_nn : 0 ≤ gaussPDF (δ ^ 2) x y := gaussPDF_nonneg x y
          have hL_nn : 0 ≤ |y - x| * gaussPDF (δ ^ 2) x y := mul_nonneg (abs_nonneg _) hg_nn
          have hR_nn : 0 ≤ δ * ((Real.exp ((1 / δ) * y) * Real.exp (-x / δ)) * gaussPDF (δ ^ 2) x y +
              (Real.exp (-(1 / δ) * y) * Real.exp (x / δ)) * gaussPDF (δ ^ 2) x y) :=
            mul_nonneg hδ.le (add_nonneg (mul_nonneg (by positivity) hg_nn) (mul_nonneg (by positivity) hg_nn))
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL_nn, abs_of_nonneg hR_nn]
          have hle1 : |y - x| / δ ≤ Real.exp ((y - x) / δ) + Real.exp (-(y - x) / δ) := by
            rcases le_total 0 (y - x) with h | h
            · rw [abs_of_nonneg h]; linarith [Real.add_one_le_exp ((y - x) / δ), Real.exp_pos (-(y - x) / δ)]
            · rw [abs_of_nonpos h]; linarith [Real.add_one_le_exp (-(y - x) / δ), Real.exp_pos ((y - x) / δ)]
          have hle2 : |y - x| ≤ δ * (Real.exp ((y - x) / δ) + Real.exp (-(y - x) / δ)) := by
            have h1 := mul_le_mul_of_nonneg_left hle1 hδ.le
            have hδ_ne : δ ≠ 0 := hδ.ne'
            have hcancel : δ * (|y - x| / δ) = |y - x| := by field_simp
            linarith
          have he1 : Real.exp ((y - x) / δ) = Real.exp ((1 / δ) * y) * Real.exp (-x / δ) := by
            rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (-(y - x) / δ) = Real.exp (-(1 / δ) * y) * Real.exp (x / δ) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he1, he2] at hle2
          exact (mul_le_mul_of_nonneg_right hle2 hg_nn).trans (le_of_eq (by ring))
        exact hi.const_mul _
      have hfi : IntegrableOn (fun y : ℝ => ‖(hTV z x - hTV z y) * gaussPDF (δ ^ 2) x y‖) (Set.Icc (-M) M) volume := by
        have hcont : Continuous (fun y : ℝ => ‖(hTV z x - hTV z y) * gaussPDF (δ ^ 2) x y‖) := by
          unfold hTV gaussPDF; fun_prop
        exact hcont.continuousOn.integrableOn_Icc
      have hpt : ∀ y ∈ Set.Icc (-M) M,
          ‖(hTV z x - hTV z y) * gaussPDF (δ ^ 2) x y‖ ≤
            z * Real.exp (z * M) * (|y - x| * gaussPDF (δ ^ 2) x y) := by
        intro y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussPDF_nonneg x y)]
        have hlip := hTV_lip_on_Icc hz hx_mem hy
        rw [abs_sub_comm x y] at hlip
        exact (mul_le_mul_of_nonneg_right hlip (gaussPDF_nonneg x y)).trans (le_of_eq (by ring))
      have hs1 := setIntegral_mono_on hfi hdom.integrableOn measurableSet_Icc hpt
      have hs2 := setIntegral_le_integral (s := Set.Icc (-M) M) hdom
        (Filter.Eventually.of_forall fun y => mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (gaussPDF_nonneg x y)))
      refine (hs1.trans hs2).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (gaussPDF_abs_sub_integral_le hδ x) (by positivity)
    have hB : |hTV z x * (∫ y in (Set.Icc (-M) M)ᶜ, gaussPDF (δ ^ 2) x y)| ≤
        (Real.exp (z * M) + 1) * Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) := by
      have hint_nn : 0 ≤ ∫ y in (Set.Icc (-M) M)ᶜ, gaussPDF (δ ^ 2) x y :=
        setIntegral_nonneg measurableSet_Icc.compl fun y _ => gaussPDF_nonneg x y
      rw [abs_mul, abs_of_nonneg (hTV_nonneg z x), abs_of_nonneg hint_nn]
      have hmul := mul_le_mul (hTV_bound_on_Icc hz hx_mem) (gaussPDF_compl_tail_le hM hδ hx) hint_nn (by positivity)
      exact hmul.trans (le_of_eq (by ring))
    rw [h1]
    have htri := abs_add_le
      (∫ y in Set.Icc (-M) M, (hTV z x - hTV z y) * gaussPDF (δ ^ 2) x y)
      (hTV z x * ∫ y in (Set.Icc (-M) M)ᶜ, gaussPDF (δ ^ 2) x y)
    have hnn3 : 0 ≤ Real.exp (-M / 2) *
        ((1 + Real.exp (z ^ 2 / 2)) * (Real.exp ((z + 1) * x) + Real.exp ((z - 1) * x)) +
          2 * (Real.exp x + Real.exp (-x))) := by positivity
    linarith [htri, hA, hB, hnn3]
  · push Not at hx
    have h1 : 1 ≤ Real.exp (-M / 2) * (Real.exp x + Real.exp (-x)) := by
      have ha : 1 ≤ Real.exp (|x| - M / 2) := Real.one_le_exp (by linarith)
      rw [show |x| - M / 2 = -M / 2 + |x| by ring, Real.exp_add] at ha
      have hb : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-x)]
        · rw [abs_of_nonpos h]; linarith [Real.exp_pos x]
      exact ha.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    have hh_le : hTV z x ≤ Real.exp (z * x) + 1 := by
      refine (hTV_le_exp_add_one z x).trans ?_
      linarith [Real.exp_le_exp.mpr (show z * x - 3 * z ^ 2 ≤ z * x by nlinarith)]
    have hm_nn : 0 ≤ mollTV z M δ x :=
      setIntegral_nonneg measurableSet_Icc fun y _ => mul_nonneg (hTV_nonneg z y) (gaussPDF_nonneg x y)
    have hm_le : mollTV z M δ x ≤ Real.exp (z ^ 2 / 2) * Real.exp (z * x) + 1 := by
      unfold mollTV
      have hdom : Integrable (fun y : ℝ => Real.exp (z * y) * gaussPDF (δ ^ 2) x y + gaussPDF (δ ^ 2) x y) volume :=
        (gaussPDF_exp_integrable (sq_pos_of_pos hδ) z x).add (gaussPDF_integrable (sq_pos_of_pos hδ) x)
      have hpt : ∀ y ∈ Set.Icc (-M) M,
          hTV z y * gaussPDF (δ ^ 2) x y ≤ Real.exp (z * y) * gaussPDF (δ ^ 2) x y + gaussPDF (δ ^ 2) x y := by
        intro y _
        have hle := hTV_le_exp_add_one z y
        have he : Real.exp (z * y - 3 * z ^ 2) ≤ Real.exp (z * y) :=
          Real.exp_le_exp.mpr (by nlinarith)
        nlinarith [gaussPDF_nonneg (v := δ ^ 2) x y]
      have hs1 := setIntegral_mono_on (hTV_gauss_integrable (sq_pos_of_pos hδ) z x).integrableOn
        hdom.integrableOn measurableSet_Icc hpt
      have hs2 := setIntegral_le_integral (s := Set.Icc (-M) M) hdom
        (Filter.Eventually.of_forall fun y => by
          exact add_nonneg (mul_nonneg (Real.exp_pos _).le (gaussPDF_nonneg x y)) (gaussPDF_nonneg x y))
      refine (hs1.trans hs2).trans ?_
      rw [integral_add (gaussPDF_exp_integrable (sq_pos_of_pos hδ) z x) (gaussPDF_integrable (sq_pos_of_pos hδ) x),
        gaussPDF_exp_integral (sq_pos_of_pos hδ) z x, gaussPDF_integral_one (sq_pos_of_pos hδ) x]
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      have hexp : Real.exp (z * x + z ^ 2 * δ ^ 2 / 2) ≤ Real.exp (z ^ 2 / 2) * Real.exp (z * x) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hdiff_le : |hTV z x - mollTV z M δ x| ≤ (1 + Real.exp (z ^ 2 / 2)) * Real.exp (z * x) + 2 := by
      have htri := abs_sub (hTV z x) (mollTV z M δ x)
      rw [abs_of_nonneg (hTV_nonneg z x), abs_of_nonneg hm_nn] at htri
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 + Real.exp (z ^ 2 / 2)) * Real.exp (z * x) + 2 by positivity)
    rw [mul_one] at hmul
    have hexp_id : ((1 + Real.exp (z ^ 2 / 2)) * Real.exp (z * x) + 2) *
          (Real.exp (-M / 2) * (Real.exp x + Real.exp (-x))) =
        Real.exp (-M / 2) *
          ((1 + Real.exp (z ^ 2 / 2)) * (Real.exp ((z + 1) * x) + Real.exp ((z - 1) * x)) +
            2 * (Real.exp x + Real.exp (-x))) := by
      have ha : Real.exp (z * x) * Real.exp x = Real.exp ((z + 1) * x) := by rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (z * x) * Real.exp (-x) = Real.exp ((z - 1) * x) := by rw [← Real.exp_add]; congr 1; ring
      calc ((1 + Real.exp (z ^ 2 / 2)) * Real.exp (z * x) + 2) * (Real.exp (-M / 2) * (Real.exp x + Real.exp (-x)))
          = Real.exp (-M / 2) * ((1 + Real.exp (z ^ 2 / 2)) * (Real.exp (z * x) * Real.exp x + Real.exp (z * x) * Real.exp (-x)) +
              2 * (Real.exp x + Real.exp (-x))) := by ring
        _ = _ := by rw [ha, hb]
    have hnn1 : 0 ≤ z * Real.exp (z * M) * (2 * Real.exp (1 / 2) * δ) +
        (Real.exp (z * M) + 1) * Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) := by positivity
    linarith [hdiff_le.trans hmul, hexp_id, hnn1]

private lemma tendsto_U_hTV {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        (∑ σ : Equiv.Perm (Torus l), hTV z (F_modes l σ)) / (N.factorial : ℝ))
      Filter.atTop (nhds (∫ y : ℝ, hTV z y * gaussPDF 6 0 y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hmono : Monotone (fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hunion : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hM_int_lim : Filter.Tendsto
      (fun n : ℕ => ∫ y in Set.Icc (-(n : ℝ)) (n : ℝ), hTV z y * gaussPDF 6 0 y)
      Filter.atTop (nhds (∫ y : ℝ, hTV z y * gaussPDF 6 0 y)) := by
    have h1 := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hmono
      (by rw [hunion]; exact (hTV_gauss_integrable h6 z 0).integrableOn)
    rwa [hunion, setIntegral_univ] at h1
  let Cz : ℝ := (1 + Real.exp (z ^ 2 / 2)) * (Real.exp (288 * (z + 1) ^ 2) + Real.exp (288 * (z - 1) ^ 2)) +
      2 * (Real.exp (288 * (1 : ℝ) ^ 2) + Real.exp (288 * (-1 : ℝ) ^ 2))
  have hM_tail_lim : Filter.Tendsto (fun n : ℕ => Cz * Real.exp (-(n : ℝ) / 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => -(n : ℝ) / 2) Filter.atTop Filter.atBot := by
      have hhalf : Filter.Tendsto (fun n : ℕ => (n : ℝ) / 2) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      exact (Filter.tendsto_neg_atTop_atBot.comp hhalf).congr fun n => by simp only [Function.comp_apply, neg_div]
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul Cz
  have hM_ev1 := (Metric.tendsto_atTop.mp hM_int_lim) (ε / 6) (by positivity)
  have hM_ev2 := Filter.eventually_atTop.mp (hM_tail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6)))
  obtain ⟨N1, hN1⟩ := hM_ev1
  obtain ⟨N2, hN2⟩ := hM_ev2
  let M_nat : ℕ := max (max N1 N2) 1
  let M : ℝ := (M_nat : ℝ)
  have hM_pos : 0 < M := by
    have : 1 ≤ M_nat := le_max_right _ _
    dsimp only [M]
    exact_mod_cast (by omega : 0 < M_nat)
  have hM_int_bd : |(∫ y in Set.Icc (-M) M, hTV z y * gaussPDF 6 0 y) - ∫ y : ℝ, hTV z y * gaussPDF 6 0 y| < ε / 6 := by
    have h := hN1 M_nat (le_trans (le_max_left _ _) (le_max_left _ _))
    simpa only [Real.dist_eq, M] using h
  have hM_tail_bd : Cz * Real.exp (-M / 2) < ε / 6 :=
    hN2 M_nat (le_trans (le_max_right _ _) (le_max_left _ _))
  have hδ_int_lim : Filter.Tendsto
      (fun k : ℕ => ∫ y in Set.Icc (-M) M, hTV z y * gaussPDF (6 + (1 / ((k : ℝ) + 1)) ^ 2) 0 y)
      Filter.atTop (nhds (∫ y in Set.Icc (-M) M, hTV z y * gaussPDF 6 0 y)) := by
    let μ : Measure ℝ := volume.restrict (Set.Icc (-M) M)
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
    refine tendsto_integral_of_dominated_convergence
      (bound := fun _ : ℝ => (Real.exp (z * M) + 1) * (1 / Real.sqrt (2 * Real.pi * 6))) ?_ (integrable_const _) ?_ ?_
    · intro k
      have hc : Continuous (fun y : ℝ => hTV z y * gaussPDF (6 + (1 / ((k : ℝ) + 1)) ^ 2) 0 y) := by
        unfold hTV gaussPDF; fun_prop
      exact hc.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hTV_nonneg z y) (gaussPDF_nonneg 0 y))]
      have hg_le : gaussPDF (6 + (1 / ((k : ℝ) + 1)) ^ 2) 0 y ≤ 1 / Real.sqrt (2 * Real.pi * 6) := by
        unfold gaussPDF
        have hexp : Real.exp (-(y - 0) ^ 2 / (2 * (6 + (1 / ((k : ℝ) + 1)) ^ 2))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have hsqrt : Real.sqrt (2 * Real.pi * 6) ≤ Real.sqrt (2 * Real.pi * (6 + (1 / ((k : ℝ) + 1)) ^ 2)) :=
          Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, sq_nonneg (1 / ((k : ℝ) + 1))])
        have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqrt
        have hmul := mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity)
        rwa [mul_one] at hmul
      exact mul_le_mul (hTV_bound_on_Icc hz hy) hg_le (gaussPDF_nonneg 0 y) (by positivity)
    · refine Filter.Eventually.of_forall fun y => ?_
      have hv_lim : Filter.Tendsto (fun k : ℕ => 6 + (1 / ((k : ℝ) + 1)) ^ 2) Filter.atTop (nhds 6) := by
        have h1 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := (h1.mul h1).const_add 6
        rw [mul_zero, add_zero] at h2
        exact h2.congr fun k => by ring
      have hcont : ContinuousAt (fun v : ℝ => hTV z y * gaussPDF v 0 y) 6 := by
        unfold gaussPDF
        have h6ne : (6 : ℝ) ≠ 0 := by norm_num
        have h2pi6 : 2 * Real.pi * 6 ≠ 0 := by positivity
        fun_prop (disch := positivity)
      exact hcont.tendsto.comp hv_lim
  have hδ_lip_lim : Filter.Tendsto
      (fun k : ℕ => z * Real.exp (z * M) * (2 * Real.exp (1 / 2) * (1 / ((k : ℝ) + 1)))) Filter.atTop (nhds 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (z * Real.exp (z * M) * (2 * Real.exp (1 / 2)))
    rw [mul_zero] at h1
    exact h1.congr fun k => by ring
  have hδ_tail_lim : Filter.Tendsto
      (fun k : ℕ => (Real.exp (z * M) + 1) * Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * (1 / ((k : ℝ) + 1)) ^ 2)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => -M ^ 2 / (16 * (1 / ((k : ℝ) + 1)) ^ 2)) Filter.atTop Filter.atBot := by
      have hpos : Filter.Tendsto (fun k : ℕ => M ^ 2 / 16 * ((k : ℝ) + 1) ^ 2) Filter.atTop Filter.atTop := by
        have hsq : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2) Filter.atTop Filter.atTop :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact hsq.const_mul_atTop (by positivity)
      refine (Filter.tendsto_neg_atTop_atBot.comp hpos).congr fun k => ?_
      simp only [Function.comp_apply]
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul ((Real.exp (z * M) + 1) * Real.sqrt 2)
  have hK_ev := (hδ_int_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 6))).and
    ((hδ_lip_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).and
     (hδ_tail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))))
  obtain ⟨k0, hk_int, hk_lip, hk_tail⟩ := hK_ev.exists
  let δ : ℝ := 1 / ((k0 : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; exact div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (k0 : ℝ) from Nat.cast_nonneg k0]) (by positivity)
  have hmoll_lim := tendsto_U_mollTV hz hM_pos.le hδ_pos
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp hmoll_lim (ε / 6) (by positivity)
  refine ⟨L, fun l hl => ?_⟩
  let N : ℕ := (l + 3) ^ 3
  have hNf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hcard : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (N.factorial : ℝ) := card_perm_torus_eq_fact l
  have hL_bd : |(∑ σ : Equiv.Perm (Torus l), mollTV z M δ (F_modes l σ)) / (N.factorial : ℝ) -
      ∫ y in Set.Icc (-M) M, hTV z y * gaussPDF (6 + δ ^ 2) 0 y| < ε / 6 := by
    simpa only [Real.dist_eq] using hL l hl
  have hdiff_U : |(∑ σ : Equiv.Perm (Torus l), hTV z (F_modes l σ)) / (N.factorial : ℝ) -
        (∑ σ : Equiv.Perm (Torus l), mollTV z M δ (F_modes l σ)) / (N.factorial : ℝ)| ≤
      (z * Real.exp (z * M) * (2 * Real.exp (1 / 2) * δ) +
        (Real.exp (z * M) + 1) * Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2))) +
      Cz * Real.exp (-M / 2) := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNf_pos]
    refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNf_pos.le).trans ?_
    have hs := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
      abs_hTV_sub_mollTV_le hz hM_pos hδ_pos hδ_le1 (F_modes l σ)
    have hdiv := div_le_div_of_nonneg_right hs hNf_pos.le
    refine hdiv.trans ?_
    have hconst_avg : (∑ _σ : Equiv.Perm (Torus l),
          (z * Real.exp (z * M) * (2 * Real.exp (1 / 2) * δ) +
            (Real.exp (z * M) + 1) * Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)))) / (N.factorial : ℝ) =
        z * Real.exp (z * M) * (2 * Real.exp (1 / 2) * δ) +
          (Real.exp (z * M) + 1) * Real.sqrt 2 * Real.exp (-M ^ 2 / (16 * δ ^ 2)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_div_cancel_left₀ _ hNf_pos.ne']
    have htail_avg : (∑ σ : Equiv.Perm (Torus l),
          Real.exp (-M / 2) *
            ((1 + Real.exp (z ^ 2 / 2)) * (Real.exp ((z + 1) * F_modes l σ) + Real.exp ((z - 1) * F_modes l σ)) +
              2 * (Real.exp (F_modes l σ) + Real.exp (-F_modes l σ)))) / (N.factorial : ℝ) ≤
        Cz * Real.exp (-M / 2) := by
      have h1 := U_exp_F_modes_le l (z + 1)
      have h2 := U_exp_F_modes_le l (z - 1)
      have h3 := U_exp_F_modes_le l 1
      have h4 := U_exp_F_modes_le l (-1)
      have h3' : (∑ σ : Equiv.Perm (Torus l), Real.exp (F_modes l σ)) / (N.factorial : ℝ) ≤ Real.exp (288 * (1 : ℝ) ^ 2) := by
        simpa [one_mul] using h3
      have h4' : (∑ σ : Equiv.Perm (Torus l), Real.exp (-F_modes l σ)) / (N.factorial : ℝ) ≤ Real.exp (288 * (-1 : ℝ) ^ 2) := by
        simpa [neg_one_mul] using h4
      have hrew : (∑ σ : Equiv.Perm (Torus l),
            Real.exp (-M / 2) *
              ((1 + Real.exp (z ^ 2 / 2)) * (Real.exp ((z + 1) * F_modes l σ) + Real.exp ((z - 1) * F_modes l σ)) +
                2 * (Real.exp (F_modes l σ) + Real.exp (-F_modes l σ)))) / (N.factorial : ℝ) =
          Real.exp (-M / 2) *
            ((1 + Real.exp (z ^ 2 / 2)) *
              ((∑ σ : Equiv.Perm (Torus l), Real.exp ((z + 1) * F_modes l σ)) / (N.factorial : ℝ) +
               (∑ σ : Equiv.Perm (Torus l), Real.exp ((z - 1) * F_modes l σ)) / (N.factorial : ℝ)) +
             2 * ((∑ σ : Equiv.Perm (Torus l), Real.exp (F_modes l σ)) / (N.factorial : ℝ) +
                  (∑ σ : Equiv.Perm (Torus l), Real.exp (-F_modes l σ)) / (N.factorial : ℝ))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [mul_div_assoc, add_div, mul_div_assoc, mul_div_assoc, Finset.sum_add_distrib, add_div,
          Finset.sum_add_distrib, add_div]
      rw [hrew]
      dsimp only [Cz]
      have ha : (1 + Real.exp (z ^ 2 / 2)) *
            ((∑ σ : Equiv.Perm (Torus l), Real.exp ((z + 1) * F_modes l σ)) / (N.factorial : ℝ) +
             (∑ σ : Equiv.Perm (Torus l), Real.exp ((z - 1) * F_modes l σ)) / (N.factorial : ℝ)) ≤
          (1 + Real.exp (z ^ 2 / 2)) * (Real.exp (288 * (z + 1) ^ 2) + Real.exp (288 * (z - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      have hb : 2 * ((∑ σ : Equiv.Perm (Torus l), Real.exp (F_modes l σ)) / (N.factorial : ℝ) +
            (∑ σ : Equiv.Perm (Torus l), Real.exp (-F_modes l σ)) / (N.factorial : ℝ)) ≤
          2 * (Real.exp (288 * (1 : ℝ) ^ 2) + Real.exp (288 * (-1 : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h3' h4') (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left (add_le_add ha hb) (Real.exp_pos (-M / 2)).le
      linarith
    rw [Finset.sum_add_distrib, add_div, hconst_avg]
    linarith
  have hk_int' : |(∫ y in Set.Icc (-M) M, hTV z y * gaussPDF (6 + δ ^ 2) 0 y) -
      ∫ y in Set.Icc (-M) M, hTV z y * gaussPDF 6 0 y| < ε / 6 := by
    simpa only [Metric.mem_ball, Real.dist_eq, δ] using hk_int
  rw [Real.dist_eq]
  have htri1 := abs_sub_le
    ((∑ σ : Equiv.Perm (Torus l), hTV z (F_modes l σ)) / (N.factorial : ℝ))
    ((∑ σ : Equiv.Perm (Torus l), mollTV z M δ (F_modes l σ)) / (N.factorial : ℝ))
    (∫ y : ℝ, hTV z y * gaussPDF 6 0 y)
  have htri2 := abs_sub_le
    ((∑ σ : Equiv.Perm (Torus l), mollTV z M δ (F_modes l σ)) / (N.factorial : ℝ))
    (∫ y in Set.Icc (-M) M, hTV z y * gaussPDF (6 + δ ^ 2) 0 y)
    (∫ y : ℝ, hTV z y * gaussPDF 6 0 y)
  have htri3 := abs_sub_le
    (∫ y in Set.Icc (-M) M, hTV z y * gaussPDF (6 + δ ^ 2) 0 y)
    (∫ y in Set.Icc (-M) M, hTV z y * gaussPDF 6 0 y)
    (∫ y : ℝ, hTV z y * gaussPDF 6 0 y)
  linarith [htri1, htri2, htri3, hdiff_U, hL_bd, hk_int', hM_int_bd, hM_tail_bd, hk_lip, hk_tail]

end MollifiedTVLimit

section MixingWindowCore

private lemma ferro_l2_window_core (a : ℝ) :
    let z : ℝ := Real.exp (-a)
    Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        (∑ σ : Equiv.Perm (Torus l),
          ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 - 1) ^ 2) / (N.factorial : ℝ))
      Filter.atTop (nhds (Real.exp (6 * z ^ 2) - 1)) := by
  intro z
  rw [Metric.tendsto_atTop]
  intro ε hε
  let E : ℝ := Real.exp (6 * z ^ 2)
  have hE_pos : 0 < E := Real.exp_pos _
  let η : ℝ := min (E / 2) (ε / 8)
  have hη_pos : 0 < η := lt_min (half_pos hE_pos) (by positivity)
  have hη_E : η ≤ E / 2 := min_le_left _ _
  have hη_ε : η ≤ ε / 8 := min_le_right _ _
  have hD2_up := perm_D_sq_avg_limsup_le a (show 0 < ε / 2 by positivity)
  have hcross := pi_exp_F_modes_lower a hη_pos
  have hG2_up := U_exp_2zF_upper a hη_pos
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hD2_up.and (hcross.and hG2_up))
  refine ⟨L, fun l hl => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hL l hl
  let N : ℕ := (l + 3) ^ 3
  let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
  let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
  have hNf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hcard : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (N.factorial : ℝ) := card_perm_torus_eq_fact l
  have hsym : ∀ σ : Equiv.Perm (Torus l),
      (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 =
        (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ := by
    intro σ
    have hs := heatOp_isSymmetric l (permAct l) t (deltaVec σ) (deltaVec (1 : Equiv.Perm (Torus l)))
    have hL_in : inner ℝ (heatOp l (permAct l) t (deltaVec σ)) (deltaVec (1 : Equiv.Perm (Torus l))) =
        (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 := by
      rw [inner_eq_sum, Finset.sum_eq_single (1 : Equiv.Perm (Torus l))]
      · simp [deltaVec_apply]
      · intro τ _ hne; simp [deltaVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_in : inner ℝ (deltaVec σ) (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))) =
        (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ := by
      rw [inner_eq_sum, Finset.sum_eq_single σ]
      · simp [deltaVec_apply]
      · intro τ _ hne; simp [deltaVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hL_in, hs, hR_in]
  have hD_sum : ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 = 1 := by
    simp_rw [hsym]
    exact pi_sum_one l t
  have hsq_eq : (∑ σ : Equiv.Perm (Torus l),
        ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 - 1) ^ 2) / (N.factorial : ℝ) =
      (∑ σ : Equiv.Perm (Torus l), ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2) / (N.factorial : ℝ) - 1 := by
    have hterm : ∀ σ : Equiv.Perm (Torus l),
        ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 - 1) ^ 2 =
        ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2 -
        2 * ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) + 1 := fun σ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    rw [add_div, sub_div, mul_div_assoc, hD_sum, mul_one, div_self hNf_pos.ne']
    ring
  have hD2_low : E - ε / 2 ≤
      (∑ σ : Equiv.Perm (Torus l), ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2) / (N.factorial : ℝ) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Equiv.Perm (Torus l)))
      (fun σ => (N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 / Real.sqrt (N.factorial : ℝ))
      (fun σ => Real.exp (z * F_modes l σ - 3 * z ^ 2) / Real.sqrt (N.factorial : ℝ))
    have hL_eq : ∑ σ : Equiv.Perm (Torus l),
          ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 / Real.sqrt (N.factorial : ℝ)) *
          (Real.exp (z * F_modes l σ - 3 * z ^ 2) / Real.sqrt (N.factorial : ℝ)) =
        ∑ σ : Equiv.Perm (Torus l),
          (heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ *
            Real.exp (z * F_modes l σ - 3 * z ^ 2) := by
      apply Finset.sum_congr rfl; intro σ _
      rw [hsym σ]
      have hsq : Real.sqrt (N.factorial : ℝ) * Real.sqrt (N.factorial : ℝ) = (N.factorial : ℝ) :=
        Real.mul_self_sqrt hNf_pos.le
      have hne : Real.sqrt (N.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNf_pos).ne'
      calc ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec 1)).ofLp σ / Real.sqrt (N.factorial : ℝ)) *
              (Real.exp (z * F_modes l σ - 3 * z ^ 2) / Real.sqrt (N.factorial : ℝ))
          = (N.factorial : ℝ) / (Real.sqrt (N.factorial : ℝ) * Real.sqrt (N.factorial : ℝ)) *
              ((heatOp l (permAct l) t (deltaVec 1)).ofLp σ * Real.exp (z * F_modes l σ - 3 * z ^ 2)) := by ring
        _ = _ := by rw [hsq, div_self hNf_pos.ne', one_mul]
    have hR1 : ∑ σ : Equiv.Perm (Torus l),
          ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 / Real.sqrt (N.factorial : ℝ)) ^ 2 =
        (∑ σ : Equiv.Perm (Torus l), ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2) / (N.factorial : ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro σ _
      rw [div_pow, Real.sq_sqrt hNf_pos.le]
    have hR2 : ∑ σ : Equiv.Perm (Torus l),
          (Real.exp (z * F_modes l σ - 3 * z ^ 2) / Real.sqrt (N.factorial : ℝ)) ^ 2 =
        (∑ σ : Equiv.Perm (Torus l), Real.exp (2 * z * F_modes l σ - 6 * z ^ 2)) / (N.factorial : ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro σ _
      rw [div_pow, Real.sq_sqrt hNf_pos.le, sq, ← Real.exp_add]
      congr 2; ring
    rw [hL_eq, hR1, hR2] at hcs
    have hsq_cs := pow_le_pow_left₀ (by linarith : 0 ≤ E - η) (h2.trans hcs) 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hNf_pos.le),
      Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hNf_pos.le)] at hsq_cs
    have hD2_nn : 0 ≤ (∑ σ : Equiv.Perm (Torus l), ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2) / (N.factorial : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hNf_pos.le
    have hmul : (E - η) ^ 2 ≤
        ((∑ σ : Equiv.Perm (Torus l), ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2) / (N.factorial : ℝ)) * (E + η) :=
      hsq_cs.trans (mul_le_mul_of_nonneg_left h3 hD2_nn)
    have hEη_pos : 0 < E + η := by linarith
    have hdiv : (E - η) ^ 2 / (E + η) ≤
        (∑ σ : Equiv.Perm (Torus l), ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1) ^ 2) / (N.factorial : ℝ) :=
      (div_le_iff₀ hEη_pos).mpr hmul
    have hgap_alg : E - ε / 2 ≤ (E - η) ^ 2 / (E + η) := by
      rw [le_div_iff₀ hEη_pos]
      nlinarith [sq_nonneg η]
    exact hgap_alg.trans hdiv
  rw [hsq_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith [h1, hD2_low]

private lemma ferro_tv_window_core (a : ℝ) :
    let z : ℝ := Real.exp (-a)
    Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        ((∑ σ : Equiv.Perm (Torus l),
          |(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 - 1|) / (N.factorial : ℝ)) / 2)
      Filter.atTop (nhds (2 * stdNormalCDF (Real.sqrt 6 * z / 2) - 1)) := by
  intro z
  have hz : 0 < z := Real.exp_pos (-a)
  rw [← gauss_tv_integral_eq hz]
  have hmain := (tendsto_U_hTV hz).div_const 2
  have hdiff_zero : Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        ((∑ σ : Equiv.Perm (Torus l),
          |(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 - 1|) / (N.factorial : ℝ)) / 2 -
        ((∑ σ : Equiv.Perm (Torus l), hTV z (F_modes l σ)) / (N.factorial : ℝ)) / 2)
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto
        (fun l : ℕ =>
          let N : ℕ := (l + 3) ^ 3
          let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
          let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
          Real.sqrt ((∑ σ : Equiv.Perm (Torus l),
            ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
              Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2) / (N.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto.comp (ferro_likelihood_six_modes_core a))
      rw [Real.sqrt_zero] at h
      exact h
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards with l
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
    have hNf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hcard : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (N.factorial : ℝ) := card_perm_torus_eq_fact l
    rw [Real.norm_eq_abs, ← sub_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_div,
      abs_of_pos hNf_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |∑ σ : Equiv.Perm (Torus l),
          (|(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 - 1| - hTV z (F_modes l σ))| ≤
        ∑ σ : Equiv.Perm (Torus l),
          |(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
            Real.exp (z * F_modes l σ - 3 * z ^ 2)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      unfold hTV
      have h := abs_abs_sub_abs_le_abs_sub
        ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 - 1)
        (Real.exp (z * F_modes l σ - 3 * z ^ 2) - 1)
      simpa [sub_sub_sub_cancel_right] using h
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Equiv.Perm (Torus l)))
      (fun _ : Equiv.Perm (Torus l) => (1 : ℝ) / Real.sqrt (N.factorial : ℝ))
      (fun σ : Equiv.Perm (Torus l) =>
        |(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
          Real.exp (z * F_modes l σ - 3 * z ^ 2)| / Real.sqrt (N.factorial : ℝ))
    have hL_cs : ∑ σ : Equiv.Perm (Torus l),
          ((1 : ℝ) / Real.sqrt (N.factorial : ℝ)) *
          (|(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
            Real.exp (z * F_modes l σ - 3 * z ^ 2)| / Real.sqrt (N.factorial : ℝ)) =
        (∑ σ : Equiv.Perm (Torus l),
          |(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
            Real.exp (z * F_modes l σ - 3 * z ^ 2)|) / (N.factorial : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro σ _
      have hsq : Real.sqrt (N.factorial : ℝ) * Real.sqrt (N.factorial : ℝ) = (N.factorial : ℝ) :=
        Real.mul_self_sqrt hNf_pos.le
      calc (1 / Real.sqrt (N.factorial : ℝ)) *
              (|(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
                Real.exp (z * F_modes l σ - 3 * z ^ 2)| / Real.sqrt (N.factorial : ℝ))
          = |(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
              Real.exp (z * F_modes l σ - 3 * z ^ 2)| /
              (Real.sqrt (N.factorial : ℝ) * Real.sqrt (N.factorial : ℝ)) := by ring
        _ = _ := by rw [hsq]
    have hR1_cs : ∑ _σ : Equiv.Perm (Torus l), ((1 : ℝ) / Real.sqrt (N.factorial : ℝ)) ^ 2 = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, div_pow, one_pow, Real.sq_sqrt hNf_pos.le]
      field_simp
    have hR2_cs : ∑ σ : Equiv.Perm (Torus l),
          (|(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
            Real.exp (z * F_modes l σ - 3 * z ^ 2)| / Real.sqrt (N.factorial : ℝ)) ^ 2 =
        (∑ σ : Equiv.Perm (Torus l),
          ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
            Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2) / (N.factorial : ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro σ _
      rw [div_pow, sq_abs, Real.sq_sqrt hNf_pos.le]
    rw [hL_cs, hR1_cs, hR2_cs, Real.sqrt_one, one_mul] at hcs
    have h1 := (div_le_div_of_nonneg_right htri hNf_pos.le).trans hcs
    have h2 : |∑ σ : Equiv.Perm (Torus l),
        (|(N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 - 1| - hTV z (F_modes l σ))| /
        (N.factorial : ℝ) / 2 ≤
        Real.sqrt ((∑ σ : Equiv.Perm (Torus l),
          ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
            Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2) / (N.factorial : ℝ)) := by
      have hnn := Real.sqrt_nonneg ((∑ σ : Equiv.Perm (Torus l),
        ((N.factorial : ℝ) * (heatOp l (permAct l) t (deltaVec σ)).ofLp 1 -
          Real.exp (z * F_modes l σ - 3 * z ^ 2)) ^ 2) / (N.factorial : ℝ))
      linarith
    exact h2
  have hsum := hdiff_zero.add hmain
  rw [zero_add] at hsum
  exact hsum.congr fun l => sub_add_cancel _ _

end MixingWindowCore

end FerroPermCmp

theorem Conjectures.EdgePublic.FerroLabelledMixingWindow : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let F := fun (l : ℕ) (σ : Equiv.Perm (X l)) =>
 (∑ x, ∑ i, 2*Real.cos (2*Real.pi*(((σ x i).val:ℝ)-(x i).val)/R l))/Real.sqrt (V l)
let U := fun (l : ℕ) (f : Equiv.Perm (X l) → ℝ) => (∑ σ, f σ)/((V l).factorial:ℝ)
let D := fun l t (σ : Equiv.Perm (X l)) =>
 ((V l).factorial:ℝ)*bg l t (fun π => if π = σ then 1 else 0)
∀ a : ℝ,
let t := fun l => (Real.log (V l)+2*a)/(2*gap l)
let z := Real.exp (-a)

let Φ := fun u : ℝ => (∫ x in Set.Iic u, Real.exp (-x^2/2))/Real.sqrt (2*Real.pi)
Filter.Tendsto (fun l => U l (fun σ => |D l (t l) σ-1|)/2)
 Filter.atTop (nhds (2*Φ (Real.sqrt 6*z/2)-1)) ∧
Filter.Tendsto (fun l => U l (fun σ => (D l (t l) σ-1)^2))
 Filter.atTop (nhds (Real.exp (6*z^2)-1)))) := by
  intro X E V tip net len wt tot _av R gap bg _Z F U D a
  have hfintype_sum : ∀ {α : Type} {inst₁ inst₂ : Fintype α} (f g : α → ℝ),
      (∀ x, f x = g x) →
      @Finset.sum α ℝ _ (@Finset.univ α inst₁) f = @Finset.sum α ℝ _ (@Finset.univ α inst₂) g := by
    intro α inst₁ inst₂ f g h
    cases Subsingleton.elim inst₁ inst₂
    exact Finset.sum_congr rfl fun x _ => h x
  have hbg_bridge : ∀ (l : ℕ) (σ : Equiv.Perm (FerroPermCmp.Torus l)),
      (FerroPermCmp.heatOp l (FerroPermCmp.permAct l)
        ((Real.log ((V l : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))))
        (FerroPermCmp.deltaVec σ)).ofLp 1 =
      bg l ((Real.log (V l) + 2 * a) / (2 * gap l)) (fun π => if π = σ then 1 else 0) := by
    intro l σ
    have hbg := FerroPermCmp.heatOp_permAct_eq_bg l
      ((Real.log ((V l : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))))
      (fun π => if π = σ then 1 else 0)
    have hdelta : FerroPermCmp.toE (fun π : Equiv.Perm (FerroPermCmp.Torus l) => if π = σ then (1 : ℝ) else 0) =
        FerroPermCmp.deltaVec σ := by
      ext τ
      simp only [FerroPermCmp.toE, FerroPermCmp.deltaVec_apply, WithLp.ofLp_toLp]
    rw [hdelta] at hbg
    rw [hbg]
    dsimp only [bg, tot, gap, R]
    apply congrArg (Real.exp (-3 * (V l : ℝ) *
      ((Real.log (V l) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) / 2) * ·)
    refine tsum_congr fun n => ?_
    apply congrArg ((((Real.log (V l) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) / 2) ^ n /
      (n.factorial : ℝ) * ·)
    refine @hfintype_sum (Fin n → FerroPermCmp.Torus l × Fin 3) _ _ _ _ fun e => rfl
  constructor
  · refine (FerroPermCmp.ferro_tv_window_core a).congr fun l => ?_
    dsimp only [U, D]
    apply congrArg (· / 2)
    apply congrArg (· / ((V l).factorial : ℝ))
    refine @hfintype_sum (Equiv.Perm (FerroPermCmp.Torus l)) _ _ _ _ fun σ => ?_
    rw [hbg_bridge l σ]
  · refine (FerroPermCmp.ferro_l2_window_core a).congr fun l => ?_
    dsimp only [U, D]
    apply congrArg (· / ((V l).factorial : ℝ))
    refine @hfintype_sum (Equiv.Perm (FerroPermCmp.Torus l)) _ _ _ _ fun σ => ?_
    rw [hbg_bridge l σ]
