import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Tent

/- Inversion of the triangular autocorrelation of a real interval. -/
noncomputable section
namespace Quarter
open MeasureTheory Complex Set
open scoped Classical FourierTransform

def osc (w x : ℝ) := Complex.exp ((↑(w*x):ℂ)*I)

@[simp] lemma osc_norm (w x : ℝ) : ‖osc w x‖ = 1 := by
  simp [osc,Complex.norm_exp]

def profile (x : ℝ) : ℂ := win x

lemma profile_cont : Continuous profile := continuous_ofReal.comp win_cont

lemma profile_int : Integrable profile := by
  have h : HasCompactSupport profile :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=1/2)) (by
      intro x hx
      have hx' : win x ≠ 0 := by simpa [Function.mem_support,profile] using hx
      exact ⟨(win_in hx').1.le,(win_in hx').2.le⟩)
  exact profile_cont.integrable_of_hasCompactSupport h

lemma fourier_profile (t : ℝ) :
    𝓕 profile t = W (((↑(-2 * Real.pi * t)):ℂ) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul,W,transform]
  congr 1; ext x : 1
  dsimp only [smul_eq_mul,profile]
  rw [mul_comm]
  congr 2
  push_cast; ring

lemma fourier_decay (t : ℝ) : ‖𝓕 profile t‖ ≤ 1200 / (1+|t|)^2 := by
  rw [fourier_profile]
  apply (W_bound (by simp)).trans
  rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul]
  have h : |t| ≤ |-2 * Real.pi| * |t| := by
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    linarith [neg_le_abs (-2 * Real.pi),Real.pi_gt_three]
  gcongr

lemma transform_int : Integrable (𝓕 profile) := by
  have hc : Continuous (𝓕 profile) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ profile_int
  have hi : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(2:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  apply (hi.const_mul 1200).mono' hc.aestronglyMeasurable
  filter_upwards with t
  simpa [Real.rpow_neg (by positivity : 0 ≤ 1+|t|),Real.norm_eq_abs,
    div_eq_mul_inv] using fourier_decay t

def dilate (δ t : ℝ) := 2 * Real.pi * t / (4 * δ)
def response (t : ℝ) := osc (2 * Real.pi * t) (1/4) * 𝓕 profile t

lemma response_int : Integrable response := by
  apply transform_int.bdd_mul (c:=1)
  · exact (by unfold osc; fun_prop : Continuous (fun t : ℝ => osc (2 * Real.pi * t) (1/4))).aestronglyMeasurable
  · filter_upwards with t; simp

lemma overlap_inversion (x y δ : ℝ) :
    (win (1/4 + (x-y)/(4*δ)) : ℂ) =
    ∫ t, response t * osc (dilate δ t) x * osc (-(dilate δ t)) y := by
  have h := congrFun (profile_cont.fourierInv_fourier_eq profile_int transform_int)
    (1/4 + (x-y)/(4*δ))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  refine h.symm.trans ?_
  congr 1; ext t : 1
  dsimp only [response,osc,dilate,smul_eq_mul]
  rw [mul_right_comm _ (𝓕 profile t),mul_right_comm _ (𝓕 profile t),
    ← Complex.exp_add,← Complex.exp_add]
  congr 2
  push_cast; ring
end Quarter
