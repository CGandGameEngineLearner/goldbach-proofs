import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S0

noncomputable section
open Conjectures.Bsd.SeedTests.Window MeasureTheory Complex
namespace ShortPhase.Cumulative

def freq (t : ℝ) : ℂ := -1 + t * I

def wave (B x t : ℝ) := Complex.exp ((B:ℂ) + freq t * x)

def primitive (B x t : ℝ) := wave B x t / freq t

def slope (B x t : ℝ) := primitive B x t * I * ((x:ℂ) - 1 / freq t)

lemma lower (t : ℝ) : 1 ≤ ‖freq t‖ ∧ |t| ≤ ‖freq t‖ := by
  exact ⟨by simpa [freq] using Complex.abs_re_le_norm (freq t),
    by simpa [freq] using Complex.abs_im_le_norm (freq t)⟩

lemma ne (t : ℝ) : freq t ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (lower t).1)

lemma freq_deriv (t : ℝ) : HasDerivAt freq I t := by
  refine (((hasDerivAt_id' t).ofReal_comp.mul_const I).const_add (-1 : ℂ)).congr_deriv ?_
  simp

lemma primitive_deriv (B x t : ℝ) :
    HasDerivAt (primitive B x) (slope B x t) t := by
  have h : HasDerivAt (wave B x) (wave B x t * (I * x)) t := by
    exact (((freq_deriv t).mul_const (x:ℂ)).const_add (B:ℂ)).cexp
  refine (h.div (freq_deriv t) (ne t)).congr_deriv ?_
  unfold slope primitive
  have hz := ne t
  field_simp
  <;> ring

lemma primitive_space (B x t : ℝ) :
    HasDerivAt (fun y => primitive B y t) (wave B x t) x := by
  have h := (((hasDerivAt_id' x).ofReal_comp.const_mul (freq t)).const_add (B:ℂ)).cexp
  refine (h.div_const (freq t)).congr_deriv ?_
  unfold wave
  push_cast
  have hz := ne t
  field_simp
  <;> ring

lemma primitive_le {B x : ℝ} (hx : B ≤ x) (t : ℝ) :
    ‖primitive B x t‖ ≤ 2/(1+|t|) := by
  have w : ‖wave B x t‖ ≤ 1 := by
    rw [wave,Complex.norm_exp,Real.exp_le_one_iff]
    simp [freq]
    <;> linarith
  rw [primitive,norm_div]
  refine (div_le_div_of_nonneg_right w (norm_nonneg _)).trans ?_
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (ne t)) (by positivity)]
  linarith [(lower t).1,(lower t).2]

lemma slope_le {B x : ℝ} (hx : B ≤ x) (hs : x ∈ Set.Icc 0 width) (t : ℝ) :
    ‖slope B x t‖ ≤ 4/(1+|t|) := by
  have h : ‖(x:ℂ) - 1 / freq t‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,one_div]
    have hw := hs.2
    unfold width at hw
    linarith [inv_le_one_of_one_le₀ (lower t).1]
  rw [slope,norm_mul,norm_mul,Complex.norm_I,mul_one]
  exact (mul_le_mul (primitive_le hx t) h (norm_nonneg _) (by positivity)).trans_eq (by ring)

variable (P : Palette) (B b : ℝ) (a : ℕ → ℝ)

def coeff (t : ℝ) (j : ℕ) :=
  (primitive B b t - primitive B (a j) t) / (P.norm:ℂ)

def dcoeff (t : ℝ) (j : ℕ) :=
  (slope B b t - slope B (a j) t) / (P.norm:ℂ)

lemma deriv (t : ℝ) (j : ℕ) :
    HasDerivAt (fun y => coeff P B b a y j) (dcoeff P B b a t j) t :=
  ((primitive_deriv B b t).sub (primitive_deriv B (a j) t)).div_const _

lemma continuous_coeff (j : ℕ) : Continuous (fun y => coeff P B b a y j) :=
  continuous_iff_continuousAt.mpr fun t => (deriv P B b a t j).continuousAt

lemma continuous_dcoeff (j : ℕ) : Continuous (fun y => dcoeff P B b a y j) := by
  have hz : ∀ t, freq t ≠ 0 := ne
  have h : Continuous freq := continuous_iff_continuousAt.mpr fun t => (freq_deriv t).continuousAt
  have u (x : ℝ) : Continuous (primitive B x) :=
    continuous_iff_continuousAt.mpr fun t => (primitive_deriv B x t).continuousAt
  unfold dcoeff slope
  fun_prop (disch := exact hz _)

lemma coeff_eq (t : ℝ) (j : ℕ) (hj : a j ≤ b) :
    coeff P B b a t j =
      ∫ x in Set.Ioc (a j) b, ((Real.exp (B-x)/P.norm : ℝ):ℂ)*Complex.exp (t*I*x) := by
  have eq (x : ℝ) :
      ((Real.exp (B-x)/P.norm : ℝ):ℂ)*Complex.exp (t*I*x) = wave B x t / P.norm := by
    rw [Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_sub,wave]
    rw [div_mul_eq_mul_div,← Complex.exp_add]
    unfold freq
    congr 2
    ring
  simp_rw [eq]
  rw [← intervalIntegral.integral_of_le hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ =>
      (primitive_space B x t).div_const (P.norm:ℂ)) (Continuous.intervalIntegrable
        (by unfold wave;fun_prop) ..),← sub_div]
  rfl

lemma coeff_le {j : ℕ} (hj : B ≤ a j) (hu : a j ≤ b) (t : ℝ) :
    ‖coeff P B b a t j‖ ≤ 8/(1+|t|) := by
  rw [coeff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P.norm_pos,
    div_le_iff₀ P.norm_pos]
  apply (norm_sub_le _ _).trans
  have h := mul_le_mul_of_nonneg_left P.norm_ge (by positivity : 0 ≤ 8/(1+|t|))
  exact (add_le_add (primitive_le (hj.trans hu) t) (primitive_le hj t)).trans
    (le_trans (le_of_eq (by ring)) h)

lemma dcoeff_le {j : ℕ} (hj : B ≤ a j) (hu : a j ≤ b)
    (hl : 0 ≤ a j) (hb : b ≤ width) (t : ℝ) :
    ‖dcoeff P B b a t j‖ ≤ 16/(1+|t|) := by
  rw [dcoeff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P.norm_pos,
    div_le_iff₀ P.norm_pos]
  apply (norm_sub_le _ _).trans
  have h := mul_le_mul_of_nonneg_left P.norm_ge (by positivity : 0 ≤ 16/(1+|t|))
  exact (add_le_add (slope_le (hj.trans hu) ⟨hl.trans hu,hb⟩ t)
    (slope_le hj ⟨hl,hu.trans hb⟩ t)).trans (le_trans (le_of_eq (by ring)) h)

end ShortPhase.Cumulative
end
