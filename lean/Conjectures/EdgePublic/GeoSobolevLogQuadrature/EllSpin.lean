import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSmoothFrame

noncomputable section
namespace GSQ
open scoped ComplexConjugate RealInnerProductSpace ContDiff

def spin (ξ d : ℂ) : ℝ := (ξ * conj d ^ 2).re / ‖d‖^2

lemma spin_zero (ξ : ℂ) : spin ξ 0 = 0 := by simp [spin]

lemma spin_bound (ξ d : ℂ) : |spin ξ d| ≤ ‖ξ‖ := by
  by_cases h : d = 0
  · simp [h,spin_zero]
  rw [spin,abs_div,abs_of_nonneg (sq_nonneg ‖d‖),div_le_iff₀ (by positivity : 0 < ‖d‖^2)]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_pow,Complex.norm_conj])

lemma spin_neg (ξ d : ℂ) : spin (-ξ) d = -spin ξ d := by
  simp only [spin,neg_mul,Complex.neg_re,neg_div]

lemma spin_even (ξ d : ℂ) : spin ξ (-d) = spin ξ d := by
  simp only [spin,map_neg,neg_sq,norm_neg]

lemma spin_add (ξ η d : ℂ) : spin (ξ + η) d = spin ξ d + spin η d := by
  simp only [spin,add_mul,Complex.add_re,add_div]

lemma spin_left_scale (t : ℝ) (ξ d : ℂ) : spin (t * ξ) d = t * spin ξ d := by
  rw [spin,spin,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_div_assoc]

lemma spin_scale {t : ℝ} (ht : t ≠ 0) (ξ d : ℂ) : spin ξ (t * d) = spin ξ d := by
  rw [spin,spin,map_mul,Complex.conj_ofReal,mul_pow,mul_left_comm,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ht)

lemma spin_quarter (ξ d : ℂ) : spin ξ (Complex.I * d) = -spin ξ d := by
  simp only [spin,map_mul,Complex.conj_I,mul_pow,neg_sq,Complex.I_sq,neg_one_mul,
    mul_neg,Complex.neg_re,neg_div,norm_mul,Complex.norm_I,one_mul]

lemma spin_linear (ξ d : ℂ) :
    spin ξ d = ξ.re * spin 1 d + ξ.im * spin Complex.I d := by
  rw [← spin_left_scale,← spin_left_scale,← spin_add,mul_one,Complex.re_add_im]

lemma spin_trace (p : ℂ) {d : ℂ} (hd : d ≠ 0) :
    2 * ⟪p,d⟫^2 / ‖d‖^2 = ‖p‖^2 + spin (p^2) d := by
  rw [spin,Complex.inner]
  field_simp
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,pow_two,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem spin_decomp (p : ℂ) {d : ℂ} (hd : d ≠ 0) :
    2 * ⟪p,d⟫^2 / ‖d‖^2 = ‖p‖^2 + (p^2).re * spin 1 d + (p^2).im * spin Complex.I d := by
  rw [spin_trace p hd,spin_linear,add_assoc]

lemma spin_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {ξ d : E → ℂ} (hξ : ContDiffAt ℝ ∞ ξ x) (hd : ContDiffAt ℝ ∞ d x)
    (hne : d x ≠ 0) : ContDiffAt ℝ ∞ (fun z => spin (ξ z) (d z)) x := by
  have hm : ContDiffAt ℝ ∞ (fun z => conj (d z)) x := ellConj_diff hd
  exact (ellRe_diff (hξ.mul (hm.pow 2))).div ((hd.norm ℝ hne).pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

lemma spin_measurable : Measurable (Function.uncurry spin) := by
  unfold Function.uncurry spin
  fun_prop

end GSQ
