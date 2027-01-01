import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Green

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric
open scoped Real

lemma sum_norm_sq (x y : Y) : ‖x.val + y.val‖^2 = 2 + 2*dot x y := by
  rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp x.property,
    mem_sphere_zero_iff_norm.mp y.property, dot]
  ring

lemma pair_antipodal (a : ℝ) (x y : Y) (h : x.val + y.val = 0) :
    (∫ w, g a (dot w x) * g a (dot w y) ∂μ) = Real.exp (-2*a) := by
  have he (w : Y) : g a (dot w x) * g a (dot w y) = Real.exp (-2*a) := by
    have hz : dot w x + dot w y = 0 := by
      rw [dot,dot,← inner_add_right,h,inner_zero_right]
    rw [g,g,← Real.exp_add]
    congr 1
    linear_combination a * hz
  simp only [he,integral_const,probReal_univ,one_smul]

lemma pair_formula {a r : ℝ} (ha : 0 < a) (x y : Y)
    (hr : ‖x.val + y.val‖ = r) (hr0 : 0 < r) :
    (∫ w, g a (dot w x) * g a (dot w y) ∂μ) =
      Real.exp (-a*(2-r)) * ((1-Real.exp (-2*(a*r)))/(2*(a*r))) := by
  have hn : ‖r⁻¹ • (x.val + y.val)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hr,inv_mul_cancel₀ hr0.ne']
  let z : Y := ⟨r⁻¹ • (x.val + y.val),mem_sphere_zero_iff_norm.mpr hn⟩
  have hz (w : Y) : r*dot z w = dot w x + dot w y := by
    rw [dot_comm z w]
    change r*inner ℝ w.val (r⁻¹ • (x.val + y.val)) = _
    rw [real_inner_smul_right, mul_inv_cancel_left₀ hr0.ne',inner_add_right]
    rfl
  have he (w : Y) : g a (dot w x) * g a (dot w y) =
      Real.exp (-a*(2-r)) * g (a*r) (dot z w) := by
    rw [g,g,g,← Real.exp_add,← Real.exp_add]
    congr 1
    linear_combination -a * hz w
  simp_rw [he]
  rw [integral_const_mul, g_mass (mul_pos ha hr0)]

private lemma rate_near {t r δ : ℝ} (hr : r^2 = 2+2*t)
    (hr1 : 2-δ ≤ r) (hr2 : r ≤ 2) (ht : 2-r ≤ 1-t) (hd : 0 < δ) :
    2-r ≤ (1+δ)*(1-t)/2 := by
  have h1 : (2-r)^2 ≤ δ*(1-t) := by
    rw [sq]
    exact mul_le_mul (by linarith) ht (by linarith) hd.le
  have h2 := mul_nonneg hd.le (show 0 ≤ 1-t by linarith)
  linarith

private lemma near_lower {a t r δ : ℝ} (ha : 0 < a) (hd1 : δ ≤ 1)
    (hr1 : 2-δ ≤ r) (hr2 : r ≤ 2) (ht : 2-r ≤ (1+δ)*(1-t)/2) :
    (g ((1+δ)*a/2) t - Real.exp (-a*δ/2))/(4*a) ≤
      Real.exp (-a*(2-r)) * ((1-Real.exp (-2*(a*r)))/(2*(a*r))) := by
  have hr : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have h1 : g ((1+δ)*a/2) t ≤ Real.exp (-a*(2-r)) := by
    rw [g,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left ht ha.le]
  have h2 : Real.exp (-a*(2-r)) * Real.exp (-2*(a*r)) ≤ Real.exp (-a*δ/2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (show δ ≤ 2*(2+r) by linarith) ha.le]
  have hn : 0 ≤ 1-Real.exp (-2*(a*r)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [← mul_div_assoc]
  have hs : g ((1+δ)*a/2) t - Real.exp (-a*δ/2) ≤
      Real.exp (-a*(2-r)) * (1-Real.exp (-2*(a*r))) := by linarith only [h1,h2]
  refine le_trans (div_le_div_of_nonneg_right hs (by positivity))
    (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hn) (by positivity) ?_)
  linarith only [mul_le_mul_of_nonneg_left hr2 ha.le]

theorem pair_lower {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) (hd1 : δ ≤ 1) (x y : Y) :
    (g ((1+δ)*a/2) (dot x y) - Real.exp (-a*δ/2))/(4*a) ≤
      ∫ w, g a (dot w x) * g a (dot w y) ∂μ := by
  let r := ‖x.val+y.val‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r^2 = 2+2*dot x y := sum_norm_sq x y
  have hr2 : r ≤ 2 := by nlinarith [(dot_range x y).2]
  have ht : 2-r ≤ 1-dot x y := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr2)]
  rcases le_total (2-δ) r with h|h
  · rw [pair_formula ha x y (r := r) rfl (by linarith)]
    exact near_lower ha hd1 h hr2 (rate_near hr h hr2 ht hd)
  have hm : g ((1+δ)*a/2) (dot x y) ≤ Real.exp (-a*δ/2) := by
    rw [g,Real.exp_le_exp]
    have hs : δ ≤ (1+δ)*(1-dot x y) := by
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr (dot_range x y).2)]
    linarith only [mul_le_mul_of_nonneg_left hs ha.le]
  exact le_trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (by positivity))
    (integral_nonneg fun _ => mul_nonneg (g_pos _ _).le (g_pos _ _).le)

end GLim.Heat
end
