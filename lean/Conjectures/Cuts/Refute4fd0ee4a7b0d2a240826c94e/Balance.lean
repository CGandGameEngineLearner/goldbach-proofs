import Mathlib

noncomputable section
namespace Quarter

variable {Y V A C H S R U : ℝ}

def width (Y V A : ℝ) := V / (Y^3 * A)
def ratio (Y V : ℝ) := Y^4 / V^2

lemma width_bounds (hY : 1 ≤ Y) (hA : 1 ≤ A) (hV : V ≤ Y^2)
    (h : A^3 * Y ≤ V) :
    0 < width Y V A ∧ width Y V A ≤ 1 ∧ 1 ≤ width Y V A * (V^2)^2 ∧
    A ≤ Real.sqrt (width Y V A) * Y := by
  have hA0 : 0 < A := by linarith
  have hY0 : 0 < Y := by linarith
  have hA3 := one_le_pow₀ hA (n:=3)
  have hVY : Y ≤ V := (le_mul_of_one_le_left hY0.le hA3).trans h
  have hV0 : 0 < V := by linarith
  have he : A ≤ V := (le_self_pow₀ hA (by norm_num : 3 ≠ 0)).trans
    ((le_mul_of_one_le_right (by positivity) hY).trans h)
  have hd : 0 < width Y V A := by unfold width; positivity
  refine ⟨hd,?_,?_,?_⟩
  · rw [width,div_le_iff₀ (by positivity),one_mul]
    exact hV.trans ((pow_le_pow_right₀ hY (by norm_num : 2 ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) hA))
  · rw [width,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    calc Y^3*A ≤ V^3*V := by gcongr
      _ = (V^2)^2 := by ring
      _ ≤ V*(V^2)^2 := le_mul_of_one_le_left (by positivity) (hY.trans hVY)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hd.le,width,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg Y)]

lemma balance_scale (hY : 1 ≤ Y) (hA : 1 ≤ A) (hV : V ≤ Y^2) (h : A^3 * Y ≤ V)
    (hC : 0 ≤ C) (hH : H ≤ C*A)
    (hS : S ≤ C*A*V) (hr : R ≤ C*A) (hU : R*U ≤ C*A) :
    H / Real.sqrt (width Y V A) +
      (ratio Y V * width Y V A * S + R / V * (ratio Y V * (1+width Y V A * (U*V^2)))) ≤
      4 * C * Y := by
  have ⟨hd,_,_,hw⟩ := width_bounds hY hA hV h
  have hA0 : 0 < A := by linarith
  have hY0 : 0 < Y := by linarith
  have hV0 : 0 < V := by exact lt_of_lt_of_le (by positivity) h
  have hVY : Y ≤ V := (le_mul_of_one_le_left hY0.le (one_le_pow₀ hA)).trans h
  have hf : 0 < ratio Y V := by unfold ratio; positivity
  have h1 : H / Real.sqrt (width Y V A) ≤ C * Y := by
    rw [div_le_iff₀ (by positivity)]
    exact hH.trans ((mul_le_mul_of_nonneg_left hw hC).trans (by exact le_of_eq (by ring)))
  have h2 : ratio Y V * width Y V A * S ≤ C * Y := by
    refine (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ ratio Y V * width Y V A)).trans ?_
    unfold ratio width; exact le_of_eq (by field_simp)
  have h3 : R / V * ratio Y V ≤ C * Y := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr hV0.le) hf.le).trans ?_
    have h' : A * Y ≤ V := (mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by norm_num : 3 ≠ 0)) hY0.le).trans h
    have h'' : A * Y^3 ≤ V^3 := by
      calc _ = (A*Y)*Y^2 := by ring
           _ ≤ V*V^2 := by gcongr
           _ = _ := by ring
    unfold ratio
    field_simp
    nlinarith only [h'',mul_le_mul_of_nonneg_left h'' hC]
  have h4 : R / V * (ratio Y V * (width Y V A * (U*V^2))) ≤ C * Y := by
    calc _ = R * U * (Y/A) := by unfold ratio width; field_simp
         _ ≤ C*A*(Y/A) := mul_le_mul_of_nonneg_right hU (by positivity)
         _ = _ := by field_simp
  linarith only [h1,h2,h3,h4]
end Quarter
