import Mathlib

namespace SOpt

theorem bal :
let z := (Real.sqrt (11/40) + Real.sqrt (9/10)) /
   ((3/8)*Real.sqrt (11/40) + Real.sqrt (9/10))
let h := (9/10:ℝ)*(z-1)^2
1 < z ∧ z*(3/8) < 1 ∧ ((3:ℝ)/8-1/10)*(1-z*(3/8))^2 = h ∧
  ∃ l : ℝ, 0 ≤ l ∧ ∀ t : ℝ, 1/4 ≤ t → t ≤ 1/2 →
    (t-1/10)*(1-z*t)^2 + l*t*(8*t-3) ≤ h := by
  intro z h
  let a := Real.sqrt (11/40)
  let b := Real.sqrt (9/10)
  have ha : a^2 = 11/40 := Real.sq_sqrt (by norm_num)
  have hb : b^2 = 9/10 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 < a := by unfold a; positivity
  have hb0 : 0 < b := by unfold b; positivity
  have hab : a < b := by nlinarith
  have hba : b < 2*a := by nlinarith
  have hd : 0 < 3/8*a+b := by positivity
  have hlo : 6/5 < z := by
    apply (lt_div_iff₀ hd).2
    linarith
  have hhi : z < 3/2 := by
    apply (div_lt_iff₀ hd).2
    linarith
  have hz : z*(3/8*a+b) = a+b := div_mul_cancel₀ _ hd.ne'
  have he : a*(1-z*(3/8)) = b*(z-1) := by linarith
  have eq : ((3:ℝ)/8-1/10)*(1-z*(3/8))^2 = h := by
    have e := congrArg (fun x : ℝ => x^2) he
    rw [mul_pow, mul_pow, ha, hb] at e
    unfold h
    linarith
  refine ⟨by linarith, by linarith, eq,
    (1-z*(3/8))*(37*z/40-1)/3, div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num), ?_⟩
  intro t _ ht
  have hn : 0 ≤ 8/3-22/15*z+(11/40-t)*z^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg z)]
  rw [← eq]
  apply sub_nonneg.mp
  convert mul_nonneg (sq_nonneg (3/8-t)) hn using 1
  ring

end SOpt
