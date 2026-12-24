import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.M35Nonzero
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.M35Equation

/- The inverse map from the two parameters with equal j-invariant
   is certified by a polynomial identity and a separate denominator
   calculation. Its output uses the hyperelliptic model with sign -z. -/
namespace X35

private lemma inverse {a b : ℚ}
    (h : (a^2+10*a+5)^3*b = a*(b^2+13*b+49)*(b^2+5*b+1)^3) :
    ∃ z : ℚ, b^2*z^5 - b*traceSeven z + 49*z = 0 := by
  have hd := den_nonzero h
  have e := equation a b
  rw [h,sub_self,mul_zero] at e
  refine ⟨num a b / den a b,?_⟩
  unfold traceSeven
  field_simp
  linear_combination e

private lemma model {b z : ℚ} (e : b^2*z^5 - b*traceSeven z + 49*z = 0) :
    (2*b*z^5-traceSeven z)^2 =
    (z^2+3*z-1)^2 *
      ((-z)^8-4*(-z)^7-6*(-z)^6-4*(-z)^5-9*(-z)^4+4*(-z)^3-6*(-z)^2+4*(-z)+1) := by
  unfold traceSeven at e ⊢
  linear_combination 4*z^5*e

theorem bridge {a b : ℚ} (_ha : a ≠ 0) (hb : b ≠ 0)
    (h : (a^2+10*a+5)^3*b = a*(b^2+13*b+49)*(b^2+5*b+1)^3) :
    ∃ x y : ℚ, x ≠ 0 ∧
      y^2 = x^8-4*x^7-6*x^6-4*x^5-9*x^4+4*x^3-6*x^2+4*x+1 := by
  obtain ⟨z,e⟩ := inverse h
  have hn : z ≠ 0 := by
    intro hz
    rw [hz] at e
    simp [traceSeven,hb] at e
  have hc := quad_nonzero z
  refine ⟨-z,(2*b*z^5-traceSeven z)/(z^2+3*z-1),neg_ne_zero.mpr hn,?_⟩
  rw [div_pow,model e,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hc)]

end X35
