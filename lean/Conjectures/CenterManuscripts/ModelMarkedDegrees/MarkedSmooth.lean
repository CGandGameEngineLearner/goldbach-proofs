import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedDegree
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedCore

noncomputable section
namespace MarkedDegree
open MvPolynomial
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore

def cubic (a b : ℚ) : P :=
  MvPolynomial.X 0 ^ 3 + C a * MvPolynomial.X 0 + C b

lemma cubicDegree (a b : ℚ) : (cubic a b).totalDegree = 3 := by
  have h := totalDegree_mul (C a : P) (MvPolynomial.X 0)
  rw [totalDegree_C,totalDegree_X] at h
  unfold cubic
  have e : ((MvPolynomial.X 0 : P)^3 + C a * MvPolynomial.X 0).totalDegree = 3 := by
    rw [totalDegree_add_eq_left_of_totalDegree_lt (by rw [totalDegree_X_pow]; omega),
      totalDegree_X_pow]
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by rw [e,totalDegree_C]; decide),e]

lemma simpleRoot {F : Type} [Field F] [CharZero F] (a b x : F) (d : 4*a^3+27*b^2 ≠ 0)
    (h : x^3 + a*x + b = 0) : 3*x^2+a ≠ 0 := by
  intro e
  have ha : a = -3*x^2 := by linear_combination e
  rw [ha] at h d
  have hb : b = 2*x^3 := by linear_combination h
  apply d
  rw [hb]
  ring

set_option maxHeartbeats 1000000 in
theorem regular {F : Type} [Field F] [CharZero F] [Algebra ℚ F] (a b : ℚ)
    (d : 4*(algebraMap ℚ F a)^3+27*(algebraMap ℚ F b)^2 ≠ 0)
    (m k : ℕ) (hk : m = 0 ∨ k = 0) (x y : F)
    (hz : aeval ![x,y] (form (cubic a b) m k) = 0)
    (hs : ∀ i, aeval ![x,y] (pderiv i (form (cubic a b) m k)) = 0) : False := by
  have hy := hs 1
  have hx := hs 0
  simp [form,cubic] at hz
  have h : x^m ≠ 0 := by
    intro h0
    rcases hk with rfl | rfl
    · simp at h0
    · simp [h0] at hz
  simp [form,cubic,pderiv_X, mul_eq_zero] at hy
  have hy' : 2 * (x^m*y - x^k) * x^m = 0 := by simpa [mul_eq_zero] using hy
  have e := (mul_eq_zero.mp ((mul_eq_zero.mp hy').resolve_right h)).resolve_left (by norm_num)
  rw [e] at hz
  have f : x^3+algebraMap ℚ F a*x+algebraMap ℚ F b = 0 := by
    apply (mul_eq_zero.mp (show (x^m)^2 * (x^3+algebraMap ℚ F a*x+algebraMap ℚ F b) = 0 by simpa using hz)).resolve_left
    exact pow_ne_zero _ h
  have fcast : x^3+(a : F)*x+(b : F) = 0 := by simpa using f
  simp [form,cubic,pderiv_X,e,fcast] at hx
  apply (mul_ne_zero (pow_ne_zero 2 h) (simpleRoot _ _ x d f))
  simpa using hx

end MarkedDegree
