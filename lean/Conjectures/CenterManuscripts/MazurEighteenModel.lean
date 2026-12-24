import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenModel

namespace OrbitStep
variable {F : Type} [Field F] {a : ℕ → F} {c z u : F}

/- Reflection at index nine gives one cubic relation in each parameter. -/
set_option maxHeartbeats 1500000 in
lemma Axis.middle (A : Axis a c z u) (h : Chain 18 a c) :
    (u^3+4*u^2+6*u+3)*z^3 - (u^3+4*u^2+7*u+3)*z^2 + (3*u+1)*z + u^2 = 0 := by
  have z0 := A.z0
  have dz := A.dz
  have up := A.up
  have u0 := A.u0
  have r := h.ne 3 (by decide) (by decide)
  have s := h.ne 4 (by decide) (by decide)
  have w := h.ne 6 (by decide) (by decide)
  have v := h.ne 7 (by decide) (by decide)
  have t := h.ne 8 (by decide) (by decide)
  let K := (u+1)*a 3 + z - 1
  have eight : a 8 = K/(z*(u+1)^2) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v)
    apply mul_right_cancel₀ w
    rw [mul_right_comm,h.step 7 (by decide) (by decide),A.coeff,A.six,A.seven]
    field_simp
    unfold K
    ring
  have k0 : K ≠ 0 := by
    intro hz
    exact t (by rw [eight,hz,zero_div])
  have nine : a 9 = (u+1)*(u+z)*a 3*(a 4*z)/K^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 t)
    apply mul_right_cancel₀ v
    rw [mul_right_comm,h.step 8 (by decide) (by decide),A.coeff,A.seven,eight]
    field_simp
    unfold K
    rw [A.r]
    ring
  have eq : a 10 * a 8 * a 9^2 = c * (1-a 9) := h.step 9 (by decide) (by decide)
  rw [h.flip 10 8 (by decide),eight,nine,A.coeff] at eq
  field_simp at eq
  unfold K at eq
  rw [A.r] at eq
  have bs : a 4*z = z+u*(z-1) := A.s
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 u0)) dz)
  rw [mul_zero]
  linear_combination z * eq -
    (u*(u+z)^2*(z-1) - z*(u+1)^3*(u+z)*(1+u*(z-1))) * bs

/- A second change of coordinates resolves the double point and
   makes the equation quadratic in u. -/
set_option maxHeartbeats 850000 in
lemma Chain.eighteen {a : ℕ → ℚ} {c : ℚ} (h : Chain 18 a c) :
    ∃ x y : ℚ, y^2 = x^6 - 4*x^5 + 10*x^4 - 10*x^3 + 5*x^2 - 2*x + 1 ∧
      x ≠ 0 ∧ x ≠ 1 := by
  obtain ⟨z,u,A⟩ := h.axis (by decide)
  have dz := A.dz
  have up := A.up
  have plane := A.middle h
  let x := (z*(u+2)-1)/((z-1)*(u+1))
  have quad : x^2*u^2 + (x^3+x-1)*u + x^3-2*x^2+2*x-1 = 0 := by
    unfold x
    field_simp
    linear_combination (u+1)^2 * plane
  refine ⟨x,2*x^2*u + (x^3+x-1),?_,?_,?_⟩
  · linear_combination 4*x^2 * quad
  · intro hx
    rw [hx] at quad
    exact up (by linarith)
  intro hx
  rw [hx] at quad
  exact (mul_ne_zero A.u0 up) (by linarith)


end OrbitStep


theorem Conjectures.CenterManuscripts.MazurEighteenModel : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P = 18 → ∃ x y : ℚ, y^2 = x^6 - 4*x^5 + 10*x^4 - 10*x^3 + 5*x^2 - 2*x + 1 ∧ x ≠ 0 ∧ x ≠ 1) := by
  intro E _ P ho
  exact (OrbitStep.chain ho (by decide)).eighteen
