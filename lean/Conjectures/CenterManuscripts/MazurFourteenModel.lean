import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenModel

/- The reflection at index seven makes the equation quadratic in z.
   Its discriminant factors as u^3 (2u+1) (2u^2+5u+4).
   This approach uses the community OrbitStep chain from MazurElevenModel
   and its coordinates from MazurThirteenModel. The target model is also
   discussed in Vasily Ilin, MazurTheorem at 9327963d4e,
   MazurTorsion/Kubert/OrderFourteenModel.lean, Apache 2.0. -/
namespace OrbitStep

set_option maxHeartbeats 1200000 in
lemma Chain.fourteen {a : ℕ → ℚ} {c : ℚ} (h : Chain 14 a c) :
    ∃ x y : ℚ, y^2 = x*(x^2-11*x+32) ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8 := by
  obtain ⟨z,u,A⟩ := h.axis (by decide)
  have z0 := A.z0
  have dz := A.dz
  have up := A.up
  have u0 := A.u0
  have r := h.ne 3 (by decide) (by decide)
  have s := h.ne 4 (by decide) (by decide)
  have w := h.ne 6 (by decide) (by decide)
  have v := h.ne 7 (by decide) (by decide)
  have eight : a 8 = ((u+1)*a 3 + z - 1)/(z*(u+1)^2) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v)
    apply mul_right_cancel₀ w
    rw [mul_right_comm,h.step 7 (by decide) (by decide),A.coeff,A.six,A.seven]
    field_simp
    ring
  have eq := h.flip 8 6 (by decide)
  rw [eight,A.six,A.r,A.s] at eq
  field_simp at eq
  have plane : (u+1)^3*z^2 - u^2*z - u^3 = 0 := by
    linear_combination eq
  refine ⟨4*(2*u+1)/u,4*(2*(u+1)^3*z-u^2)/u^3,?_,?_,?_,?_⟩
  · field_simp
    linear_combination 16*(u+1)^3 * plane
  · intro hz
    field_simp at hz
    have hu : u = -1 / 2 := by linarith
    rw [hu] at plane
    apply pow_ne_zero 2 dz
    linear_combination 8 * plane
  · intro hz
    field_simp at hz
    exact up (by linarith)
  · intro hz
    field_simp at hz
    linarith

end OrbitStep

theorem Conjectures.CenterManuscripts.MazurFourteenModel : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P = 14 → ∃ x y : ℚ, y^2 = x*(x^2-11*x+32) ∧ x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 8) := by
  intro E _ P ho
  exact (OrbitStep.chain ho (by decide)).fourteen
