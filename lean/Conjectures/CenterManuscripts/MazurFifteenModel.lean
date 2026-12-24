import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenModel

namespace OrbitStep

set_option maxHeartbeats 900000 in
lemma Chain.fifteen {a : ℕ → ℚ} {c : ℚ} (h : Chain 15 a c) :
    ∃ x y : ℚ, y^2 = x*(x^2-7*x+16) ∧ x ≠ 0 ∧ x ≠ 4 := by
  obtain ⟨z,u,A⟩ := h.axis (by decide)
  have dz := A.dz
  have z0 := A.z0
  have u0 := A.u0
  have up := A.up
  have r := h.ne 3 (by decide) (by decide)
  have s := h.ne 4 (by decide) (by decide)
  have eq := h.step 7 (by decide) (by decide)
  change a 8 * a 6 * a 7 ^ 2 = c * (1 - a 7) at eq
  rw [h.flip 8 7 (by decide),A.seven,A.six,A.coeff] at eq
  field_simp at eq
  rw [A.r] at eq
  let d := u^4+3*u^3+4*u^2+2*u+1
  have plane : d*z^2 + (-u^4-2*u^3-2*u^2+u)*z + u^2 = 0 := by
    dsimp [d]
    linear_combination eq
  let X := (d*z+u)/(u*(u+1))
  have model : X^2 - (u^2+u+1)*X + (u+1)^2 = 0 := by
    dsimp [X]
    field_simp
    dsimp [d] at plane ⊢
    linear_combination (u^4+3*u^3+4*u^2+2*u+1)*plane
  refine ⟨4*X,4*(2*(X-1)*(u+1)-X),?_,?_,?_⟩
  · linear_combination -64*(X-1)*model
  · intro h0
    rw [show X = 0 by linarith only [h0]] at model
    apply pow_ne_zero 2 up
    linear_combination model
  · intro h4
    rw [show X = 1 by linarith only [h4]] at model
    apply up
    linear_combination model

end OrbitStep

theorem Conjectures.CenterManuscripts.MazurFifteenModel : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P = 15 → ∃ x y : ℚ, y^2 = x*(x^2-7*x+16) ∧ x ≠ 0 ∧ x ≠ 4) := by
  intro E _ P ho
  exact (OrbitStep.chain ho (by decide)).fifteen
