import Mathlib
import Conjectures.CenterManuscripts.MazurElevenModel

namespace OrbitStep
variable {F : Type} [Field F] {a : ℕ → F} {c : F} {N : ℕ}

/-- Coordinates chosen so that the fifth, sixth and seventh ratios
    have linear denominators. -/
structure Axis (a : ℕ → F) (c z u : F) : Prop where
  z0 : z ≠ 0
  dz : z - 1 ≠ 0
  u0 : u ≠ 0
  up : u + 1 ≠ 0
  r : a 3 = 1 + u*(z-1)
  s : a 4 * z = z + u*(z-1)
  coeff : c = -(a 3)^2*(a 4*z)/(u*z*(z-1))
  six : a 6 = -(a 4*z)/u
  seven : a 7 = -(u+1)*a 3/(z-1)

set_option maxHeartbeats 750000 in
lemma Chain.axis (h : Chain N a c) (size : 9 ≤ N) :
    ∃ z u, Axis a c z u := by
  obtain ⟨hc,h5,h6⟩ := h.chart (by omega)
  have r := h.ne 3 (by decide) (by omega)
  have s := h.ne 4 (by decide) (by omega)
  have t := h.ne 5 (by decide) (by omega)
  have w := h.ne 6 (by decide) (by omega)
  have dr := sub_ne_zero.mpr (h.other 3 le_rfl (by omega))
  have ds := sub_ne_zero.mpr (h.other 4 (by decide) (by omega))
  let z := (a 3-1)/(a 4-1)
  have z0 : z ≠ 0 := div_ne_zero dr ds
  have zm : z * (a 4-1) = a 3-1 := div_mul_cancel₀ _ ds
  have dz : z-1 ≠ 0 := by
    intro hz
    have same : a 4 = a 3 := by linear_combination zm - (a 4-1)*hz
    apply w
    rw [h6,same,sub_self,mul_zero,zero_div]
  let u := (a 3-1)/(z-1)
  have u0 : u ≠ 0 := div_ne_zero dr dz
  have um : u*(z-1) = a 3-1 := div_mul_cancel₀ _ dz
  have six : a 6 = -(a 4*z)/u := by
    have dv : 1 - a 4 ≠ 0 := by exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp ds))
    rw [h6]
    field_simp
    linear_combination -(a 4-1)*um + (u + (a 4-1))*zm
  have five : a 5 = a 3/(a 4*z) := by
    have du : 1 - a 3 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp dr))
    rw [h5]
    field_simp
    linear_combination -zm
  have co : c = -(a 3)^2*(a 4*z)/(u*z*(z-1)) := by
    have du : 1 - a 3 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp dr))
    rw [hc]
    field_simp
    linear_combination um
  have se : a 4*z = z + u*(z-1) := by linear_combination zm - um
  have seven : a 7 = -(u+1)*a 3/(z-1) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 w)
    apply mul_right_cancel₀ t
    rw [mul_right_comm,h.step 6 (by decide) (by omega),co,six,five]
    field_simp
    linear_combination -se
  refine ⟨z,u,z0,dz,u0,?_,by linear_combination -um,se,co,six,seven⟩
  intro bad
  apply h.ne 7 (by decide) (by omega)
  rw [seven,bad,neg_zero,zero_mul,zero_div]

end OrbitStep



namespace OrbitStep

lemma Chain.thirteen {a : ℕ → ℚ} {c : ℚ} (h : Chain 13 a c) :
    ∃ x y : ℚ, y^2 = x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1 ∧
      x ≠ 0 ∧ x ≠ -1 := by
  obtain ⟨z,u,A⟩ := h.axis (by decide)
  have dz := A.dz
  have u0 := A.u0
  have eq := h.flip 7 6 (by decide)
  rw [A.seven,A.six,A.r,A.s] at eq
  field_simp at eq
  have plane : (u+1)*z^2 - (u^3+u^2+2*u+1)*z + u^3 = 0 := by
    linear_combination eq
  refine ⟨u,2*(u+1)*z - (u^3+u^2+2*u+1),?_,u0,fun bad => A.up (by rw [bad];ring)⟩
  linear_combination 4*(u+1) * plane

end OrbitStep

theorem Conjectures.CenterManuscripts.MazurThirteenModel : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P = 13 → ∃ x y : ℚ, y^2 = x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1 ∧ x ≠ 0 ∧ x ≠ (-1)) := by
  intro E _ P ho
  exact (OrbitStep.chain ho (by decide)).thirteen
