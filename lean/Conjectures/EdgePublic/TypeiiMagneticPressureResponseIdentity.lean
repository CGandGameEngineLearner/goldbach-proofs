import Mathlib

theorem Conjectures.EdgePublic.TypeiiMagneticPressureResponseIdentity : (by
  classical
  exact (∀ (a b K M P u v A B C : ℝ) (W h : ℝ → ℝ),
  let flux := fun r : ℝ => 2 * Real.pi / (b * r^2)
  let m := K + M
  0 < a → 0 < b → 0 < m →
  W a = K + M / 2 + P → a * u = -M + 2 * P →
  HasDerivAt W u a → HasDerivAt (deriv W) v a →
  4 * A + 2 * B = v → 2 * C = u / a →
  DifferentiableAt ℝ h (flux a) →
  (∀ᶠ r in nhds a, 2 * Real.pi * h (flux r) = W r - r * deriv W r / 2) →
  m = 2 * Real.pi * h (flux a) ∧
    a^2 * (A + B) / m - a^2 * ((B + C) / 2) / m =
      flux a / h (flux a) * deriv h (flux a))) := by
  classical
  intro a b K M P u v A B C W h flux m ha hb hm hW hu hd hd2 hv hc hh hnear
  have hp : 0 < Real.pi := Real.pi_pos
  have h0 : 2 * Real.pi * h (flux a) = W a - a * deriv W a / 2 :=
    hnear.self_of_nhds
  rw [hd.deriv] at h0
  have he : m = 2 * Real.pi * h (flux a) := by
    dsimp only [m]
    linarith
  refine ⟨he, ?_⟩
  have hh0 : h (flux a) ≠ 0 := by
    intro hq
    rw [hq, mul_zero] at he
    exact hm.ne' he
  have hf : HasDerivAt flux (-2 * flux a / a) a := by
    have ht := (hasDerivAt_const a (2 * Real.pi)).div (((hasDerivAt_id' a).pow 2).const_mul b) (by change b * a ^ 2 ≠ 0; positivity)
    convert ht using 1
    dsimp [flux]
    field_simp
    <;> ring
  have hleft := (hh.hasDerivAt.comp a hf).const_mul (2 * Real.pi)
  have hright := hd.sub (((hasDerivAt_id' a).mul hd2).div_const 2)
  have hEq := hleft.unique (hright.congr_of_eventuallyEq hnear)
  rw [hd.deriv] at hEq
  have hm1 : a * (a*v-u) = 4 * (2*Real.pi) * flux a * deriv h (flux a) := by
    field_simp at hEq
    linarith only [hEq]
  have hm2 : a^2 * (4*A+2*B-2*C) = a * (a*v-u) := by
    rw [hv,hc]
    field_simp
    <;> ring
  rw [he]
  field_simp
  <;> linarith only [hm2,hm1]