import Mathlib

theorem Conjectures.CenterManuscripts.SectionNodeTangent : (by
  classical
  exact ∀ (K : Type) [Field K] (a b c d : K), ((∀ x y : K, a*x = c*y → b*x = d*y → x = 0 ∧ y = 0) ↔ a*d-b*c ≠ 0)) := by
  intro K _ a b c d
  constructor
  · intro h he
    have ad := sub_eq_zero.mp he
    have u := h c a (mul_comm _ _) (by rw [←ad, mul_comm d a])
    have v := h d b (by rw [ad, mul_comm c b]) (mul_comm _ _)
    have w := h 1 0 (by rw [u.2, u.1, zero_mul, zero_mul])
      (by rw [v.2, v.1, zero_mul, zero_mul])
    exact one_ne_zero w.1
  · intro det x y hx hy
    constructor
    · apply (mul_eq_zero.mp (show (a*d-b*c)*x = 0 from by
        linear_combination d * hx - c * hy)).resolve_left det
    · apply (mul_eq_zero.mp (show (a*d-b*c)*y = 0 from by
        linear_combination b * hx - a * hy)).resolve_left det
