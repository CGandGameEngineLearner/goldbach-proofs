import Mathlib

private theorem kernel_two_by_two {K : Type} [Field K] (a b c d : K) :
    (∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ a*x + b*y = 0 ∧ c*x + d*y = 0) ↔ a*d-b*c = 0 := by
  constructor
  · rintro ⟨x, y, hx | hy, h, k⟩
    · apply (mul_eq_zero.mp (show (a*d-b*c)*x = 0 by linear_combination d*h - b*k)).resolve_right hx
    · apply (mul_eq_zero.mp (show (a*d-b*c)*y = 0 by linear_combination a*k - c*h)).resolve_right hy
  · intro h
    by_cases hb : b = 0
    · by_cases ha : a = 0
      · by_cases hd : d = 0
        · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hb], by simp [hd]⟩
        exact ⟨d, -c, Or.inl hd, by simp [ha,hb], by ring⟩
      exact ⟨-b, a, Or.inr ha, by ring, by linear_combination h⟩
    exact ⟨-b, a, Or.inl (neg_ne_zero.mpr hb), by ring, by linear_combination h⟩

theorem Conjectures.CenterManuscripts.NodeQuadraticTest : (by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] (a b c : K), ((∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ 2*a*x+b*y=0 ∧ b*x+2*c*y=0) ↔ 4*a*c-b^2=0)) := by
  intro K _ _ a b c
  rw [kernel_two_by_two (2*a) b b (2*c)]
  ring_nf
