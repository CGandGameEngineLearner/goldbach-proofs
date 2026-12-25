import Mathlib

theorem Conjectures.MolsTen.ApnCubicDerivative : ∀ (K : Type) [Field K] (a x y z : K), (3 : K) ≠ 0 → a ≠ 0 → (x + a) ^ 3 - x ^ 3 = (y + a) ^ 3 - y ^ 3 → (x + a) ^ 3 - x ^ 3 = (z + a) ^ 3 - z ^ 3 → x = y ∨ x = z ∨ y = z := by
  intro K _ a x y z h3 ha hxy hxz
  have hpair : ∀ u v : K, (u + a) ^ 3 - u ^ 3 = (v + a) ^ 3 - v ^ 3 →
      u = v ∨ u + v = -a := by
    intro u v h
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hfact : (u - v) * (3 * a * (u + v + a)) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp hfact with h1 | h1
      · exact absurd (sub_eq_zero.mp h1) huv
      · have h3a : (3 : K) * a ≠ 0 := mul_ne_zero h3 ha
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 h3a
        · exact eq_neg_of_add_eq_zero_left h2
  rcases hpair x y hxy with h | h
  · exact Or.inl h
  · rcases hpair x z hxz with h' | h'
    · exact Or.inr (Or.inl h')
    · refine Or.inr (Or.inr ?_)
      apply add_left_cancel (a := x)
      rw [h, h']
