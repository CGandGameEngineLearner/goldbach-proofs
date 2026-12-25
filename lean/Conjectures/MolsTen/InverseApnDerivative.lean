import Mathlib

theorem Conjectures.MolsTen.InverseApnDerivative : ∀ (K : Type) [Field K] (a x y : K), a ≠ 0 → x ≠ 0 → x + a ≠ 0 → y ≠ 0 → y + a ≠ 0 → (x + a)⁻¹ - x⁻¹ = (y + a)⁻¹ - y⁻¹ → x = y ∨ x + y = -a := by
  intro K _ a x y ha hx hxa hy hya h
  have hform : ∀ u : K, u ≠ 0 → u + a ≠ 0 →
      (u + a)⁻¹ - u⁻¹ = -a * (u * (u + a))⁻¹ := by
    intro u hu hua
    field_simp
    ring
  rw [hform x hx hxa, hform y hy hya] at h
  have hinv : (x * (x + a))⁻¹ = (y * (y + a))⁻¹ := by
    exact mul_left_cancel₀ (neg_ne_zero.mpr ha) h
  have hprod : x * (x + a) = y * (y + a) := inv_inj.mp hinv
  have hfact : (x - y) * (x + y + a) = 0 := by
    linear_combination hprod
  rcases mul_eq_zero.mp hfact with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · right
    have : x + y = -a := eq_neg_of_add_eq_zero_left h1
    exact this
