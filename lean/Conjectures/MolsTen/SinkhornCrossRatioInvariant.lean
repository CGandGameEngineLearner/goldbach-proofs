import Mathlib

theorem Conjectures.MolsTen.SinkhornCrossRatioInvariant : ∀ (n : ℕ) (a : Fin n → Fin n → ℝ) (r c : Fin n → ℝ) (i k j l : Fin n), (∀ x y, a x y ≠ 0) → (∀ x, r x ≠ 0) → (∀ x, c x ≠ 0) → (r i * c j * a i j) * (r k * c l * a k l) / ((r i * c l * a i l) * (r k * c j * a k j)) = a i j * a k l / (a i l * a k j) := by
  intro n a r c i k j l ha hr hc
  rw [div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hr i) (hc l)) (ha i l))
      (mul_ne_zero (mul_ne_zero (hr k) (hc j)) (ha k j)))
    (mul_ne_zero (ha i l) (ha k j))]
  ring
