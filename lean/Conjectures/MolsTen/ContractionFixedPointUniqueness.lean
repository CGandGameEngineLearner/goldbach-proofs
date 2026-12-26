import Mathlib

theorem Conjectures.MolsTen.ContractionFixedPointUniqueness : (∀ (f : ℝ → ℝ) (k a b : ℝ), 0 ≤ k → k < 1 → (∀ x y, |f x - f y| ≤ k * |x - y|) → f a = a → f b = b → a = b) := by
  intro f k a b _ hk h ha hb
  have e := h a b
  rw [ha,hb] at e
  by_contra hn
  exact (not_lt_of_ge e) (by simpa using mul_lt_mul_of_pos_right hk (abs_pos.mpr (sub_ne_zero.mpr hn)))
