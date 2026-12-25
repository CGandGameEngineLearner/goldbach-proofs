import Mathlib

theorem Conjectures.MolsTen.QuadraticPlanarFunction : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ c d e a : K, c ≠ 0 → a ≠ 0 → Function.Bijective (fun x => (c * (x + a) ^ 2 + d * (x + a) + e) - (c * x ^ 2 + d * x + e)) := by
  intro K _ h2 c d e a hc ha
  have hden : 2 * c * a ≠ 0 := mul_ne_zero (mul_ne_zero h2 hc) ha
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun y => (y - c * a ^ 2 - d * a) / (2 * c * a), ?_, ?_⟩
  · intro x
    show ((c * (x + a) ^ 2 + d * (x + a) + e) - (c * x ^ 2 + d * x + e) - c * a ^ 2 - d * a) / (2 * c * a) = x
    field_simp
    ring
  · intro y
    show (c * ((y - c * a ^ 2 - d * a) / (2 * c * a) + a) ^ 2 + d * ((y - c * a ^ 2 - d * a) / (2 * c * a) + a) + e) - (c * ((y - c * a ^ 2 - d * a) / (2 * c * a)) ^ 2 + d * ((y - c * a ^ 2 - d * a) / (2 * c * a)) + e) = y
    field_simp
    ring
