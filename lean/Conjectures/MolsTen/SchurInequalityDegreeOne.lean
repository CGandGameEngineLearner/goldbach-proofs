import Mathlib

theorem Conjectures.MolsTen.SchurInequalityDegreeOne : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c := by
  have aux : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
      x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y ≤
        x ^ 3 + y ^ 3 + z ^ 3 + 3 * x * y * z := by
    intro x y z hz hzy hyx
    have h1 : (0 : ℝ) ≤ y - z := sub_nonneg.mpr hzy
    have h2 : (0 : ℝ) ≤ x - y := sub_nonneg.mpr hyx
    have heq : x ^ 3 + y ^ 3 + z ^ 3 + 3 * x * y * z -
        (x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z + z ^ 2 * x + z ^ 2 * y) =
        (y - z) ^ 2 * z + (x - y) ^ 2 * z + (y - z) * (x - y) * z +
          2 * (y - z) * (x - y) ^ 2 + (x - y) ^ 3 := by ring
    have hpos : 0 ≤ (y - z) ^ 2 * z + (x - y) ^ 2 * z + (y - z) * (x - y) * z +
        2 * (y - z) * (x - y) ^ 2 + (x - y) ^ 3 := by positivity
    linarith [heq ▸ hpos]
  intro a b c ha hb hc
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · have h := aux c b a ha hab hbc
      ring_nf at h ⊢
      linarith
    · rcases le_total a c with hac | hca
      · have h := aux b c a ha hac hcb
        ring_nf at h ⊢
        linarith
      · have h := aux b a c hc hca hab
        ring_nf at h ⊢
        linarith
  · rcases le_total a c with hac | hca
    · have h := aux c a b hb hba hac
      ring_nf at h ⊢
      linarith
    · rcases le_total b c with hbc | hcb
      · have h := aux a c b hb hbc hca
        ring_nf at h ⊢
        linarith
      · have h := aux a b c hc hcb hba
        ring_nf at h ⊢
        linarith
