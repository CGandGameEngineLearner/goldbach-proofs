import Mathlib

theorem Conjectures.MolsTen.TrustRegionCauchyDecreaseBound : ∀ (G B t Δ : ℝ), 0 ≤ G → 0 ≤ B → 0 ≤ t → t ≤ Δ → B * Δ ≤ G → t * G / 2 ≤ t * G - t ^ 2 * B / 2 ∧ t * G - t ^ 2 * B / 2 ≤ t * G := by
  intro G B t Δ hG hB ht htΔ hBD
  have htB : t * B ≤ G := by
    have h1 : t * B ≤ Δ * B := mul_le_mul_of_nonneg_right htΔ hB
    have h2 : Δ * B = B * Δ := by ring
    linarith
  have h1 : t ^ 2 * B ≤ t * G := by
    have h := mul_le_mul_of_nonneg_left htB ht
    have heq : t ^ 2 * B = t * (t * B) := by ring
    linarith
  have h2 : 0 ≤ t ^ 2 * B := mul_nonneg (pow_nonneg ht 2) hB
  constructor <;> linarith
