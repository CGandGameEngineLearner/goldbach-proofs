import Mathlib

theorem Conjectures.MolsTen.VickreyTruthfulness : ∀ (v m b : ℝ), (if b > m then v - m else 0) ≤ (if v > m then v - m else 0) := by
  intro v m b
  by_cases hv : v > m <;> by_cases hb : b > m <;> simp [hv, hb] <;> linarith
