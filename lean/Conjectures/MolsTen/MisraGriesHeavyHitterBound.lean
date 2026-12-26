import Mathlib

theorem Conjectures.MolsTen.MisraGriesHeavyHitterBound : ∀ (n : ℕ) (c : Fin n → ℝ) (k d N : ℝ), (∀ i, 0 ≤ c i) → 0 < k + 1 → ∑ i, c i + (k + 1) * d = N → (k + 1) * d ≤ N ∧ d ≤ N / (k + 1) := by
  intro n c k d N hc hk hsum
  have hnn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc i
  constructor
  · linarith
  · rw [le_div_iff₀ hk]
    have hcomm : d * (k + 1) = (k + 1) * d := mul_comm _ _
    linarith
