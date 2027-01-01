import Mathlib

theorem Conjectures.Goldbach.AlpogeSixqTriplePrimeOdd : (∀ q : ℕ,
  q.Prime → 5 ≤ q →
  Odd (3 * q) ∧ 15 ≤ 3 * q ∧ ¬ 2 ∣ (3 * q)) := by
  intro q hp hq
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨⟨3*k+1, by omega⟩, by omega, by rintro ⟨t, ht⟩; omega⟩
