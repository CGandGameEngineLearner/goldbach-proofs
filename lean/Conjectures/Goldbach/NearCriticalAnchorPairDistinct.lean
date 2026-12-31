import Mathlib

theorem Conjectures.Goldbach.NearCriticalAnchorPairDistinct : (∀ X N p q : ℕ,
  16 ≤ X → X ≤ N → N < 2 * X → Even N →
  3 ≤ p → p ≤ ⌈Real.log (X : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 2⌉₊ → p < N → Nat.Prime p → Nat.Prime (N - p) →
  3 ≤ q → q ≤ ⌈Real.log (X : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 2⌉₊ → q < N → Nat.Prime q → Nat.Prime (N - q) → p ≠ q →
  Odd p ∧ Odd q ∧ Odd (N - p) ∧ Odd (N - q) ∧ Even (p + q) ∧
  N - p ≠ N - q ∧ p + (N - p) = N ∧ q + (N - q) = N ∧
  (p < q ↔ N - q < N - p) ∧ (p ∣ N ↔ p = N - p) ∧ (q ∣ N ↔ q = N - q) ∧
  (p = N - p ∨ Nat.Coprime p (N - p)) ∧
  (q = N - q ∨ Nat.Coprime q (N - q)) ∧ ¬ (p = N - p ∧ q = N - q)) := by
  intro X N p q hX hXN hNX hEven hp3 _hpH hpN hp hp' hq3 _hqH hqN hq hq' hpq
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hodd_p
  obtain ⟨b, hb⟩ := hodd_q
  obtain ⟨c, hc⟩ := hEven
  have hodd_p' : Odd (N - p) := ⟨c - a - 1, by omega⟩
  have hodd_q' : Odd (N - q) := ⟨c - b - 1, by omega⟩
  have hdvd_p : p ∣ N ↔ p = N - p := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h
      have hd : p ∣ N - p := ⟨k - 1, by rw [hk, mul_tsub, mul_one]⟩
      rcases hp'.eq_one_or_self_of_dvd p hd with h1 | h1
      · omega
      · exact h1
    · intro h
      exact ⟨2, by omega⟩
  have hdvd_q : q ∣ N ↔ q = N - q := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h
      have hd : q ∣ N - q := ⟨k - 1, by rw [hk, mul_tsub, mul_one]⟩
      rcases hq'.eq_one_or_self_of_dvd q hd with h1 | h1
      · omega
      · exact h1
    · intro h
      exact ⟨2, by omega⟩
  have hcop_p : p = N - p ∨ Nat.Coprime p (N - p) := by
    by_cases h : p = N - p
    · exact Or.inl h
    · exact Or.inr ((Nat.coprime_primes hp hp').mpr h)
  have hcop_q : q = N - q ∨ Nat.Coprime q (N - q) := by
    by_cases h : q = N - q
    · exact Or.inl h
    · exact Or.inr ((Nat.coprime_primes hq hq').mpr h)
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hodd_p', hodd_q', ⟨a + b + 1, by omega⟩, by omega, by omega,
    by omega, by omega, hdvd_p, hdvd_q, hcop_p, hcop_q, ?_⟩
  rintro ⟨h1, h2⟩
  exact hpq (by omega)
