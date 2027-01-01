import Mathlib

theorem Conjectures.Goldbach.AlpogeSquarefreeReflectedZeroHalfOdd : (∀ p q N : ℕ,
  p.Prime → q.Prime → 2 < p → p < q → N = 2 * p * q →
  Odd (N / 2) ∧ Even N ∧ N % 4 = 2 ∧ ¬ 4 ∣ N) := by
  intro p q N hp hq hp2 hpq hN
  obtain ⟨a, ha⟩ : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ : Odd q := hq.odd_of_ne_two (by omega)
  subst hN
  have hform : 2 * p * q = 2 * (2 * (2 * a * b + a + b) + 1) := by
    rw [ha, hb]; ring
  refine ⟨⟨2 * a * b + a + b, by omega⟩, ⟨2 * (2 * a * b + a + b) + 1, by omega⟩, by omega, by omega⟩
