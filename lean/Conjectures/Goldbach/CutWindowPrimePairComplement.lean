import Mathlib

theorem Conjectures.Goldbach.CutWindowPrimePairComplement : (∀ N p : ℕ,
  Even N → 12 ≤ N → Nat.Prime p →
  N ≤ 4 * p → 4 * p ≤ 3 * N → Nat.Prime (N - p) →
  p < N ∧ N - p < N ∧ p + (N - p) = N ∧
  N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
  N ≤ 4 * (N - p) ∧ 4 * (N - p) ≤ 3 * N ∧
  2 < p ∧ 2 < N - p ∧ Odd p ∧ Odd (N - p) ∧
  p % 2 = 1 ∧ (N - p) % 2 = 1 ∧
  Nat.Prime p ∧ Nat.Prime (N - p) ∧
  (p ≤ N - p ∨ N - p ≤ p) ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ p → t = p) ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ N - p → t = N - p)) := by
  intro N p hEven hN hp h1 h2 hq
  have hp2 : 2 < p := by omega
  have hq2 : 2 < N - p := by
    have hge : 2 ≤ N - p := hq.two_le
    omega
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hqOdd : Odd (N - p) := hq.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hpOdd
  obtain ⟨b, hb⟩ := hqOdd
  refine ⟨by omega, by omega, by omega, h1, h2, by omega, by omega, hp2, hq2,
    ⟨a, ha⟩, ⟨b, hb⟩, by omega, by omega, hp, hq, by omega, ?_, ?_⟩
  · intro t ht htd
    rcases hp.eq_one_or_self_of_dvd t htd with h | h
    · have hge : 2 ≤ t := ht.two_le
      omega
    · exact h
  · intro t ht htd
    rcases hq.eq_one_or_self_of_dvd t htd with h | h
    · have hge : 2 ≤ t := ht.two_le
      omega
    · exact h
