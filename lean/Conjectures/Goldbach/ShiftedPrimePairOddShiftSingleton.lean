import Mathlib

theorem Conjectures.Goldbach.ShiftedPrimePairOddShiftSingleton : (∀ N h : ℕ, Odd h →
  (Finset.range (N + 1)).filter
      (fun p => Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h)) =
    if 2 + h ≤ N ∧ Nat.Prime (2 + h) then {2} else ∅) := by
  intro N h hh
  obtain ⟨k, hk⟩ := hh
  have hhpos : 0 < h := by omega
  have key : ∀ p : ℕ, Nat.Prime p → Nat.Prime (p + h) → p = 2 := by
    intro p hp hph
    by_contra hp2
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    have heven : Even (p + h) := hpodd.add_odd ⟨k, hk⟩
    have hne : p + h ≠ 2 := by
      have hple := hp.two_le
      omega
    have hodd : Odd (p + h) := hph.odd_of_ne_two hne
    obtain ⟨b, hb⟩ := hodd
    obtain ⟨c, hc⟩ := heven
    omega
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hc : 2 + h ≤ N ∧ Nat.Prime (2 + h)
  · rw [if_pos hc]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨-, hp, -, hph⟩
      exact key p hp hph
    · intro hp2
      subst hp2
      have hc1 := hc.1
      exact ⟨by omega, Nat.prime_two, hc.1, hc.2⟩
  · rw [if_neg hc]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨-, hp, hle, hph⟩
    apply hc
    have hp2 := key p hp hph
    subst hp2
    exact ⟨hle, hph⟩
