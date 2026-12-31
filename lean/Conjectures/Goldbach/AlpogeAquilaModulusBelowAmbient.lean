import Mathlib

theorem Conjectures.Goldbach.AlpogeAquilaModulusBelowAmbient : (∀ d n N : ℕ,
  d ∣ n → 1 ≤ n → n < N →
  d ≤ n ∧ d < N ∧ 0 < d) := by
  intro d n N hd hn hN
  have h1 : d ≤ n := Nat.le_of_dvd (by omega) hd
  have h2 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp at hd
      omega
    · exact h
  exact ⟨h1, by omega, h2⟩
