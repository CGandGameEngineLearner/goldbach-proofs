import Mathlib

theorem Conjectures.Yuziyi.QuadrupletModThree : (by
      exact ∀ q : ℕ, Nat.Prime q → Nat.Prime (q + 2) → Nat.Prime (q + 6) →
        Nat.Prime (q + 8) → q % 3 = 2) := by
  intro q hq hq2 hq6 hq8
  have hc : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hc with h | h | h
  · have hd : 3 ∣ q := by omega
    rcases hq.eq_one_or_self_of_dvd 3 hd with h31 | h3q
    · norm_num at h31
    · subst h3q
      norm_num at hq6
  · have hd : 3 ∣ q + 2 := by omega
    rcases hq2.eq_one_or_self_of_dvd 3 hd with h31 | h3q
    · norm_num at h31
    · have hq1 : q = 1 := by omega
      subst hq1
      norm_num at hq
  · exact h
