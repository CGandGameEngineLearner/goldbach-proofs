import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Collatz.SyracuseFiftyFiveClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 55 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 2)) ∧ (n % 256 = 183 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 4 < n)) := by
  intro n _
  constructor
  · intro hr
    have hn : n = 256 * (n / 256) + 55 := by
      simpa only [hr] using (Nat.div_add_mod n 256).symm
    rw [hn]
    simp only [Nat.odd_iff]
    repeat' apply And.intro
    all_goals omega
  · intro hr
    have hn : n = 256 * (n / 256) + 183 := by
      simpa only [hr] using (Nat.div_add_mod n 256).symm
    rw [hn]
    simp only [Nat.odd_iff]
    repeat' apply And.intro
    all_goals omega
