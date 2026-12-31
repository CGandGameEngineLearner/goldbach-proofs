import Mathlib

theorem Conjectures.Goldbach.SixStepShiftedTargetResidueSeparation : (∀ X n : ℕ,
  12 ≤ X → X < n → n ≤ 2 * X → Even n → ¬ 3 ∣ n →
  Even (n - 6) ∧ Even (n + 6) ∧
  ¬ 3 ∣ n - 6 ∧ ¬ 3 ∣ n + 6 ∧
  X - 6 < n - 6 ∧ 6 < n - 6 ∧ n - 6 < n ∧ n < n + 6 ∧
  n + 6 ≤ 2 * X + 6 ∧ (n - 6) + 6 = n ∧ (n + 6) - (n - 6) = 12 ∧
  (n - 6) % 6 = n % 6 ∧ (n + 6) % 6 = n % 6 ∧
  (n % 6 = 2 ∨ n % 6 = 4) ∧
  ((n - 6) % 6 = 2 ∨ (n - 6) % 6 = 4) ∧
  ((n + 6) % 6 = 2 ∨ (n + 6) % 6 = 4) ∧
  Nat.Coprime n 3 ∧ Nat.Coprime (n - 6) 3 ∧ Nat.Coprime (n + 6) 3 ∧
  Nat.gcd n 6 = 2 ∧ Nat.gcd (n - 6) 6 = 2 ∧ Nat.gcd (n + 6) 6 = 2 ∧
  (∀ q : ℕ, Nat.Prime q → q ∣ n → q ≠ 3 ∧ (q = 2 ∨ 5 ≤ q) ∧ q ≤ n)) := by
  intro X n a b c d e
  rw [even_iff_two_dvd] at d
  have t (x : ℕ) (r : 2 ∣ x) (s : ¬ 3 ∣ x) : Nat.Coprime x 3 ∧ Nat.gcd x 6 = 2 := by
    refine ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr s).symm,?_⟩
    rw [Nat.gcd_comm,Nat.gcd_rec]
    have h : x % 6 = 2 ∨ x % 6 = 4 := by omega
    rcases h with h | h <;> rw [h] <;> decide
  obtain ⟨A,B⟩ := t n d e
  obtain ⟨C,D⟩ := t (n-6) (by omega) (by omega)
  obtain ⟨E,F⟩ := t (n+6) (by omega) (by omega)
  simp only [even_iff_two_dvd]
  repeat' apply And.intro
  all_goals first | assumption | omega | skip
  intro q u v
  have := u.two_le
  have y : q ≠ 4 := by intro h; rw [h] at u; revert u; decide
  have z : q ≠ 3 := by intro h; rw [h] at v; contradiction
  exact ⟨z,by omega,Nat.le_of_dvd (by omega) v⟩
