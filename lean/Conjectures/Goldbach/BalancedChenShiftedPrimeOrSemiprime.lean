import Mathlib

theorem Conjectures.Goldbach.BalancedChenShiftedPrimeOrSemiprime : (by
  classical
  exact ∀ p : ℕ, Nat.Prime p →
    ((p + 2).primeFactorsList.length ≤ 2 ↔
      Nat.Prime (p + 2) ∨ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ p + 2 = r * s)) := by
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  constructor
  · intro hlen
    have hprod : (p + 2).primeFactorsList.prod = p + 2 :=
      Nat.prod_primeFactorsList (by omega)
    obtain ⟨l, hl⟩ : ∃ l, (p + 2).primeFactorsList = l := ⟨_, rfl⟩
    rw [hl] at hlen hprod
    cases l with
    | nil =>
      simp only [List.prod_nil] at hprod
      omega
    | cons r l =>
      cases l with
      | nil =>
        simp at hprod
        have hrp : Nat.Prime r :=
          Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        left
        rw [← hprod]
        exact hrp
      | cons s l =>
        cases l with
        | nil =>
          simp at hprod
          have hrp : Nat.Prime r :=
            Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
          have hsp : Nat.Prime s :=
            Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
          right
          exact ⟨r, s, hrp, hsp, hprod.symm⟩
        | cons t l =>
          simp at hlen
  · intro h
    rcases h with hprime | ⟨r, s, hr, hs, hrs⟩
    · rw [Nat.primeFactorsList_prime hprime]
      simp
    · rw [hrs]
      have hr0 : r ≠ 0 := by
        have := hr.two_le
        omega
      have hs0 : s ≠ 0 := by
        have := hs.two_le
        omega
      have hperm := Nat.perm_primeFactorsList_mul hr0 hs0
      have hlen := hperm.length_eq
      rw [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hs] at hlen
      simp at hlen
      omega
