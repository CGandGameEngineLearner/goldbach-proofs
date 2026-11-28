import Mathlib

private theorem prime_cases_mod_six {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5 := by
  by_cases hp₂ : p = 2
  · exact Or.inl hp₂
  by_cases hp₃ : p = 3
  · exact Or.inr (Or.inl hp₃)
  have h₂ : p % 2 ≠ 0 := fun h => hp₂
    (((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have h₃ : p % 3 ≠ 0 := fun h => hp₃
    (((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  omega

theorem Conjectures.Cuts.Task763de5f85b2797f6b7a9f994 : (have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); ∀ (x2 : ℕ), (1 : ℕ) ≤ x2 → ((∃ (x4 : ℕ) (x5 : ℕ), x1 x4 ∧ x1 x5 ∧ x4 + x5 = (6 : ℕ) * x2 + (4 : ℕ)) ↔ x1 ((6 : ℕ) * x2 + (1 : ℕ)) ∨ ∃ (x4 : ℕ) (x5 : ℕ), x4 + x5 + (1 : ℕ) = x2 ∧ x1 ((6 : ℕ) * x4 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * x5 + (5 : ℕ)))) := by
  dsimp only
  intro s hs
  constructor
  · rintro ⟨p, q, hp, hq, hsum⟩
    by_cases hp₃ : p = 3
    · left
      have h : 6 * s + 1 = q := by omega
      simpa only [h] using hq
    by_cases hq₃ : q = 3
    · left
      have h : 6 * s + 1 = p := by omega
      simpa only [h] using hp
    obtain ⟨hp₅, hq₅⟩ : p % 6 = 5 ∧ q % 6 = 5 := by
      rcases prime_cases_mod_six hp.1 with h | h | h | h <;>
        rcases prime_cases_mod_six hq.1 with h' | h' | h' | h' <;> omega
    have hp_eq : 6 * (p / 6) + 5 = p := by omega
    have hq_eq : 6 * (q / 6) + 5 = q := by omega
    right
    refine ⟨p / 6, q / 6, by omega, ?_, ?_⟩
    · simpa only [hp_eq] using hp
    · simpa only [hq_eq] using hq
  · rintro (h | ⟨u, v, huv, hu, hv⟩)
    · refine ⟨3, 6 * s + 1, ⟨by decide, ?_⟩, h, by omega⟩
      change (5 : ℕ).primeFactorsList.length ≤ 2
      rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5)]
      decide
    · exact ⟨6 * u + 5, 6 * v + 5, hu, hv, by omega⟩
