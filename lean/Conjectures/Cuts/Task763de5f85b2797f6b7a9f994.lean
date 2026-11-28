import Mathlib

theorem Conjectures.Cuts.Task763de5f85b2797f6b7a9f994 : (have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); ∀ (x2 : ℕ), (1 : ℕ) ≤ x2 → ((∃ (x4 : ℕ) (x5 : ℕ), x1 x4 ∧ x1 x5 ∧ x4 + x5 = (6 : ℕ) * x2 + (4 : ℕ)) ↔ x1 ((6 : ℕ) * x2 + (1 : ℕ)) ∨ ∃ (x4 : ℕ) (x5 : ℕ), x4 + x5 + (1 : ℕ) = x2 ∧ x1 ((6 : ℕ) * x4 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * x5 + (5 : ℕ)))) := by
  have prime_ne_factor {p d : ℕ} (hp : Nat.Prime p) (hd : d ≠ 1)
      (hne : p ≠ d) : ¬ d ∣ p := by
    intro h
    exact hne ((hp.eq_one_or_self_of_dvd d h).resolve_left hd).symm
  have prime_residue {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      p % 6 = 1 ∨ p % 6 = 5 := by
    have hOdd : p % 2 ≠ 0 := fun h =>
      prime_ne_factor hp (by decide : 2 ≠ 1) h2 (Nat.dvd_of_mod_eq_zero h)
    have hNotThree : p % 3 ≠ 0 := fun h =>
      prime_ne_factor hp (by decide : 3 ≠ 1) h3 (Nat.dvd_of_mod_eq_zero h)
    omega
  intro Chen s hs
  constructor
  · rintro ⟨p, q, hp, hq, hsum⟩
    by_cases hp3 : p = 3
    · left
      obtain rfl : q = 6 * s + 1 := by omega
      exact hq
    by_cases hq3 : q = 3
    · left
      obtain rfl : p = 6 * s + 1 := by omega
      exact hp
    have hp2 : p ≠ 2 := by
      intro h
      have hd : 2 ∣ q := ⟨3 * s + 1, by omega⟩
      rcases hq.1.eq_one_or_self_of_dvd 2 hd with hOne | hSelf <;> omega
    have hq2 : q ≠ 2 := by
      intro h
      have hd : 2 ∣ p := ⟨3 * s + 1, by omega⟩
      rcases hp.1.eq_one_or_self_of_dvd 2 hd with hOne | hSelf <;> omega
    have hResidues : p % 6 = 5 ∧ q % 6 = 5 := by
      rcases prime_residue hp.1 hp2 hp3 with hP | hP <;>
        rcases prime_residue hq.1 hq2 hq3 with hQ | hQ <;> omega
    have hP : 6 * (p / 6) + 5 = p := by omega
    have hQ : 6 * (q / 6) + 5 = q := by omega
    exact Or.inr ⟨p / 6, q / 6, by omega, hP.symm ▸ hp, hQ.symm ▸ hq⟩
  · rintro (h | ⟨i, j, hij, hi, hj⟩)
    · have hThree : Nat.Prime 3 ∧ (3 + 2 : ℕ).primeFactorsList.length ≤ 2 := by
        decide
      exact ⟨3, 6 * s + 1, hThree, h, by omega⟩
    · exact ⟨6 * i + 5, 6 * j + 5, hi, hj, by omega⟩
