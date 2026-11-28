import Mathlib

theorem Conjectures.Cuts.Task763de5f85b2797f6b7a9f994 : (have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); ∀ (x2 : ℕ), (1 : ℕ) ≤ x2 → ((∃ (x4 : ℕ) (x5 : ℕ), x1 x4 ∧ x1 x5 ∧ x4 + x5 = (6 : ℕ) * x2 + (4 : ℕ)) ↔ x1 ((6 : ℕ) * x2 + (1 : ℕ)) ∨ ∃ (x4 : ℕ) (x5 : ℕ), x4 + x5 + (1 : ℕ) = x2 ∧ x1 ((6 : ℕ) * x4 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * x5 + (5 : ℕ)))) := by
  let chen (n : ℕ) := n.Prime ∧ (n+2).primeFactorsList.length ≤ 2
  change ∀ s : ℕ, 1 ≤ s → ((∃ p q, chen p ∧ chen q ∧ p + q = 6*s+4) ↔
    chen (6*s+1) ∨ ∃ a b, a+b+1=s ∧ chen (6*a+5) ∧ chen (6*b+5))
  intro s hs
  have evenPrime (p : ℕ) (hp : chen p) (hd : 2 ∣ p) : p = 2 := by
    exact ((Nat.dvd_prime_two_le hp.1 (by decide : 2 ≤ 2)).mp hd).symm
  have threePrime (p : ℕ) (hp : chen p) (hd : 3 ∣ p) : p = 3 := by
    exact ((Nat.dvd_prime_two_le hp.1 (by decide : 2 ≤ 3)).mp hd).symm
  constructor
  · rintro ⟨p, q, hp, hq, hsum⟩
    by_cases hp3 : p = 3
    · left
      have h : q = 6*s+1 := by omega
      rw [← h]; exact hq
    by_cases hq3 : q = 3
    · left
      have h : p = 6*s+1 := by omega
      rw [← h]; exact hp
    have oddp : ¬ 2 ∣ p := by
      intro hd
      have hp2 := evenPrime p hp hd
      have hq2 := evenPrime q hq (by omega)
      omega
    have oddq : ¬ 2 ∣ q := by omega
    have h3p : ¬ 3 ∣ p := fun hd => hp3 (threePrime p hp hd)
    have h3q : ¬ 3 ∣ q := fun hd => hq3 (threePrime q hq hd)
    have cls (n : ℕ) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
        n % 6 = 1 ∨ n % 6 = 5 := by
      have hb := Nat.mod_lt n (by decide : 0 < 6)
      interval_cases h : n % 6 <;> omega
    rcases cls p oddp h3p with hp1 | hp5 <;>
      rcases cls q oddq h3q with hq1 | hq5
    all_goals try omega
    right
    refine ⟨p/6, q/6, by omega, ?_, ?_⟩
    · have h : p = 6*(p/6)+5 := by omega
      rw [← h]; exact hp
    · have h : q = 6*(q/6)+5 := by omega
      rw [← h]; exact hq
  · rintro (h | ⟨a,b,hab,ha,hb⟩)
    · exact ⟨3, 6*s+1, by decide, h, by omega⟩
    · exact ⟨6*a+5, 6*b+5, ha, hb, by omega⟩
