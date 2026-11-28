import Mathlib
theorem Conjectures.Cuts.Task763de5f85b2797f6b7a9f994 : have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); ∀ (x2 : ℕ), (1 : ℕ) ≤ x2 → ((∃ (x4 : ℕ) (x5 : ℕ), x1 x4 ∧ x1 x5 ∧ x4 + x5 = (6 : ℕ) * x2 + (4 : ℕ)) ↔ x1 ((6 : ℕ) * x2 + (1 : ℕ)) ∨ ∃ (x4 : ℕ) (x5 : ℕ), x4 + x5 + (1 : ℕ) = x2 ∧ x1 ((6 : ℕ) * x4 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * x5 + (5 : ℕ)))
:= by
  intro chen n hn
  have h3 : chen 3 := by
    refine ⟨by decide, ?_⟩
    change (5:ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5)]
    decide
  have residues (p : ℕ) (hp : chen p) :
      p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5 := by
    have hprime : p.Prime := hp.1
    by_cases h2 : 2 ∣ p
    · exact Or.inl ((Nat.dvd_prime hprime).mp h2 |>.resolve_left (by decide)).symm
    by_cases hd : 3 ∣ p
    · exact Or.inr (Or.inl (((Nat.dvd_prime hprime).mp hd).resolve_left (by decide)).symm)
    rw [Nat.dvd_iff_mod_eq_zero] at h2 hd
    omega
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    by_cases hp3 : p=3
    · left; have h : q=6*n+1 := by omega
      exact h ▸ hq
    by_cases hq3 : q=3
    · left; have h : p=6*n+1 := by omega
      exact h ▸ hp
    have rp := residues p hp
    have rq := residues q hq
    have hp5 : p % 6=5 := by omega
    have hq5 : q % 6=5 := by omega
    refine Or.inr ⟨p/6,q/6,by omega,?_,?_⟩
    · rwa [show 6*(p/6)+5=p by omega]
    · rwa [show 6*(q/6)+5=q by omega]
  · rintro (h|⟨a,b,he,ha,hb⟩)
    · exact ⟨3,6*n+1,h3,h,by omega⟩
    · exact ⟨6*a+5,6*b+5,ha,hb,by omega⟩
