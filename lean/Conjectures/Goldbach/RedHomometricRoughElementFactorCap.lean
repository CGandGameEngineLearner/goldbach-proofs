import Mathlib

theorem Conjectures.Goldbach.RedHomometricRoughElementFactorCap : (∀ N x : ℕ,
  Even N → 1024 ≤ N → 1 < x → N ≤ 3 * x → 3 * x ≤ 2 * N →
  N < x.minFac ^ 10 →
  Odd x ∧ Odd (N - x) ∧ Nat.Prime x.minFac ∧ 3 ≤ x.minFac ∧
  x.minFac ∣ x ∧ x.minFac ≤ x ∧ x < N ∧ N - x < N ∧
  N ≤ 3 * (N - x) ∧ 3 * (N - x) ≤ 2 * N ∧ x + (N - x) = N ∧
  1 ≤ x.primeFactorsList.length ∧ x.primeFactorsList.length ≤ 9 ∧
  x.minFac ^ x.primeFactorsList.length ≤ x ∧
  x.primeFactorsList.prod = x ∧
  (∀ l : ℕ, l ∈ x.primeFactorsList →
    Nat.Prime l ∧ Odd l ∧ 3 ≤ l ∧ x.minFac ≤ l ∧ l ∣ x) ∧
  ¬ 2 ∣ x ∧ ¬ 2 ∣ N - x ∧ Nat.Coprime x 2 ∧ Nat.Coprime (N - x) 2 ∧
  (Nat.Coprime x.minFac (N - x) ∨ x.minFac ∣ N) ∧
  x % 2 = 1 ∧ (N - x) % 2 = 1) := by
  intro N x e a b c d h
  rw [even_iff_two_dvd] at e
  have m := Nat.minFac_prime (by omega : x ≠ 1)
  have w := Nat.minFac_dvd x
  have r : 3 ≤ x.minFac := by by_contra! y; have := Nat.pow_le_pow_left (show x.minFac ≤ 2 by omega) 10; omega
  have t : ¬ 2 ∣ x := fun v => by have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) v; omega
  have y : ¬ 2 ∣ N-x := by omega
  have prod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  have bound (l : List ℕ) (hl : ∀ t ∈ l, x.minFac ≤ t) : x.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.length_cons,pow_succ',List.prod_cons]
      exact Nat.mul_le_mul (hl t (by simp)) (ih fun r hr => hl r (by simp [hr]))
  have z := bound x.primeFactorsList fun t ht => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ht).two_le (Nat.dvd_of_mem_primeFactorsList ht)
  rw [prod] at z
  have D : Nat.Coprime x.minFac (N-x) ∨ x.minFac ∣ N := by
    by_cases k : x.minFac ∣ N-x
    · right; have := dvd_add w k; rwa [Nat.add_sub_of_le (by omega : x ≤ N)] at this
    · exact Or.inl (m.coprime_iff_not_dvd.mpr k)
  refine ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),m,r,w,Nat.le_of_dvd (by omega) w,by omega,by omega,by omega,by omega,by omega,?_,?_,z,prod,?_,t,y,(Nat.prime_two.coprime_iff_not_dvd.mpr t).symm,(Nat.prime_two.coprime_iff_not_dvd.mpr y).symm,D,by omega,by omega⟩
  · by_contra! l; rw [List.length_eq_zero_iff.mp (show x.primeFactorsList.length = 0 by omega),List.prod_nil] at prod; omega
  · by_contra! l; have := (Nat.pow_le_pow_right m.pos (show 10 ≤ x.primeFactorsList.length by omega)).trans z; omega
  · intro l hl
    have v := Nat.prime_of_mem_primeFactorsList hl
    have k := Nat.dvd_of_mem_primeFactorsList hl
    have i := Nat.minFac_le_of_dvd v.two_le k
    exact ⟨v,v.odd_of_ne_two (by omega),by omega,i,k⟩
