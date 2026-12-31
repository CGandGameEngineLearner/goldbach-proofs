import Mathlib

theorem Conjectures.Goldbach.LegendreComplementSquarefreeFactorCap : (∀ N p : ℕ,
  Even N → 16 ≤ N → Nat.Prime p → Odd p → 1 < N - p →
  Squarefree (N - p) →
  (∀ l : ℕ, Nat.Prime l → l ∣ N - p → N < l ^ 4) →
  Odd (N - p) ∧ 3 ≤ N - p ∧ p < N ∧ N - p < N ∧ p + (N - p) = N ∧
  Nat.Prime (N - p).minFac ∧ 3 ≤ (N - p).minFac ∧
  (N - p).minFac ∣ N - p ∧ N < (N - p).minFac ^ 4 ∧
  1 ≤ (N - p).primeFactorsList.length ∧
  (N - p).primeFactorsList.length ≤ 3 ∧
  (N - p).minFac ^ (N - p).primeFactorsList.length ≤ N - p ∧
  (N - p).primeFactorsList.prod = N - p ∧
  List.Nodup (N - p).primeFactorsList ∧
  (∀ l : ℕ, l ∈ (N - p).primeFactorsList →
    Nat.Prime l ∧ Odd l ∧ 3 ≤ l ∧ (N - p).minFac ≤ l ∧
    l ∣ N - p ∧ N < l ^ 4) ∧
  ¬ 2 ∣ N - p ∧ Nat.Coprime (N - p) 2 ∧
  (Nat.Coprime p (N - p) ∨ p ∣ N) ∧ (¬ p ∣ N - p ∨ p ∣ N) ∧
  p % 2 = 1 ∧ (N - p) % 2 = 1) := by
  intro N p e a u b c d h
  rw [Nat.odd_iff] at b
  rw [even_iff_two_dvd] at e
  have i := u.two_le
  have t : ¬ 2 ∣ N-p := by omega
  have m := Nat.minFac_prime (by omega : N-p ≠ 1)
  have w := Nat.minFac_dvd (N-p)
  have r := h _ m w
  have f (l : ℕ) (v : Nat.Prime l) (y : l ∣ N-p) : Odd l ∧ 3 ≤ l := by
    have x : l ≠ 2 := fun z => by rw [z] at y; contradiction
    have := v.two_le
    exact ⟨v.odd_of_ne_two x,by omega⟩
  have prod := Nat.prod_primeFactorsList (by omega : N-p ≠ 0)
  have bound (l : List ℕ) (hl : ∀ t ∈ l, (N-p).minFac ≤ t) : (N-p).minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.length_cons,pow_succ',List.prod_cons]
      exact Nat.mul_le_mul (hl t (by simp)) (ih fun r hr => hl r (by simp [hr]))
  have z := bound (N-p).primeFactorsList fun t ht => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ht).two_le (Nat.dvd_of_mem_primeFactorsList ht)
  rw [prod] at z
  have D : ¬ p ∣ N-p ∨ p ∣ N := by
    by_cases k : p ∣ N-p
    · right; have := dvd_add (dvd_refl p) k; rwa [Nat.add_sub_of_le (by omega : p ≤ N)] at this
    · exact Or.inl k
  refine ⟨Nat.odd_iff.mpr (by omega),by omega,by omega,by omega,by omega,m,(f _ m w).2,w,r,?_,?_,z,prod,?_,?_,t,(Nat.prime_two.coprime_iff_not_dvd.mpr t).symm,D.imp_left u.coprime_iff_not_dvd.mpr,D,b,by omega⟩
  · by_contra! l; rw [List.length_eq_zero_iff.mp (show (N-p).primeFactorsList.length = 0 by omega),List.prod_nil] at prod; omega
  · by_contra! l; have := (Nat.pow_le_pow_right m.pos (show 4 ≤ (N-p).primeFactorsList.length by omega)).trans z; omega
  · exact (Nat.squarefree_iff_nodup_primeFactorsList (by omega : N-p ≠ 0)).mp d
  · intro l hl
    have v := Nat.prime_of_mem_primeFactorsList hl
    have k := Nat.dvd_of_mem_primeFactorsList hl
    exact ⟨v,(f _ v k).1,(f _ v k).2,Nat.minFac_le_of_dvd v.two_le k,k,h _ v k⟩
