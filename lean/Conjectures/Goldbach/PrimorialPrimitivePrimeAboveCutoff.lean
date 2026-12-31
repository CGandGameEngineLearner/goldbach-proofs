import Mathlib

theorem Conjectures.Goldbach.PrimorialPrimitivePrimeAboveCutoff : (∀ y p : ℕ,
  5 ≤ y → Nat.Prime p →
  p < ∏ q ∈ (Finset.Icc 2 y).filter Nat.Prime, q →
  Nat.Coprime p (∏ q ∈ (Finset.Icc 2 y).filter Nat.Prime, q) →
  y < p ∧ y + 1 ≤ p ∧ Odd p ∧ 3 ≤ p ∧ p % 2 = 1 ∧
  ¬ p ∣ ∏ q ∈ (Finset.Icc 2 y).filter Nat.Prime, q ∧
  (∀ l : ℕ, Nat.Prime l → l ≤ y → ¬ l ∣ p ∧ Nat.Coprime p l ∧ l < p) ∧
  ¬ 2 ∣ p ∧ ¬ 3 ∣ p ∧ ¬ 5 ∣ p ∧
  Nat.Coprime p 2 ∧ Nat.Coprime p 3 ∧ Nat.Coprime p 5 ∧
  2 ∣ ∏ q ∈ (Finset.Icc 2 y).filter Nat.Prime, q ∧
  30 ∣ ∏ q ∈ (Finset.Icc 2 y).filter Nat.Prime, q ∧
  Even (∏ q ∈ (Finset.Icc 2 y).filter Nat.Prime, q)) := by
  intro y p h u b c
  have f (l : ℕ) (v : Nat.Prime l) (a : l ≤ y) : l ∣ ∏ q ∈ (Finset.Icc 2 y).filter Nat.Prime, q :=
    Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨v.two_le,a⟩,v⟩)
  have n := u.coprime_iff_not_dvd.mp c
  have r : y < p := by by_contra! e; exact n (f _ u e)
  have g (l : ℕ) (v : Nat.Prime l) (a : l ≤ y) : ¬ l ∣ p ∧ Nat.Coprime p l ∧ l < p :=
    ⟨fun d => by have := (Nat.prime_dvd_prime_iff_eq v u).mp d; omega,(Nat.coprime_primes u v).mpr (by omega),by omega⟩
  have A := g 2 (by decide) (by omega)
  have B := g 3 (by decide) (by omega)
  have C := g 5 (by decide) (by omega)
  have D := f 2 (by decide) (by omega)
  have E := f 3 (by decide) (by omega)
  have F := f 5 (by decide) (by omega)
  exact ⟨r,r,u.odd_of_ne_two (by omega),by omega,by omega,n,g,A.1,B.1,C.1,A.2.1,B.2.1,C.2.1,D,by omega,even_iff_two_dvd.mpr D⟩
