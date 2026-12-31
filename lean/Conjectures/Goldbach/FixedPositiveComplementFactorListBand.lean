import Mathlib

theorem Conjectures.Goldbach.FixedPositiveComplementFactorListBand : (∀ N p : ℕ,
  Even N → 12 ≤ N → Nat.Prime p → p < N → N ≤ 3 * p → 3 * p ≤ 2 * N →
  Odd p ∧ Odd (N - p) ∧ 3 ≤ p ∧ 4 ≤ N - p ∧ N - p < N ∧
  N ≤ 3 * (N - p) ∧ 3 * (N - p) ≤ 2 * N ∧ p + (N - p) = N ∧
  1 ≤ (N - p).primeFactorsList.length ∧
  3 ^ (N - p).primeFactorsList.length ≤ N - p ∧
  (N - p).primeFactorsList.prod = N - p ∧
  (∀ l : ℕ, l ∈ (N - p).primeFactorsList →
    Nat.Prime l ∧ Odd l ∧ 3 ≤ l ∧ l ∣ N - p) ∧
  ¬ 2 ∣ N - p ∧ Nat.Coprime (N - p) 2 ∧
  (Nat.Coprime p (N - p) ∨ N = 2 * p) ∧
  (¬ p ∣ N - p ∨ N = 2 * p) ∧
  p % 2 = 1 ∧ (N - p) % 2 = 1) := by
  intro N p en hn hp h a b
  rw [Nat.even_iff] at en
  have o := hp.eq_two_or_odd.resolve_left (by omega)
  have nt : ¬ 2 ∣ N-p := by omega
  have pp := Nat.prod_primeFactorsList (show N-p ≠ 0 by omega)
  have fs : ∀ l ∈ (N-p).primeFactorsList, Nat.Prime l ∧ Odd l ∧ 3 ≤ l ∧ l ∣ N-p := by
    intro l hl
    have hd := Nat.dvd_of_mem_primeFactorsList hl
    have hpr := Nat.prime_of_mem_primeFactorsList hl
    have ho := hpr.eq_two_or_odd.resolve_left (by rintro rfl; contradiction)
    have ht := hpr.two_le
    exact ⟨hpr,Nat.odd_iff.mpr ho,by omega,hd⟩
  have aux : ∀ L : List ℕ, (∀ l ∈ L, 3 ≤ l) → 3^L.length ≤ L.prod := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      intro hh
      rw [List.length_cons, pow_succ',List.prod_cons]
      exact Nat.mul_le_mul (hh x (by simp)) (ih fun l hl => hh l (by simp [hl]))
  have nd : ¬ p ∣ N-p ∨ N = 2*p := by
    by_cases hv : p ∣ N-p
    · obtain ⟨k,hk⟩ := hv
      have : k ≤ 2 := by nlinarith [show p + p*k = N by omega]
      interval_cases k <;> simp_all <;> omega
    exact Or.inl hv
  rw [Nat.odd_iff,Nat.odd_iff,hp.coprime_iff_not_dvd]
  refine ⟨o,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,pp,fs,nt,
    (Nat.prime_two.coprime_iff_not_dvd.mpr nt).symm,nd,nd,o,by omega⟩
  · by_contra! hc
    have hz : (N-p).primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hz,List.prod_nil] at pp
    omega
  · exact (aux _ fun l hl => (fs l hl).2.2.1).trans_eq pp
