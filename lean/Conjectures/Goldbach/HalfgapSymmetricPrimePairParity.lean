import Mathlib

theorem Conjectures.Goldbach.HalfgapSymmetricPrimePairParity : (∀ m K u v d c : ℕ,
  256 ≤ m → K ^ 2 ≤ m → m < (K + 1) ^ 2 →
  (Odd m → c = 1) → (Even m → c = 2) → d = u * v + c →
  Nat.Prime u → Nat.Prime v →
  K < 4 * u → 3 * u ≤ K → K < 2 * v → 3 * v ≤ 2 * K →
  d < m → Nat.Prime (m - d) → Nat.Prime (m + d) →
  16 ≤ K ∧ 5 ≤ u ∧ u < v ∧ Nat.Coprime u v ∧
  Odd u ∧ Odd v ∧ Odd (u * v) ∧ ¬ 3 ∣ u ∧ ¬ 3 ∣ v ∧
  K ^ 2 < 8 * (u * v) ∧ 9 * (u * v) ≤ 2 * K ^ 2 ∧
  (m - d) + (m + d) = 2 * m ∧ (m + d) - (m - d) = 2 * d ∧
  (m - d) * (m + d) = m ^ 2 - d ^ 2 ∧
  Odd (m - d) ∧ Odd (m + d) ∧ Nat.Coprime (m - d) (m + d) ∧
  m - d < m ∧ m < m + d) := by
  intro m K u v d c hm hKle hmlt hcOdd hcEven hd hu hv hKu huK hKv hvK hdm hp1 hp2
  have hK16 : 16 ≤ K := by
    by_contra h
    push_neg at h
    nlinarith
  have hu5 : 5 ≤ u := by omega
  have hv9 : 9 ≤ v := by omega
  have huv : u < v := by omega
  have hcop : Nat.Coprime u v :=
    (Nat.coprime_primes hu hv).mpr (by omega)
  have huodd : Odd u := hu.odd_of_ne_two (by omega)
  have hvodd : Odd v := hv.odd_of_ne_two (by omega)
  have huvodd : Odd (u * v) := huodd.mul hvodd
  have h3u : ¬ 3 ∣ u := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq (by norm_num) hu).mp h
    omega
  have h3v : ¬ 3 ∣ v := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq (by norm_num) hv).mp h
    omega
  have hbound1 : K ^ 2 < 8 * (u * v) := by
    have h := mul_lt_mul'' hKu hKv
    nlinarith
  have hbound2 : 9 * (u * v) ≤ 2 * K ^ 2 := by
    have h := Nat.mul_le_mul huK hvK
    nlinarith
  have hdpos : 0 < d := by
    rw [hd]
    have h : 0 < u * v := Nat.mul_pos hu.pos hv.pos
    omega
  have hprod : (m - d) * (m + d) = m ^ 2 - d ^ 2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hdm.le
    simp only [Nat.add_sub_cancel_left]
    have h : (d + t) ^ 2 = t * (d + t + d) + d ^ 2 := by ring
    omega
  have hpar : Odd (m - d) ∧ Odd (m + d) := by
    rcases Nat.even_or_odd m with hmE | hmO
    · have hc : c = 2 := hcEven hmE
      have hdodd : Odd d := by
        rw [hd, hc]
        exact huvodd.add_even (by decide)
      refine ⟨?_, hmE.add_odd hdodd⟩
      obtain ⟨a, ha⟩ := hmE
      obtain ⟨b, hb⟩ := hdodd
      exact ⟨a - b - 1, by omega⟩
    · have hc : c = 1 := hcOdd hmO
      have hdeven : Even d := by
        rw [hd, hc]
        exact huvodd.add_odd (by decide)
      refine ⟨?_, hmO.add_even hdeven⟩
      obtain ⟨a, ha⟩ := hmO
      obtain ⟨b, hb⟩ := hdeven
      exact ⟨a - b, by omega⟩
  have hcop2 : Nat.Coprime (m - d) (m + d) :=
    (Nat.coprime_primes hp1 hp2).mpr (by omega)
  exact ⟨hK16, hu5, huv, hcop, huodd, hvodd, huvodd, h3u, h3v,
    hbound1, hbound2, by omega, by omega, hprod,
    hpar.1, hpar.2, hcop2, by omega, by omega⟩
