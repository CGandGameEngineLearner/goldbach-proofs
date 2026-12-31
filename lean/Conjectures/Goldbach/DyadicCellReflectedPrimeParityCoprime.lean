import Mathlib

theorem Conjectures.Goldbach.DyadicCellReflectedPrimeParityCoprime : (∀ k j t x : ℕ,
  12 ≤ k → j < 2 ^ (k / 4 - 3) → t < 2 ^ (k - k / 4) →
  x = 2 ^ k / 2 + j * 2 ^ (k - k / 4) + t →
  Nat.Prime x → Nat.Prime (2 ^ k - x) →
  Odd x ∧ Odd (2 ^ k - x) ∧ Odd t ∧ x + (2 ^ k - x) = 2 ^ k ∧
  2 ^ k / 2 < x ∧ 8 * x < 5 * 2 ^ k ∧
  3 * 2 ^ k < 8 * (2 ^ k - x) ∧ 2 * (2 ^ k - x) < 2 ^ k ∧
  x ≠ 2 ^ k - x ∧
  Nat.Coprime x (2 ^ k) ∧ Nat.Coprime (2 ^ k - x) (2 ^ k) ∧
  Nat.Coprime x (2 ^ k - x) ∧ ¬ x ∣ 2 ^ k ∧ ¬ (2 ^ k - x) ∣ 2 ^ k) := by
  intro k j t x hk hj ht hx hpx hpy
  set a := k / 4 with ha_def
  have ha3 : 3 ≤ a := by omega
  have hak : a ≤ k := by omega
  have hHexp : 1 ≤ k - a := by omega
  set m := 2 ^ (k - 3) with hm_def
  set H := 2 ^ (k - a) with hH_def
  set B := 2 ^ (a - 3) with hB_def
  have hBH : B * H = m := by
    show 2 ^ (a - 3) * 2 ^ (k - a) = 2 ^ (k - 3)
    rw [← pow_add]
    congr 1
    omega
  have hn : 2 ^ k = 8 * m := by
    calc 2 ^ k = 2 ^ (k - 3) * 8 := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
          congr 1
          omega
      _ = 8 * m := by rw [hm_def]; ring
  have hhalf : 2 ^ k / 2 = 4 * m := by rw [hn]; omega
  have hm512 : 512 ≤ m := by
    show 512 ≤ 2 ^ (k - 3)
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcell : j * H + t < B * H := by
    calc j * H + t < j * H + H := by omega
      _ = (j + 1) * H := by ring
      _ ≤ B * H := Nat.mul_le_mul hj le_rfl
  have hxlt : x < 5 * m := by rw [hx, hhalf]; omega
  have hxge : 4 * m ≤ x := by rw [hx, hhalf]; omega
  have hxodd : Odd x := hpx.odd_of_ne_two (by omega)
  have hxgt : 4 * m < x := by
    rcases lt_or_eq_of_le hxge with h | h
    · exact h
    · exfalso
      obtain ⟨r, hr⟩ := hxodd
      omega
  have hygt : 3 * m < 2 ^ k - x := by omega
  have hylt : 2 ^ k - x < 4 * m := by omega
  have hyodd : Odd (2 ^ k - x) := hpy.odd_of_ne_two (by omega)
  have hsum : x + (2 ^ k - x) = 2 ^ k := by omega
  have hne : x ≠ 2 ^ k - x := by omega
  have hHeven : Even H := by
    obtain ⟨e, he⟩ : ∃ e, k - a = e + 1 := ⟨k - a - 1, by omega⟩
    show Even (2 ^ (k - a))
    rw [he, pow_succ]
    exact ⟨2 ^ e, by ring⟩
  have htodd : Odd t := by
    have hjH : Even (j * H) := hHeven.mul_left j
    obtain ⟨s, hs⟩ := hjH
    obtain ⟨r, hr⟩ := hxodd
    rw [Nat.odd_iff]
    omega
  have hcopx : Nat.Coprime x (2 ^ k) :=
    ((Nat.coprime_primes hpx Nat.prime_two).mpr (by omega)).pow_right k
  have hcopy : Nat.Coprime (2 ^ k - x) (2 ^ k) :=
    ((Nat.coprime_primes hpy Nat.prime_two).mpr (by omega)).pow_right k
  have hcopxy : Nat.Coprime x (2 ^ k - x) :=
    (Nat.coprime_primes hpx hpy).mpr hne
  have hndx : ¬ x ∣ 2 ^ k := by
    intro hd
    have h1 : x = 1 := Nat.eq_one_of_dvd_coprimes hcopx dvd_rfl hd
    omega
  have hndy : ¬ (2 ^ k - x) ∣ 2 ^ k := by
    intro hd
    have h1 : 2 ^ k - x = 1 := Nat.eq_one_of_dvd_coprimes hcopy dvd_rfl hd
    omega
  refine ⟨hxodd, hyodd, htodd, hsum, by omega, by omega, by omega, by omega,
    hne, hcopx, hcopy, hcopxy, hndx, hndy⟩
