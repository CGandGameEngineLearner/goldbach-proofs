import Mathlib

theorem Conjectures.Goldbach.RomanovMajorityShiftResidue : (∀ N m p a : ℕ, Even N → 3 ∣ N → 0 < m → m < N →
  Odd m → 3 ∣ m → Nat.Prime p → m = p + 2 ^ (a + 1) →
  m % 6 = 3 ∧ p < m ∧ 2 ^ (a + 1) < m ∧
  m - p = 2 ^ (a + 1) ∧
  Nat.Coprime p (2 ^ (a + 1)) ∧ ¬ p ∣ 2 ^ (a + 1) ∧
  Nat.Coprime p m ∧ ¬ p ∣ m ∧
  Nat.Coprime m (2 ^ (a + 1)) ∧
  Nat.Coprime p 3 ∧ Nat.Coprime p 2 ∧
  ∀ r : ℕ, Nat.Prime r → r ∣ m → r ≠ p ∧ r ≠ 2) := by
  intro N m p a _hN _h3N _hmpos _hmN hodd h3m hp hm
  have ht2 : 2 ≤ 2 ^ (a + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hteven : Even (2 ^ (a + 1)) := ⟨2 ^ a, by rw [pow_succ']; ring⟩
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨s, hs⟩ := hteven
  have hpodd : Odd p := ⟨k - s, by omega⟩
  have hnot2m : ¬ 2 ∣ m := by
    intro h
    obtain ⟨j, hj⟩ := h
    omega
  have hmod6 : m % 6 = 3 := by
    obtain ⟨j, hj⟩ := h3m
    omega
  have hplt : p < m := by omega
  have htlt : 2 ^ (a + 1) < m := by omega
  have hsub : m - p = 2 ^ (a + 1) := by omega
  have hnotp2 : ¬ p ∣ 2 := by
    intro h
    have hcase := (Nat.dvd_prime Nat.prime_two).mp h
    rcases hcase with h1 | h2
    · omega
    · omega
  have hnotpt : ¬ p ∣ 2 ^ (a + 1) := by
    intro h
    exact hnotp2 (hp.dvd_of_dvd_pow h)
  have hcopt : Nat.Coprime p (2 ^ (a + 1)) :=
    hp.coprime_iff_not_dvd.mpr hnotpt
  have hnotpm : ¬ p ∣ m := by
    intro h
    have h1 : p ∣ m - p := Nat.dvd_sub h (dvd_refl p)
    rw [hsub] at h1
    exact hnotpt h1
  have hcopm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnotpm
  have hcopm2 : Nat.Coprime m 2 := by
    have hgcd : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
    have hcase := (Nat.dvd_prime Nat.prime_two).mp hgcd
    rcases hcase with h1 | h2
    · exact h1
    · exfalso
      apply hnot2m
      rw [← h2]
      exact Nat.gcd_dvd_left m 2
  have hcopmt : Nat.Coprime m (2 ^ (a + 1)) := hcopm2.pow_right _
  have hnotp3 : ¬ p ∣ 3 := by
    intro h
    have hp3 : Nat.Prime 3 := by norm_num
    have hcase := (Nat.dvd_prime hp3).mp h
    rcases hcase with h1 | h2
    · omega
    · have h3t : 3 ∣ 2 ^ (a + 1) := by
        have h3p : 3 ∣ p := by
          rw [← h2]
        have h1 : 3 ∣ m - p := Nat.dvd_sub h3m h3p
        rwa [hsub] at h1
      have h32 : 3 ∣ 2 := hp3.dvd_of_dvd_pow h3t
      omega
  have hcop3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr hnotp3
  have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hnotp2
  refine ⟨hmod6, hplt, htlt, hsub, hcopt, hnotpt, hcopm, hnotpm, hcopmt,
    hcop3, hcop2, ?_⟩
  intro r _hr hrm
  constructor
  · intro hrp
    apply hnotpm
    rw [← hrp]
    exact hrm
  · intro hr2
    apply hnot2m
    rw [← hr2]
    exact hrm
