import Mathlib

theorem Conjectures.Goldbach.CentralRoughEarlyBoxResidualPrimeLock : (∀ N u v w p : ℕ,
  64 ≤ N → Even N → Nat.Prime u → Nat.Prime v → Nat.Prime w →
  u < v → v < w → N < u ^ 5 → u ^ 4 ≤ N →
  N ^ 5 < (u * v) ^ 12 → (u * v) ^ 2 ≤ N → Nat.Coprime (u * v) N →
  N < 3 * (u * v * w) → 3 * (u * v * w) < 2 * N →
  Nat.Prime p → p = N - u * v * w →
  N < 3 * p ∧ 3 * p < 2 * N ∧ p + u * v * w = N ∧
  w < p ∧ u * v < p ∧ p ≠ u ∧ p ≠ v ∧ p ≠ w ∧
  Nat.Coprime p (u * v * w) ∧ ¬ p ∣ u * v * w ∧ ¬ w ∣ p ∧ ¬ p ∣ w ∧
  (∀ t : ℕ, Nat.Prime t → t ∣ u * v * w → t ≠ p ∧ t < p) ∧
  (u * v) ^ 2 < p ^ 2 ∧ w ^ 2 < p ^ 2 ∧
  u * v * w < 2 * p ∧ p < 2 * (u * v * w)) := by
  intro N u v w p hN _heven pu pv pw huv hvw _h5 _h4 _h12 hsq hcop
    hlo hhi pp hp_eq
  have hu2 : 2 ≤ u := pu.two_le
  have hv3 : 3 ≤ v := by omega
  have hw2 : 2 ≤ w := pw.two_le
  have hp2 : 2 ≤ p := pp.two_le
  have huv6 : 6 ≤ u * v := by
    calc 6 = 2 * 3 := by norm_num
    _ ≤ u * v := Nat.mul_le_mul hu2 hv3
  have hxN : u * v * w < N := by omega
  have hpsum : p + u * v * w = N := by omega
  have hN3p : N < 3 * p := by omega
  have h3p2N : 3 * p < 2 * N := by omega
  have hx2p : u * v * w < 2 * p := by omega
  have hp2x : p < 2 * (u * v * w) := by omega
  have h6w : 6 * w ≤ u * v * w := by
    calc 6 * w ≤ (u * v) * w := Nat.mul_le_mul_right w huv6
    _ = u * v * w := rfl
  have hwp : w < p := by omega
  have h6uv : 6 * (u * v) ≤ N := by
    have h1 : 6 * (u * v) ≤ (u * v) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right (u * v) huv6
    omega
  have huvp : u * v < p := by omega
  have hup : u < p := by omega
  have hvp : v < p := by omega
  have hpu : p ≠ u := by
    intro h
    have huN : u ∣ N := ⟨1 + v * w, by rw [← hpsum, ← h]; ring⟩
    have hcop_u : Nat.Coprime u N :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right u v) hcop
    have hu1 : u ∣ 1 := hcop_u ▸ Nat.dvd_gcd (dvd_refl u) huN
    have : u = 1 := Nat.dvd_one.mp hu1
    omega
  have hpv : p ≠ v := by
    intro h
    have hvN : v ∣ N := ⟨1 + u * w, by rw [← hpsum, ← h]; ring⟩
    have hcop_v : Nat.Coprime v N :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_left v u) hcop
    have hv1 : v ∣ 1 := hcop_v ▸ Nat.dvd_gcd (dvd_refl v) hvN
    have : v = 1 := Nat.dvd_one.mp hv1
    omega
  have hpw : p ≠ w := by
    intro h
    have hlt : (u * v) * p < 2 * p := by
      have := hx2p
      rw [← h] at this
      exact this
    have hge : 6 * p ≤ (u * v) * p := Nat.mul_le_mul_right p huv6
    omega
  have hnotdvd : ¬ p ∣ u * v * w := by
    intro hd
    rcases (Nat.Prime.dvd_mul pp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul pp).mp h with h1 | h1
      · exact hpu ((Nat.prime_dvd_prime_iff_eq pp pu).mp h1)
      · exact hpv ((Nat.prime_dvd_prime_iff_eq pp pv).mp h1)
    · exact hpw ((Nat.prime_dvd_prime_iff_eq pp pw).mp h)
  have hcop_p : Nat.Coprime p (u * v * w) :=
    (Nat.Prime.coprime_iff_not_dvd pp).mpr hnotdvd
  have hnot_wp : ¬ w ∣ p := by
    intro hd
    rcases pp.eq_one_or_self_of_dvd w hd with h | h <;> omega
  have hnot_pw : ¬ p ∣ w := by
    intro hd
    rcases pw.eq_one_or_self_of_dvd p hd with h | h <;> omega
  have ht_all : ∀ t : ℕ, Nat.Prime t → t ∣ u * v * w → t ≠ p ∧ t < p := by
    intro t _pt hd
    have htle : t ≤ w := by
      rcases (Nat.Prime.dvd_mul _pt).mp hd with h | h
      · rcases (Nat.Prime.dvd_mul _pt).mp h with h1 | h1
        · have := Nat.le_of_dvd (by omega : 0 < u) h1
          omega
        · have := Nat.le_of_dvd (by omega : 0 < v) h1
          omega
      · exact Nat.le_of_dvd (by omega : 0 < w) h
    constructor <;> omega
  have hsq1 : (u * v) ^ 2 < p ^ 2 := by
    apply pow_lt_pow_left₀ huvp (Nat.zero_le _)
    norm_num
  have hsq2 : w ^ 2 < p ^ 2 := by
    apply pow_lt_pow_left₀ hwp (Nat.zero_le _)
    norm_num
  exact ⟨hN3p, h3p2N, hpsum, hwp, huvp, hpu, hpv, hpw, hcop_p, hnotdvd,
    hnot_wp, hnot_pw, ht_all, hsq1, hsq2, hx2p, hp2x⟩
