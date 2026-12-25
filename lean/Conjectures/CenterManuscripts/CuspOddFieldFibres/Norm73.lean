import Mathlib

/-! The constant case: no c in O_K with c | D^2 and c = 151 mod 219 when [K:Q] is odd.
Norms are reduced modulo 73 via determinants of multiplication matrices. -/

open Module NumberField

namespace COF

theorem norm_congr73 {K : Type*} [Field K] [NumberField K] (x w : 𝓞 K) :
    ((Algebra.norm ℤ (x + 73 * w) : ℤ) : ZMod 73) = ((Algebra.norm ℤ x : ℤ) : ZMod 73) := by
  classical
  let b := RingOfIntegers.basis K
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b]
  rw [← eq_intCast (Int.castRingHom (ZMod 73)), ← eq_intCast (Int.castRingHom (ZMod 73)),
    RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  have h73 : (73 : 𝓞 K) = algebraMap ℤ (𝓞 K) 73 := by simp
  rw [map_add, map_mul, h73, AlgHom.commutes]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply]
  simp only [smul_eq_mul, map_add, map_mul, eq_intCast, Int.cast_ofNat]
  rw [show (73 : ZMod 73) = 0 from rfl, zero_mul, add_zero]

theorem zmod73_pow36 (a : ℕ) (s : ZMod 73) (hs : s = 1 ∨ s = -1) (n : ℕ) (hn : Odd n)
    (h : s * 2 ^ a = 5 ^ n) : False := by
  have h1 : (s * 2 ^ a) ^ 36 = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm a, pow_mul]
    have h236 : (2 : ZMod 73) ^ 36 = 1 := by decide
    rw [h236, one_pow]
    rcases hs with rfl | rfl <;> decide
  have h2 : ((5 : ZMod 73) ^ n) ^ 36 = -1 := by
    obtain ⟨k, rfl⟩ := hn
    rw [← pow_mul, show (2 * k + 1) * 36 = 72 * k + 36 by ring, pow_add, pow_mul]
    have : (5 : ZMod 73) ^ 72 = 1 := by decide
    rw [this, one_pow, one_mul]; decide
  rw [h, h2] at h1
  exact absurd h1 (by decide)

theorem no_const_solution {K : Type*} [Field K] [NumberField K] (hK : Odd (finrank ℚ K))
    (c c' z : 𝓞 K) (e : ℕ) (hcc : c * c' = (2 * 3 ^ (12 * (e + 1))) ^ 2)
    (hz : c = 151 + 219 * z) : False := by
  have hcop : IsCoprime c 3 := ⟨1, -(50 + 73 * z), by rw [hz]; ring⟩
  have hdvd4 : c ∣ 4 := by
    have h1 : c ∣ 4 * 3 ^ (24 * (e + 1)) := ⟨c', by rw [hcc]; ring⟩
    exact (hcop.pow_right (n := 24 * (e + 1))).dvd_of_dvd_mul_right h1
  have hn : Algebra.norm ℤ c ∣ 2 ^ (2 * finrank ℚ K) := by
    have := map_dvd (Algebra.norm ℤ) hdvd4
    have h4 : (4 : 𝓞 K) = algebraMap ℤ (𝓞 K) 4 := by simp
    rw [h4, Algebra.norm_algebraMap, RingOfIntegers.rank] at this
    rw [pow_mul]; simpa using this
  have hab : (Algebra.norm ℤ c).natAbs ∣ 2 ^ (2 * finrank ℚ K) := by
    have := Int.natAbs_dvd_natAbs.mpr hn
    simpa using this
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hab
  have hcong : ((Algebra.norm ℤ c : ℤ) : ZMod 73) = 5 ^ finrank ℚ K := by
    have : c = 151 + 73 * (3 * z) := by rw [hz]; ring
    rw [this, norm_congr73]
    have h151 : (151 : 𝓞 K) = algebraMap ℤ (𝓞 K) 151 := by simp
    rw [h151, Algebra.norm_algebraMap, RingOfIntegers.rank]
    push_cast
    rfl
  rcases Int.natAbs_eq (Algebra.norm ℤ c) with h | h
  · rw [h, ha] at hcong
    exact zmod73_pow36 a 1 (Or.inl rfl) _ hK (by rw [one_mul]; exact_mod_cast hcong)
  · rw [h, ha] at hcong
    exact zmod73_pow36 a (-1) (Or.inr rfl) _ hK (by rw [← hcong]; push_cast; ring)

end COF
