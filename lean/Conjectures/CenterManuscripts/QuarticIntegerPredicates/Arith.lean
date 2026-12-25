import Mathlib

/-!
Arithmetic for quartic-integer-predicates: if `q` lies in the localization of the
integers at 146 and `5 q + r` is an integer `N`, then `q` is an integer `m` and
`N = 5 m + r`.
-/

namespace QIP

theorem five_dvd_of_mul_pow {a : ℤ} (j : ℕ) (h : (5 : ℤ) ∣ a * 146 ^ j) : (5 : ℤ) ∣ a := by
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  rcases hp.dvd_or_dvd h with h1 | h1
  · exact h1
  · exfalso
    have h2 := hp.dvd_of_dvd_pow h1
    norm_num at h2

theorem int_of_five_mul {q : ℚ} (hq : ∃ z : ℤ, ∃ k : ℕ, q = (z : ℚ) / 146 ^ k) {N r : ℤ}
    (h : (N : ℚ) = 5 * q + r) : ∃ m : ℤ, q = m ∧ N = 5 * m + r := by
  obtain ⟨z, j, rfl⟩ := hq
  have hpos : (146 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hz : ((N - r) * 146 ^ j : ℤ) = 5 * z := by
    have : ((N : ℚ) - r) * 146 ^ j = 5 * z := by
      rw [h]; field_simp; ring
    exact_mod_cast this
  have h5 : (5 : ℤ) ∣ N - r := five_dvd_of_mul_pow j ⟨z, hz⟩
  obtain ⟨m, hm⟩ := h5
  refine ⟨m, ?_, by linarith⟩
  have hq : ((N : ℚ) - r) = 5 * m := by exact_mod_cast hm
  linarith

end QIP
