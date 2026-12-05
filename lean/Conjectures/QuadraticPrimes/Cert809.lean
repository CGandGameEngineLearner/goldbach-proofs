import Mathlib

/-- Restores the registered lemma `L-quadratic-primes-cert-809`. -/

theorem Conjectures.QuadraticPrimes.Cert809 :
    ∀ n:ℕ, 809∣n^2+1 ↔ n % 809=318 ∨ n % 809=491 := by
  intro n
  have hkey : (∀ x : ZMod 809, x ^ 2 + 1 = 0 ↔ x = 318 ∨ x = 491) := by
    set_option maxRecDepth 100000 in decide
  have hcast : ((n : ZMod 809) ^ 2 + 1) = ((n ^ 2 + 1 : ℕ) : ZMod 809) := by push_cast; ring
  have hdvd : 809 ∣ n ^ 2 + 1 ↔ ((n : ZMod 809) ^ 2 + 1) = 0 := by
    have hzero : ((0 : ℕ) : ZMod 809) = 0 := by simp
    rw [hcast, ← hzero, ZMod.natCast_eq_natCast_iff]
    exact Nat.modEq_zero_iff_dvd.symm
  have hbr : ∀ r : ℕ, r < 809 → ((n : ZMod 809) = (r : ZMod 809) ↔ n % 809 = r) := by
    intro r hr
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr]
  rw [hdvd, hkey]
  constructor
  · rintro (h | h)
    · left; exact (hbr 318 (by norm_num)).mp (by simpa using h)
    · right; exact (hbr 491 (by norm_num)).mp (by simpa using h)
  · rintro (h | h)
    · left; exact (hbr 318 (by norm_num)).mpr h
    · right; exact (hbr 491 (by norm_num)).mpr h
