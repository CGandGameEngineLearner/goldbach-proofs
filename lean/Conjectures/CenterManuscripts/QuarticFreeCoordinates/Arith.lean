import Mathlib

/-!
Arithmetic for quartic-free-coordinates: a rational number whose square is an
integer is an integer, and the pairing `(u+v)^2+u` is injective when the first
argument is natural, the second a nonnegative rational, and the value matches a
natural pair.
-/

namespace QFC

theorem rat_int_of_sq {y : ℚ} {n : ℤ} (h : y ^ 2 = n) : ∃ k : ℤ, y = k := by
  have hd : (y ^ 2).den = 1 := by rw [h]; simp
  rw [Rat.den_pow] at hd
  have h1 : y.den = 1 := by
    have hp := y.den_pos
    nlinarith
  exact ⟨y.num, (Rat.intCast_num_of_den_eq_one h1).symm⟩

theorem nat_pair_inj {a c d : ℤ} (k : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hak : a ≤ k) (h : k ^ 2 + a = (c + d) ^ 2 + c) : k = c + d := by
  rcases lt_trichotomy k (c + d) with hl | he | hg
  · exfalso
    have h1 : k + 1 ≤ c + d := hl
    nlinarith
  · exact he
  · exfalso
    have h1 : c + d + 1 ≤ k := hg
    nlinarith

theorem pair_inj {a c d : ℕ} {x : ℚ} (hx : 0 ≤ x)
    (h : ((a : ℚ) + x) ^ 2 + a = ((c : ℚ) + d) ^ 2 + c) : a = c ∧ x = d := by
  obtain ⟨k, hk⟩ := rat_int_of_sq (y := (a : ℚ) + x)
    (n := ((c : ℤ) + d) ^ 2 + c - a) (by push_cast; linarith)
  have hak : (a : ℤ) ≤ k := by
    have : (a : ℚ) ≤ k := by rw [← hk]; linarith
    exact_mod_cast this
  have hz : k ^ 2 + (a : ℤ) = ((c : ℤ) + d) ^ 2 + c := by
    have : (k : ℚ) ^ 2 + a = ((c : ℚ) + d) ^ 2 + c := by rw [← hk]; exact h
    exact_mod_cast this
  have hkc := nat_pair_inj k (by positivity) (by positivity) (by positivity) hak hz
  have hac : (a : ℤ) = c := by rw [hkc] at hz; linarith
  have hac' : a = c := by exact_mod_cast hac
  refine ⟨hac', ?_⟩
  have hq : (k : ℚ) = (c : ℚ) + d := by exact_mod_cast hkc
  have hq2 : (a : ℚ) = c := by exact_mod_cast hac'
  linarith

end QFC
