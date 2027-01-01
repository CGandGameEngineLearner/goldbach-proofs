import Mathlib

theorem Conjectures.Goldbach.QuadraticFiberCollisionClass : (∀ N q x y : ℕ,
  Nat.Prime q → x ≤ N → y ≤ N → x*(N-x) % q = y*(N-y) % q →
  x % q = y % q ∨ (x+y) % q = N % q) := by
  intro N q x y hq hx hy h
  haveI : Fact q.Prime := ⟨hq⟩
  have hcast : (x : ZMod q) * ((N : ZMod q) - x) = (y : ZMod q) * ((N : ZMod q) - y) := by
    have h1 : ((x*(N-x) : ℕ) : ZMod q) = ((y*(N-y) : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ q).mpr h
    rw [Nat.cast_mul, Nat.cast_sub hx, Nat.cast_mul, Nat.cast_sub hy] at h1
    exact h1
  have hfac : ((x : ZMod q) - y) * ((N : ZMod q) - x - y) = 0 := by linear_combination hcast
  rcases mul_eq_zero.mp hfac with h2 | h2
  · left
    exact (ZMod.natCast_eq_natCast_iff x y q).mp (sub_eq_zero.mp h2)
  · right
    have h3 : ((x+y : ℕ) : ZMod q) = (N : ZMod q) := by
      push_cast
      linear_combination -h2
    exact (ZMod.natCast_eq_natCast_iff (x+y) N q).mp h3
