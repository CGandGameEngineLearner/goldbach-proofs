import Mathlib
import Conjectures.Bsd.ClosureDotPort04.Dot1C07PacketQuotient
import Conjectures.Bsd.ClosureDotPort04.Dot1InternalC07LengthBuild
import Conjectures.Bsd.ClosureDotPort04.Dot1InternalC07PolyCore

/-!
Verified DOT-1 reserve batch 04 (3 self-contained v4.36.0 modules):
- Conjectures.Bsd.ClosureDotPort04.Dot1C07PacketQuotient
- Conjectures.Bsd.ClosureDotPort04.Dot1InternalC07LengthBuild
- Conjectures.Bsd.ClosureDotPort04.Dot1InternalC07PolyCore
-/

theorem Conjectures.Bsd.ClosureDotPort04 (n : ℕ) : 6 ∣ n ^ 3 + 11 * n := by
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases h : n % 6 <;> simp [Nat.dvd_iff_mod_eq_zero, pow_succ, Nat.mul_mod, Nat.add_mod, h]
