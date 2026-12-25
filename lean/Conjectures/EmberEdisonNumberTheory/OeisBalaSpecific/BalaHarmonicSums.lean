import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Oeis.Bala

/-- Reduction modulo `p` of the harmonic sum over nonzero residue classes. -/
theorem inversePowerSum_mod_prime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (∑ x : (ZMod p)ˣ, ((↑(x⁻¹) : ZMod p) ^ n)) =
      if p - 1 ∣ n then -1 else 0 := by
  calc
    (∑ x : (ZMod p)ˣ, ((↑(x⁻¹) : ZMod p) ^ n)) =
        ∑ x : (ZMod p)ˣ, ((↑x : ZMod p) ^ n) :=
      Equiv.sum_comp (Equiv.inv ((ZMod p)ˣ)) (fun x : (ZMod p)ˣ => (x : ZMod p) ^ n)
    _ = _ := by
      simpa only [Units.val_pow_eq_pow_val, ZMod.card] using
        FiniteField.sum_pow_units (ZMod p) n

/-- The cubic power difference used in the balance condition. -/
theorem balanced_cube (a b : ℤ) : a ^ 3 - b ^ 3 - (a - b) ^ 3 = 3 * a * b * (a - b) := by
  ring

/-- The fifth power difference has an extra factor of five at `p = 5`. -/
theorem five_dvd_balanced_fifth (a b : ℤ) : (5 : ℤ) ∣ a ^ 5 - b ^ 5 - (a - b) ^ 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  push_cast
  have h (x : ZMod 5) : x ^ 5 = x := ZMod.pow_card x
  simp only [h, sub_self]

end Oeis.Bala

