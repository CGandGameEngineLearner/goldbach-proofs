import Mathlib
import Conjectures.CenterManuscripts.CuspSystemEncoding.Irred

/-! The localisation B = Z[S][1/F] and its embedding into RatFunc Q. -/

open Polynomial

namespace CSE
noncomputable section

abbrev BB (m : ℕ) := Localization.Away (FF m)

theorem FF_ne (m : ℕ) : FF m ≠ 0 := (FF_prim m).ne_zero

theorem powers_le (m : ℕ) : Submonoid.powers (FF m) ≤ nonZeroDivisors ℤ[X] :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (FF_ne m)

theorem inj (m : ℕ) : Function.Injective (algebraMap ℤ[X] (BB m)) :=
  IsLocalization.injective _ (powers_le m)

instance BB_domain (m : ℕ) : IsDomain (BB m) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le m)

instance BB_closed (m : ℕ) : IsIntegrallyClosed (BB m) :=
  isIntegrallyClosed_of_isLocalization (BB m) _ (powers_le m)

instance BB_charZero (m : ℕ) : CharZero (BB m) := by
  refine ⟨fun a b h => ?_⟩
  have h' : algebraMap ℤ[X] (BB m) (a : ℤ[X]) = algebraMap ℤ[X] (BB m) (b : ℤ[X]) := by
    simpa using h
  exact_mod_cast inj m h'

theorem prim_pow (p : ℤ[X]) (hp : p.IsPrimitive) (n : ℕ) : (p ^ n).IsPrimitive := by
  induction n with
  | zero => rw [pow_zero]; exact isPrimitive_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- base map Z[X] to RatFunc Q -/
def base : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))

theorem base_inj : Function.Injective base :=
  (RatFunc.algebraMap_injective ℚ).comp (map_injective _ (Int.cast_injective))

theorem base_FF_unit (m : ℕ) : IsUnit (base (FF m)) :=
  isUnit_iff_ne_zero.mpr (fun h => FF_ne m (base_inj (h.trans (map_zero _).symm)))

def iota (m : ℕ) : BB m →+* RatFunc ℚ := IsLocalization.Away.lift (FF m) (base_FF_unit m)

theorem iota_alg (m : ℕ) (a : ℤ[X]) : iota m (algebraMap ℤ[X] (BB m) a) = base a :=
  IsLocalization.Away.lift_eq _ _ a

theorem FFpow_unit (m n : ℕ) : IsUnit (algebraMap ℤ[X] (BB m) (FF m) ^ n) :=
  (IsLocalization.Away.algebraMap_isUnit (FF m)).pow n

theorem iota_inj (m : ℕ) : Function.Injective (iota m) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (FF m) z
  have h1 := congrArg (iota m) e
  rw [map_mul, hz, zero_mul, iota_alg] at h1
  have ha : a = 0 := base_inj (h1.symm.trans (map_zero _).symm)
  rw [ha, map_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (FFpow_unit m n).ne_zero

theorem not_unit_219 (m : ℕ) : ¬ IsUnit (219 : BB m) := by
  rintro ⟨w, hw⟩
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (FF m) (((w⁻¹ : (BB m)ˣ)) : BB m)
  have h1 : algebraMap ℤ[X] (BB m) (C 219 * a) = algebraMap ℤ[X] (BB m) (FF m ^ n) := by
    rw [map_mul, ← e, map_pow, ← mul_assoc]
    have : algebraMap ℤ[X] (BB m) (C 219) = (w : BB m) := by rw [hw]; simp [map_ofNat]
    rw [this, Units.mul_inv, one_mul]
  have h2 := inj m h1
  have hu := prim_pow _ (FF_prim m) n 219 ⟨a, h2.symm⟩
  norm_num [Int.isUnit_iff] at hu

end
end CSE
