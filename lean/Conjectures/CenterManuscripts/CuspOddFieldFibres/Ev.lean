import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Units

/-! Evaluation at S = 0 followed by reduction modulo 219, and integer lemmas. -/

open Polynomial NumberField

namespace COF
noncomputable section

/-- a rational number 2^a 3^b which is an integer has a, b nonnegative -/
theorem pow23_int (a b z : ℤ) (h : (z : ℚ) = 2 ^ a * 3 ^ b) : 0 ≤ a ∧ 0 ≤ b := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : (2 : ℚ) ^ a ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h3 : (3 : ℚ) ^ b ≠ 0 := zpow_ne_zero _ (by norm_num)
  have v2 : padicValRat 2 (z : ℚ) = a := by
    rw [h, padicValRat.mul h2 h3, padicValRat.zpow, padicValRat.zpow]
    have e1 : padicValRat 2 (2 : ℚ) = 1 := by
      have := padicValRat.self (p := 2) (by norm_num); simpa using this
    have e2 : padicValRat 2 (3 : ℚ) = 0 := by
      have := padicValRat.of_nat (p := 2) (n := 3); simp at this; simp [this]
    rw [e1, e2]; ring
  have v3 : padicValRat 3 (z : ℚ) = b := by
    rw [h, padicValRat.mul h2 h3, padicValRat.zpow, padicValRat.zpow]
    have e1 : padicValRat 3 (3 : ℚ) = 1 := by
      have := padicValRat.self (p := 3) (by norm_num); simpa using this
    have e2 : padicValRat 3 (2 : ℚ) = 0 := by
      have := padicValRat.of_nat (p := 3) (n := 2); simp at this; simp [this]
    rw [e1, e2]; ring
  rw [padicValRat.of_int] at v2 v3
  omega

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

abbrev QO := 𝓞 K ⧸ Ideal.span {(219 : 𝓞 K)}

def mk219 : 𝓞 K →+* QO K := Ideal.Quotient.mk _

theorem mk219_219 : mk219 K 219 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem dvd219_int (z : ℤ) (h : mk219 K (z : 𝓞 K) = 0) : (219 : ℤ) ∣ z := by
  rw [mk219, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨w, hw⟩ := h
  have h1 := congrArg (algebraMap (𝓞 K) K) hw
  rw [map_intCast, map_mul, map_ofNat] at h1
  have hw' : algebraMap (𝓞 K) K w = algebraMap ℚ K ((z : ℚ) / 219) := by
    rw [map_div₀, map_intCast, map_ofNat, h1]; field_simp
  obtain ⟨t, ht⟩ := rat_of_integral K _ (by rw [← hw']; exact RingOfIntegers.isIntegral_coe w)
  refine ⟨t, ?_⟩
  have : (z : ℚ) = 219 * t := by rw [← ht]; field_simp
  exact_mod_cast this

def ev0 : (𝓞 K)[X] →+* QO K := (mk219 K).comp (Polynomial.evalRingHom 0)

theorem ev0_intPoly (p : ℤ[X]) : ev0 K (p.map (Int.castRingHom (𝓞 K))) = mk219 K (p.coeff 0 : 𝓞 K) := by
  simp [ev0, ← coeff_zero_eq_eval_zero]

theorem gg_coeff0 : (gg m).coeff 0 = 151 := by
  rw [gg_shape]; simp [coeff_X_pow, (dd_pos m).ne]

theorem ff_coeff0 (i : ℕ) : ∃ r : ℤ, (ff m i).coeff 0 = 1 + 219 * r := by
  have := coeff0_ff_mod219 m i
  exact ⟨(ff m i).coeff 0 / 219, by omega⟩

theorem ev0_gO : ev0 K (gO K m) = mk219 K 151 := by
  rw [gO, ev0_intPoly, gg_coeff0]; simp

theorem ev0_fO (i : Fin (m + 1)) : ev0 K (fO K m i) = 1 := by
  rw [fO, ev0_intPoly]
  obtain ⟨r, hr⟩ := ff_coeff0 m i.val
  rw [hr]; push_cast; rw [map_add, map_mul, mk219_219]; simp

/-- the unit 151 modulo 219 -/
def u151 : (QO K)ˣ where
  val := mk219 K 151
  inv := mk219 K (-29)
  val_inv := by
    rw [← map_mul, show (151 : 𝓞 K) * -29 = 1 + 219 * (-20) by ring, map_add, map_mul, mk219_219]
    simp
  inv_val := by
    rw [← map_mul, show (-29 : 𝓞 K) * 151 = 1 + 219 * (-20) by ring, map_add, map_mul, mk219_219]
    simp

theorem ev0_FO_unit : IsUnit (ev0 K (FO K m)) := by
  rw [FO_eq, map_mul, map_prod, ev0_gO]
  refine (u151 K).isUnit.mul ?_
  simp [ev0_fO]

def ev : Loc K m →+* QO K := IsLocalization.Away.lift (FO K m) (ev0_FO_unit K m)

theorem ev_alg (p : (𝓞 K)[X]) : ev K m (algebraMap _ _ p) = ev0 K p := by
  rw [ev, IsLocalization.Away.lift, IsLocalization.lift_eq]

theorem ev_UU (k : ℤ) (n : Fin (m + 1) → ℤ) :
    ev K m (UU K m k n : Loc K m) = ((u151 K ^ k : (QO K)ˣ) : QO K) := by
  have hg : Units.map (ev K m : Loc K m →* QO K) (gU K m) = u151 K := by
    ext; rw [Units.coe_map, MonoidHom.coe_ofClass, gU_val, ev_alg, ev0_gO]; rfl
  have hf : ∀ i, Units.map (ev K m : Loc K m →* QO K) (fU K m i) = 1 := by
    intro i; ext; rw [Units.coe_map, MonoidHom.coe_ofClass, fU_val, ev_alg, ev0_fO]; rfl
  have := Units.coe_map (ev K m : Loc K m →* QO K) (UU K m k n)
  rw [MonoidHom.coe_ofClass] at this
  rw [← this, UU, map_mul, map_zpow, hg, map_prod]
  simp [map_zpow, hf]

theorem ev_C (c : 𝓞 K) : ev K m (algebraMap _ _ (C c)) = mk219 K c := by
  rw [ev_alg]; simp [ev0]

end
end COF
