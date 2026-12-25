import Mathlib

/-! Localizations of Z[X] at a primitive polynomial, embedded in RatFunc Q. -/

open Polynomial

namespace QCF
noncomputable section

variable (F : ℤ[X])

/-- Z[X] into RatFunc Q -/
def psi : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))

theorem psi_apply (a : ℤ[X]) : psi a = algebraMap ℚ[X] (RatFunc ℚ) (a.map (Int.castRingHom ℚ)) :=
  rfl

theorem psi_inj : Function.Injective psi := by
  intro a b h
  have h1 := RatFunc.algebraMap_injective ℚ h
  exact Polynomial.map_injective _ (RingHom.injective_int _) h1

theorem psi_X : psi X = RatFunc.X := by
  rw [psi_apply, Polynomial.map_X, RatFunc.algebraMap_X]

theorem psi_unit (hF : F ≠ 0) : IsUnit (psi F) :=
  isUnit_iff_ne_zero.mpr (fun h => hF (psi_inj (h.trans (map_zero psi).symm)))

/-- the embedding of the localization -/
def iota (hF : F ≠ 0) : Localization.Away F →+* RatFunc ℚ :=
  IsLocalization.Away.lift F (psi_unit F hF)

theorem iota_alg (hF : F ≠ 0) (a : ℤ[X]) :
    iota F hF (algebraMap ℤ[X] (Localization.Away F) a) = psi a := by
  unfold iota; rw [IsLocalization.Away.lift_eq]

theorem iota_inj (hF : F ≠ 0) : Function.Injective (iota F hF) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj F b
  have e := congrArg (iota F hF) eq
  rw [map_mul, hb, zero_mul, iota_alg] at e
  have : a = 0 := psi_inj (e.symm.trans (map_zero psi).symm)
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away F) F).pow n
  rw [this, map_zero] at eq
  exact (hu.mul_left_eq_zero).mp eq

theorem isDomainAway (hF : F ≠ 0) : IsDomain (Localization.Away F) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hF)

theorem charZeroAway (hF : F ≠ 0) : CharZero (Localization.Away F) :=
  ⟨fun a b h => by
    have := congrArg (iota F hF) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩

theorem intClosedAway (hF : F ≠ 0) : IsIntegrallyClosed (Localization.Away F) :=
  haveI := isDomainAway F hF
  isIntegrallyClosed_of_isLocalization (R := ℤ[X]) (S := Localization.Away F) (Submonoid.powers F)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hF)

theorem prim_pow (prim : F.IsPrimitive) (n : ℕ) : (F ^ n).IsPrimitive := by
  induction n with
  | zero => rw [pow_zero]; exact isPrimitive_one
  | succ n ih => rw [pow_succ]; exact ih.mul prim

theorem const_int (prim : F.IsPrimitive) (b : Localization.Away F) (r : ℚ)
    (h : iota F prim.ne_zero b = algebraMap ℚ (RatFunc ℚ) r) : ∃ z : ℤ, r = z := by
  obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj F b
  have e := congrArg (iota F prim.ne_zero) eq
  have hc : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) := by
    rw [RatFunc.algebraMap_C]; exact (map_ratCast _ r).trans (map_ratCast (RatFunc.C (K := ℚ)) r).symm
  rw [map_mul, h, ← map_pow, iota_alg, iota_alg, psi_apply, psi_apply, hc, ← map_mul] at e
  have e2 := RatFunc.algebraMap_injective ℚ e
  -- clear the denominator of r
  have hr : (r.den : ℚ) * r = r.num := Rat.den_mul_eq_num r
  have e3 : (C (r.den : ℤ) * a).map (Int.castRingHom ℚ) = (C r.num * F ^ n).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, ← e2, ← mul_assoc, ← C_mul]
    simp only [eq_intCast, Int.cast_natCast, hr]
  have e4 := Polynomial.map_injective _ (RingHom.injective_int _) e3
  have hdvd : ∀ i, (r.den : ℤ) ∣ (F ^ n).coeff i := by
    intro i
    have := congrArg (fun p : ℤ[X] => p.coeff i) e4
    simp only [coeff_C_mul] at this
    have h1 : (r.den : ℤ) ∣ r.num * (F ^ n).coeff i := ⟨a.coeff i, this.symm⟩
    have cop : IsCoprime (r.den : ℤ) r.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact_mod_cast r.reduced
    exact cop.dvd_of_dvd_mul_left h1
  have hu := prim_pow F prim n (r.den : ℤ) ((C_dvd_iff_dvd_coeff _ _).mpr hdvd)
  have hd1 : (r.den : ℤ) = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h
    · have := r.den_pos; omega
  refine ⟨r.num, ?_⟩
  have hd : r.den = 1 := by exact_mod_cast hd1
  exact (Rat.intCast_num_of_den_eq_one hd).symm

end
end QCF
