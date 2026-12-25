import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.Polys

/-! Localization of Z[X] at FA P k, embedding into RatFunc Q, integral constants,
    and reduction mod 17 via evaluation at X = 0.
    Adapted in part from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/

open Polynomial

namespace SCF
noncomputable section

def psi : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))

theorem psi_apply (a : ℤ[X]) :
    psi a = algebraMap ℚ[X] (RatFunc ℚ) (a.map (Int.castRingHom ℚ)) := rfl

theorem psi_inj : Function.Injective psi := by
  intro a b h
  have h1 := RatFunc.algebraMap_injective ℚ h
  exact Polynomial.map_injective _ (RingHom.injective_int _) h1

theorem psi_unit {F : ℤ[X]} (hF : F ≠ 0) : IsUnit (psi F) :=
  isUnit_iff_ne_zero.mpr (fun h => hF (psi_inj (h.trans (map_zero psi).symm)))

abbrev BB (P : Cfg) (k : ℕ) := Localization.Away (FA P k)

def io (P : Cfg) (k : ℕ) : BB P k →+* RatFunc ℚ :=
  IsLocalization.Away.lift (FA P k) (psi_unit (FA_ne P k))

theorem io_alg (P : Cfg) (k : ℕ) (a : ℤ[X]) :
    io P k (algebraMap ℤ[X] (BB P k) a) = psi a := by
  unfold io; rw [IsLocalization.Away.lift_eq]

theorem io_inj (P : Cfg) (k : ℕ) : Function.Injective (io P k) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj (FA P k) b
  have e := congrArg (io P k) eq
  rw [map_mul, hb, zero_mul, io_alg] at e
  have : a = 0 := psi_inj (e.symm.trans (map_zero psi).symm)
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := BB P k) (FA P k)).pow n
  rw [this, map_zero] at eq
  exact (hu.mul_left_eq_zero).mp eq

def iZ (P : Cfg) (k : ℕ) : BB P k →ₐ[ℤ] RatFunc ℚ :=
  AlgHom.mk (io P k) (fun r => by
    show io P k (algebraMap ℤ (BB P k) r) = algebraMap ℤ (RatFunc ℚ) r
    rw [eq_intCast, eq_intCast, map_intCast])

theorem iZ_apply (P : Cfg) (k : ℕ) (b : BB P k) : iZ P k b = io P k b := rfl

theorem isDomainBB (P : Cfg) (k : ℕ) : IsDomain (BB P k) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (FA_ne P k))

theorem charZeroBB (P : Cfg) (k : ℕ) : CharZero (BB P k) :=
  ⟨fun a b h => by
    have := congrArg (io P k) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩

theorem intClosedBB (P : Cfg) (k : ℕ) : IsIntegrallyClosed (BB P k) :=
  haveI := isDomainBB P k
  isIntegrallyClosed_of_isLocalization (R := ℤ[X]) (S := BB P k) (Submonoid.powers (FA P k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (FA_ne P k))

theorem prim_pow {F : ℤ[X]} (prim : F.IsPrimitive) (n : ℕ) : (F ^ n).IsPrimitive := by
  induction n with
  | zero => rw [pow_zero]; exact isPrimitive_one
  | succ n ih => rw [pow_succ]; exact ih.mul prim

theorem const_int (P : Cfg) (k : ℕ) (b : BB P k) (r : ℚ)
    (h : io P k b = algebraMap ℚ (RatFunc ℚ) r) : ∃ z : ℤ, r = z := by
  obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj (FA P k) b
  have e := congrArg (io P k) eq
  have hc : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) := by
    rw [RatFunc.algebraMap_C]
    exact (map_ratCast _ r).trans (map_ratCast (RatFunc.C (K := ℚ)) r).symm
  rw [map_mul, h, ← map_pow, io_alg, io_alg, psi_apply, psi_apply, hc, ← map_mul] at e
  have e2 := RatFunc.algebraMap_injective ℚ e
  have hr : (r.den : ℚ) * r = r.num := Rat.den_mul_eq_num r
  have e3 : (C (r.den : ℤ) * a).map (Int.castRingHom ℚ) =
      (C r.num * FA P k ^ n).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, ← e2, ← mul_assoc, ← C_mul]
    simp only [eq_intCast, Int.cast_natCast, hr]
  have e4 := Polynomial.map_injective _ (RingHom.injective_int _) e3
  have hdvd : ∀ i, (r.den : ℤ) ∣ (FA P k ^ n).coeff i := by
    intro i
    have := congrArg (fun p : ℤ[X] => p.coeff i) e4
    simp only [coeff_C_mul] at this
    have h1 : (r.den : ℤ) ∣ r.num * (FA P k ^ n).coeff i := ⟨a.coeff i, this.symm⟩
    have cop : IsCoprime (r.den : ℤ) r.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact_mod_cast r.reduced
    exact cop.dvd_of_dvd_mul_left h1
  have hu := prim_pow (FA_prim P k) n (r.den : ℤ) ((C_dvd_iff_dvd_coeff _ _).mpr hdvd)
  have hd1 : (r.den : ℤ) = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h
    · have := r.den_pos; omega
  refine ⟨r.num, ?_⟩
  have hd : r.den = 1 := by exact_mod_cast hd1
  exact (Rat.intCast_num_of_den_eq_one hd).symm

/-- Evaluation at X = 0 followed by reduction mod 17. -/
def eval17 : ℤ[X] →+* ZMod 17 :=
  (Int.castRingHom (ZMod 17)).comp (evalRingHom 0)

theorem eval17_apply (p : ℤ[X]) : eval17 p = ((p.eval 0 : ℤ) : ZMod 17) := rfl

theorem c0_zmod17 (P : Cfg) : (P.c0 : ZMod 17) = 10 := by
  have hd17 : (17 : ℤ) ∣ 7 * P.c0 - 2 := dvd_trans P.dvd17_d P.c0_mod_d
  have h0 : ((7 * P.c0 - 2 : ℤ) : ZMod 17) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mpr hd17
  push_cast at h0
  have h7c : (7 : ZMod 17) * (P.c0 : ZMod 17) = 2 := sub_eq_zero.mp h0
  have h57 : (5 : ZMod 17) * 7 = 1 := by decide
  calc (P.c0 : ZMod 17) = ((5 : ZMod 17) * 7) * (P.c0 : ZMod 17) := by rw [h57, one_mul]
    _ = 5 * (7 * (P.c0 : ZMod 17)) := by ring
    _ = 5 * 2 := by rw [h7c]
    _ = 10 := by decide

theorem eval17_FA_unit (P : Cfg) (k : ℕ) : IsUnit (eval17 (FA P k)) := by
  rw [eval17_apply, FA_eval0, c0_zmod17]
  exact isUnit_iff_exists_inv.mpr ⟨12, by decide⟩

def red17 (P : Cfg) (k : ℕ) : BB P k →+* ZMod 17 :=
  IsLocalization.Away.lift (FA P k) (eval17_FA_unit P k)

theorem red17_alg (P : Cfg) (k : ℕ) (p : ℤ[X]) :
    red17 P k (algebraMap ℤ[X] (BB P k) p) = ((p.eval 0 : ℤ) : ZMod 17) := by
  unfold red17; rw [IsLocalization.Away.lift_eq]; rfl

theorem not_unit_d (P : Cfg) (k : ℕ) : ¬ IsUnit ((P.d : ℤ) : BB P k) := by
  intro h
  have h2 := h.map (red17 P k)
  rw [map_intCast] at h2
  have hz : (P.d : ZMod 17) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mpr P.dvd17_d
  rw [hz] at h2
  obtain ⟨u, hu⟩ := h2.exists_right_inv
  rw [zero_mul] at hu
  exact (by decide : (0 : ZMod 17) ≠ 1) hu

end
end SCF
