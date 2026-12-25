import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Surj

/-! Divisors of nonzero integers in B are rational multiples of the units UU m k n,
and such a multiple lies in A'' only if k = 0 and n = 0 (first-order jet). -/

open Polynomial

namespace CDB
noncomputable section

variable (m : ℕ)

def phiQ : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)

theorem phiQ_inj : Function.Injective phiQ := map_injective _ Int.cast_injective

theorem phiQ_C (c : ℤ) : phiQ (C c) = C (c : ℚ) := by simp [phiQ]

theorem gq_irred : Irreducible (phiQ (gg m)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (gg_prim m)).mp (gg_irred m)

theorem fq_irred (i : Fin (m + 1)) : Irreducible (phiQ (ff m i.val)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ff_prim m i.val (by omega))).mp
    (ff_irred m i.val (by omega))

theorem phiQ_FF (N : ℕ) : phiQ (FF m) ^ N =
    phiQ (gg m) ^ N * ∏ i : Fin (m + 1), phiQ (ff m i.val) ^ N := by
  unfold FF
  rw [map_mul, map_prod, mul_pow, Finset.prod_pow]

theorem algC (k : ℤ) : algebraMap ℤ[X] (BB m) (C k) = (k : BB m) := by
  have e : (C k : ℤ[X]) = (k : ℤ[X]) := by simp
  rw [e, map_intCast]

theorem UU_key (s k0 : ℕ) (bb : Fin (m + 1) → ℕ) :
    (UU m ((k0 : ℤ) - s) (fun i => (bb i : ℤ) - s) : BB m) *
      algebraMap ℤ[X] (BB m) (FF m) ^ s =
      algebraMap ℤ[X] (BB m) (gg m ^ k0 * ∏ i : Fin (m + 1), ff m i.val ^ bb i) := by
  rw [FF_units, ← Units.val_pow_eq_pow_val, ← Units.val_mul, UU_shift, Units.val_mul,
    Units.coe_prod, map_mul, map_pow, map_prod]
  simp only [Units.val_pow_eq_pow_val, gU_coe, fU_coe, map_pow]

theorem unit_form (z1 z2 : BB m) (c : ℤ) (hc : c ≠ 0) (h : z1 * z2 = (c : BB m)) :
    ∃ (num den k : ℤ) (n : Fin (m + 1) → ℤ), num ≠ 0 ∧ den ≠ 0 ∧
      (den : BB m) * z1 = num * (UU m k n : BB m) := by
  obtain ⟨s, p1, e1⟩ := IsLocalization.Away.surj (FF m) z1
  obtain ⟨t, p2, e2⟩ := IsLocalization.Away.surj (FF m) z2
  have hprod : C c * FF m ^ (s + t) = p1 * p2 := by
    apply inj m
    rw [map_mul, map_mul, ← e1, ← e2, map_pow, pow_add]
    rw [algC, ← h]; ring
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hdvd : phiQ p1 ∣ phiQ (gg m) ^ (s + t) *
      ∏ i : Fin (m + 1), phiQ (ff m i.val) ^ (s + t) := by
    refine ⟨phiQ p2 * C ((c : ℚ)⁻¹), ?_⟩
    have h2 := congrArg phiQ hprod
    rw [map_mul, map_mul, map_pow, phiQ_C, phiQ_FF] at h2
    calc _ = C ((c : ℚ)⁻¹) * (C (c : ℚ) * (phiQ (gg m) ^ (s + t) *
          ∏ i : Fin (m + 1), phiQ (ff m i.val) ^ (s + t))) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hcQ, C_1, one_mul]
      _ = _ := by rw [h2]; ring
  obtain ⟨k0, -, x1, hx1, h1⟩ := dvd_pow_mul (phiQ (gg m)) _ (gq_irred m).prime (s + t)
    (phiQ p1) hdvd
  obtain ⟨bb, -, hass⟩ := dvd_prod_primes (m + 1) (fun i => phiQ (ff m i.val))
    (fun i => (fq_irred m i).prime) (fun _ => s + t) x1 h1
  obtain ⟨w, hw⟩ := hass
  obtain ⟨μ, hμ, hμw⟩ := Polynomial.isUnit_iff.mp (w⁻¹).isUnit
  set W : ℤ[X] := gg m ^ k0 * ∏ i : Fin (m + 1), ff m i.val ^ bb i with hW
  have hp1 : phiQ p1 = C μ * phiQ W := by
    have hx : x1 = (∏ i : Fin (m + 1), phiQ (ff m i.val) ^ bb i) * C μ := by
      rw [hμw, ← hw, mul_assoc, Units.mul_inv, mul_one]
    rw [hx1, hx, hW, map_mul, map_pow, map_prod]
    simp only [map_pow]
    ring
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hZ : C (μ.den : ℤ) * p1 = C μ.num * W := by
    apply phiQ_inj
    rw [map_mul, map_mul, phiQ_C, phiQ_C, hp1, ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    rw [mul_comm]; exact Rat.mul_den_eq_num μ
  refine ⟨μ.num, μ.den, (k0 : ℤ) - s, fun i => (bb i : ℤ) - s, Rat.num_ne_zero.mpr hμ0,
    by exact_mod_cast μ.den_nz, ?_⟩
  apply mul_right_cancel₀ (FFpow_unit m s).ne_zero
  rw [mul_assoc, e1, mul_assoc, UU_key m s k0 bb]
  have hZ' := congrArg (algebraMap ℤ[X] (BB m)) hZ
  rw [map_mul, map_mul, algC, algC] at hZ'
  exact hZ'

variable (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))

theorem unit_trivial (z : BB m) (hz : z ∈ AA m H) (num den k : ℤ) (n : Fin (m + 1) → ℤ)
    (hnum : num ≠ 0) (h : (den : BB m) * z = num * (UU m k n : BB m)) :
    k = 0 ∧ n = fun _ => 0 := by
  obtain ⟨γ, w, -, hz3⟩ := hz
  have h2 := congrArg (phi2 m) h
  rw [map_mul, map_mul, phi2_good m γ w z hz3, phi2_UU', map_intCast, map_intCast] at h2
  rw [← map_intCast (algebraMap ℚ (Q2 m)) den, ← map_intCast (algebraMap ℚ (Q2 m)) num,
    ← mk2C, ← mk2C, ← mk2C, ← map_mul, ← map_mul] at h2
  set c0 : ℚ := (2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0) with hc0
  have h3 : mk2 m (C ((num : ℚ) * c0 - den * γ) + JT m * (C ((num : ℚ) * c0 * (1 / 2)) *
      LQ m k n) + JT m ^ 2 * 0) = 0 := by
    have e : C ((num : ℚ) * c0 - den * γ) + JT m * (C ((num : ℚ) * c0 * (1 / 2)) *
        LQ m k n) + JT m ^ 2 * 0 =
        C (num : ℚ) * (C c0 * (1 + JT m * (C (1 / 2) * LQ m k n))) - C (den : ℚ) * C γ := by
      simp only [map_sub, map_mul]
      ring
    rw [e, map_sub, sub_eq_zero]
    simp only [map_mul, C_mul] at h2 ⊢
    linear_combination -h2
  obtain ⟨-, hv⟩ := digits2' m _ _ _ (LQ_natDeg_lt m k n _) h3
  have hc : (num : ℚ) * c0 * (1 / 2) ≠ 0 := by
    have : c0 ≠ 0 := by rw [hc0]; positivity
    have : (num : ℚ) ≠ 0 := by exact_mod_cast hnum
    positivity
  have hL : LQ m k n = 0 := by
    rcases mul_eq_zero.mp hv with h4 | h4
    · exact absurd (C_eq_zero.mp h4) hc
    · exact h4
  exact LQ_zero m k n hL

end
end CDB
