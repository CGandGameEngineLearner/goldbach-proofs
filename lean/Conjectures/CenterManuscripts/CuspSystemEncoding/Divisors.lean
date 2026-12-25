import Mathlib
import Conjectures.CenterManuscripts.CuspSystemEncoding.Loc
import Conjectures.CenterManuscripts.CuspSystemEncoding.DvdProd

/-! Divisors of 2^a 3^b in B: sign, powers of 2 and 3, and a unit g^k prod f_i^(n_i). -/

open Polynomial

namespace CSE
noncomputable section

theorem gg_dvd_FF (m : ℕ) : gg m ∣ FF m := ⟨_, rfl⟩

theorem ff_dvd_FF (m : ℕ) (i : Fin (m + 1)) : ff m i ∣ FF m :=
  Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _

def gU (m : ℕ) : (BB m)ˣ :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap ℤ[X] (BB m)) (gg_dvd_FF m))
    (IsLocalization.Away.algebraMap_isUnit (FF m))).unit

def fU (m : ℕ) (i : Fin (m + 1)) : (BB m)ˣ :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap ℤ[X] (BB m)) (ff_dvd_FF m i))
    (IsLocalization.Away.algebraMap_isUnit (FF m))).unit

def UU (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) : (BB m)ˣ :=
  gU m ^ k * ∏ i, fU m i ^ (n i)

theorem gU_coe (m : ℕ) : (gU m : BB m) = algebraMap ℤ[X] (BB m) (gg m) := rfl

theorem fU_coe (m : ℕ) (i : Fin (m + 1)) : (fU m i : BB m) = algebraMap ℤ[X] (BB m) (ff m i) := rfl

theorem FF_units (m : ℕ) : algebraMap ℤ[X] (BB m) (FF m) = ((gU m * ∏ i, fU m i : (BB m)ˣ) : BB m) := by
  rw [Units.val_mul, Units.coe_prod, gU_coe]
  change algebraMap ℤ[X] (BB m) (gg m * ∏ i : Fin (m + 1), ff m i.val) = _
  rw [map_mul, map_prod]
  rfl

theorem UU_shift (m : ℕ) (s k0 : ℕ) (b : Fin (m + 1) → ℕ) :
    UU m ((k0 : ℤ) - s) (fun i => (b i : ℤ) - s) * (gU m * ∏ i, fU m i) ^ s =
      gU m ^ k0 * ∏ i, fU m i ^ b i := by
  unfold UU
  rw [mul_pow, ← Finset.prod_pow]
  have hg : gU m ^ ((k0 : ℤ) - s) * gU m ^ s = gU m ^ k0 := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_natCast]
  have hf : ∀ i, fU m i ^ ((b i : ℤ) - s) * fU m i ^ s = fU m i ^ b i := by
    intro i
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_natCast]
  calc gU m ^ ((k0 : ℤ) - s) * (∏ i, fU m i ^ ((b i : ℤ) - s)) * (gU m ^ s * ∏ i, fU m i ^ s)
      = (gU m ^ ((k0 : ℤ) - s) * gU m ^ s) *
          ∏ i, (fU m i ^ ((b i : ℤ) - s) * fU m i ^ s) := by
        rw [mul_mul_mul_comm, Finset.prod_mul_distrib]
    _ = gU m ^ k0 * ∏ i, fU m i ^ b i := by rw [hg]; simp only [hf]

theorem prime_C2 : Prime (C 2 : ℤ[X]) := Polynomial.prime_C_iff.mpr Int.prime_two
theorem prime_C3 : Prime (C 3 : ℤ[X]) := Polynomial.prime_C_iff.mpr Int.prime_three

theorem divisor_form (m : ℕ) (u : BB m) (a b : ℕ)
    (h : u ∣ algebraMap ℤ[X] (BB m) (C 2 ^ a * C 3 ^ b)) :
    ∃ α ≤ a, ∃ β ≤ b, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ (k : ℤ) (n : Fin (m + 1) → ℤ),
      u = (ε : BB m) * 2 ^ α * 3 ^ β * (UU m k n : BB m) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, a', ea⟩ := IsLocalization.Away.surj (FF m) u
  obtain ⟨t, b', eb⟩ := IsLocalization.Away.surj (FF m) v
  have hprod : C 2 ^ a * C 3 ^ b * FF m ^ (s + t) = a' * b' := by
    apply inj m
    have e1 : algebraMap ℤ[X] (BB m) (C 2 ^ a * C 3 ^ b * FF m ^ (s + t)) =
        (u * v) * (algebraMap ℤ[X] (BB m) (FF m)) ^ s * (algebraMap ℤ[X] (BB m) (FF m)) ^ t := by
      rw [map_mul, hv, map_pow, pow_add]; ring
    rw [e1, map_mul, ← ea, ← eb]; ring
  have hdvd : a' ∣ C 2 ^ a * (C 3 ^ b * (gg m ^ (s + t) *
      ∏ i : Fin (m + 1), ff m i.val ^ (s + t))) := by
    refine ⟨b', ?_⟩
    rw [← hprod]; unfold FF; rw [mul_pow, Finset.prod_pow]; ring
  obtain ⟨α, hα, x1, rfl, h1⟩ := dvd_pow_mul (C 2) _ prime_C2 a a' hdvd
  obtain ⟨β, hβ, x2, rfl, h2⟩ := dvd_pow_mul (C 3) _ prime_C3 b x1 h1
  obtain ⟨k0, -, x3, rfl, h3⟩ := dvd_pow_mul (gg m) _ (gg_irred m).prime (s + t) x2 h2
  obtain ⟨bb, -, hass⟩ := dvd_prod_primes (m + 1) (fun i => ff m i.val)
    (fun i => (ff_irred m i.val (by omega)).prime) (fun _ => s + t) x3 h3
  obtain ⟨w, hw⟩ := hass.symm
  obtain ⟨r, hr, hrw⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨α, hα, β, hβ, r, Int.isUnit_iff.mp hr, (k0 : ℤ) - s, fun i => (bb i : ℤ) - s, ?_⟩
  have key : (UU m ((k0 : ℤ) - s) (fun i => (bb i : ℤ) - s) : BB m) *
      ((gU m * ∏ i, fU m i : (BB m)ˣ) : BB m) ^ s =
      algebraMap ℤ[X] (BB m) (gg m ^ k0 * ∏ i : Fin (m + 1), ff m i.val ^ bb i) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, UU_shift, Units.val_mul,
      Units.coe_prod, map_mul, map_pow, map_prod]
    simp only [Units.val_pow_eq_pow_val, gU_coe, fU_coe, map_pow]
  apply mul_right_cancel₀ ((FFpow_unit m s).ne_zero)
  rw [ea, ← hw, ← hrw, FF_units]
  symm
  calc (r : BB m) * 2 ^ α * 3 ^ β * (UU m ((k0 : ℤ) - s) (fun i => (bb i : ℤ) - s) : BB m) *
        ((gU m * ∏ i, fU m i : (BB m)ˣ) : BB m) ^ s
      = (r : BB m) * 2 ^ α * 3 ^ β * ((UU m ((k0 : ℤ) - s) (fun i => (bb i : ℤ) - s) : BB m) *
        ((gU m * ∏ i, fU m i : (BB m)ˣ) : BB m) ^ s) := by ring
    _ = _ := by
      rw [key]
      simp only [map_mul, map_pow, map_prod]
      rw [show (C 2 : ℤ[X]) = 2 from map_ofNat C 2, show (C 3 : ℤ[X]) = 2 + 1 by
        rw [show (3 : ℤ) = 2 + 1 by norm_num, C_add, map_ofNat C 2, C_1], eq_intCast C r]
      simp only [map_ofNat, map_add, map_one, map_intCast]
      ring

end
end CSE
