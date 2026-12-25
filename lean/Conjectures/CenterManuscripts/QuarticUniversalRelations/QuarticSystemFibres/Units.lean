import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.BlBasic

/-! Divisors of 16 in Bl (adapted from CuspSystemEncoding.DvdProd and Divisors). -/

open Polynomial

namespace QSF
noncomputable section

section dvd
variable {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R] [DecompositionMonoid R]

theorem dvd_pow_mul (p Y : R) (hp : Prime p) :
    ∀ (a : ℕ) (x : R), x ∣ p ^ a * Y → ∃ i ≤ a, ∃ x', x = p ^ i * x' ∧ x' ∣ Y := by
  intro a
  induction a with
  | zero => intro x hx; exact ⟨0, le_rfl, x, by simp, by simpa using hx⟩
  | succ a ih =>
    intro x hx
    by_cases h : p ∣ x
    · obtain ⟨x1, rfl⟩ := h
      have h1 : x1 ∣ p ^ a * Y := by
        rw [pow_succ', mul_assoc] at hx
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hx
      obtain ⟨i, hi, x', rfl, h'⟩ := ih x1 h1
      exact ⟨i + 1, by omega, x', by rw [pow_succ', mul_assoc], h'⟩
    · have hr : IsRelPrime x (p ^ (a + 1)) :=
        ((hp.irreducible.isRelPrime_iff_not_dvd).mpr h).symm.pow_right
      exact ⟨0, by omega, x, by simp, hr.dvd_of_dvd_mul_left hx⟩

theorem dvd_prod_primes : ∀ (n : ℕ) (p : Fin n → R), (∀ j, Prime (p j)) →
    ∀ (a : Fin n → ℕ) (x : R), x ∣ ∏ j, p j ^ a j →
    ∃ b : Fin n → ℕ, (∀ j, b j ≤ a j) ∧ Associated x (∏ j, p j ^ b j) := by
  intro n
  induction n with
  | zero =>
    intro p _ a x hx
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hx ⊢
    exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hx)
  | succ n ih =>
    intro p hp a x hx
    rw [Fin.prod_univ_succ] at hx
    obtain ⟨i, hi, x', rfl, h'⟩ := dvd_pow_mul (p 0) _ (hp 0) (a 0) x hx
    obtain ⟨b, hb, hass⟩ := ih (fun j => p j.succ) (fun j => hp _) (fun j => a j.succ) x' h'
    refine ⟨Fin.cons i b, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hi
      · simpa using hb j
    · rw [Fin.prod_univ_succ]
      simpa using hass.mul_left (p 0 ^ i)

end dvd

/-- the unit G^k prod F_i^(n_i) of Bl -/
def UU (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) : (Bl m)ˣ :=
  uG m ^ k * ∏ i, uF m i ^ (n i)

theorem FP_units (m : ℕ) :
    algebraMap ℤ[X] (Bl m) (FP m) = ((uG m * ∏ i, uF m i : (Bl m)ˣ) : Bl m) := by
  rw [Units.val_mul, Units.coe_prod, uG_val]
  change algebraMap ℤ[X] (Bl m) (GG m * ∏ i : Fin (m + 1), FF m i.val) = _
  rw [map_mul, map_prod]
  rfl

theorem UU_shift (m : ℕ) (s k0 : ℕ) (b : Fin (m + 1) → ℕ) :
    UU m ((k0 : ℤ) - s) (fun i => (b i : ℤ) - s) * (uG m * ∏ i, uF m i) ^ s =
      uG m ^ k0 * ∏ i, uF m i ^ b i := by
  unfold UU
  rw [mul_pow, ← Finset.prod_pow]
  have hg : uG m ^ ((k0 : ℤ) - s) * uG m ^ s = uG m ^ k0 := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_natCast]
  have hf : ∀ i, uF m i ^ ((b i : ℤ) - s) * uF m i ^ s = uF m i ^ b i := by
    intro i
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_natCast]
  calc uG m ^ ((k0 : ℤ) - s) * (∏ i, uF m i ^ ((b i : ℤ) - s)) * (uG m ^ s * ∏ i, uF m i ^ s)
      = (uG m ^ ((k0 : ℤ) - s) * uG m ^ s) *
          ∏ i, (uF m i ^ ((b i : ℤ) - s) * uF m i ^ s) := by
        rw [mul_mul_mul_comm, Finset.prod_mul_distrib]
    _ = uG m ^ k0 * ∏ i, uF m i ^ b i := by rw [hg]; simp only [hf]

theorem divisor_form (m : ℕ) (u : Bl m) (a : ℕ)
    (h : u ∣ algebraMap ℤ[X] (Bl m) (C 2 ^ a)) :
    ∃ α ≤ a, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ (k : ℤ) (n : Fin (m + 1) → ℤ),
      u = (ε : Bl m) * 2 ^ α * (UU m k n : Bl m) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, a', ea⟩ := IsLocalization.Away.surj (FP m) u
  obtain ⟨t, b', eb⟩ := IsLocalization.Away.surj (FP m) v
  have hprod : C 2 ^ a * FP m ^ (s + t) = a' * b' := by
    apply bl_injective m
    have e1 : algebraMap ℤ[X] (Bl m) (C 2 ^ a * FP m ^ (s + t)) =
        (u * v) * (algebraMap ℤ[X] (Bl m) (FP m)) ^ s * (algebraMap ℤ[X] (Bl m) (FP m)) ^ t := by
      rw [map_mul, hv, map_pow, pow_add]; ring
    rw [e1, map_mul, ← ea, ← eb]; ring
  have hdvd : a' ∣ C 2 ^ a * (GG m ^ (s + t) *
      ∏ i : Fin (m + 1), FF m i.val ^ (s + t)) := by
    refine ⟨b', ?_⟩
    rw [← hprod]; unfold FP; rw [mul_pow, Finset.prod_pow]
  obtain ⟨α, hα, x2, rfl, h2⟩ := dvd_pow_mul (C 2) _ (prime_C_iff.mpr Int.prime_two) a a' hdvd
  obtain ⟨k0, -, x3, rfl, h3⟩ := dvd_pow_mul (GG m) _ (GG_prime m) (s + t) x2 h2
  obtain ⟨bb, -, hass⟩ := dvd_prod_primes (m + 1) (fun i => FF m i.val)
    (fun i => FF_prime (by omega)) (fun _ => s + t) x3 h3
  obtain ⟨w, hw⟩ := hass.symm
  obtain ⟨r, hr, hrw⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨α, hα, r, Int.isUnit_iff.mp hr, (k0 : ℤ) - s, fun i => (bb i : ℤ) - s, ?_⟩
  have key : (UU m ((k0 : ℤ) - s) (fun i => (bb i : ℤ) - s) : Bl m) *
      ((uG m * ∏ i, uF m i : (Bl m)ˣ) : Bl m) ^ s =
      algebraMap ℤ[X] (Bl m) (GG m ^ k0 * ∏ i : Fin (m + 1), FF m i.val ^ bb i) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, UU_shift, Units.val_mul,
      Units.coe_prod, map_mul, map_pow, map_prod]
    simp only [Units.val_pow_eq_pow_val, uG_val, uF_val, map_pow]
  apply mul_right_cancel₀ ((FPpow_unit m s).ne_zero)
  rw [ea, ← hw, ← hrw, FP_units]
  refine Eq.symm ?_
  calc (r : Bl m) * 2 ^ α * (UU m ((k0 : ℤ) - s) (fun i => (bb i : ℤ) - s) : Bl m) *
        ((uG m * ∏ i, uF m i : (Bl m)ˣ) : Bl m) ^ s
      = (r : Bl m) * 2 ^ α * ((UU m ((k0 : ℤ) - s) (fun i => (bb i : ℤ) - s) : Bl m) *
        ((uG m * ∏ i, uF m i : (Bl m)ˣ) : Bl m) ^ s) := by ring
    _ = _ := by
      rw [key]
      simp only [map_mul, map_pow, map_prod]
      have e2 : algebraMap ℤ[X] (Bl m) (C 2) = 2 := by
        rw [show (C 2 : ℤ[X]) = 2 from map_ofNat C 2, map_ofNat]
      have er : algebraMap ℤ[X] (Bl m) (C r) = r := by rw [eq_intCast C r, map_intCast]
      rw [e2, er]
      ring

theorem divisor_16 (m : ℕ) (u : Bl m) (h : u ∣ 16) :
    ∃ α ≤ 4, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ (k : ℤ) (n : Fin (m + 1) → ℤ),
      u = (ε : Bl m) * 2 ^ α * (UU m k n : Bl m) := by
  apply divisor_form m u 4
  convert h using 1
  rw [map_pow, show (C 2 : ℤ[X]) = 2 from map_ofNat C 2, map_ofNat]
  norm_num

end
end QSF
