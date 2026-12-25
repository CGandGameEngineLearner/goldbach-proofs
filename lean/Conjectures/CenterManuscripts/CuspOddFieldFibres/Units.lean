import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Loc
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Divisors

/-! Units g, f_i of Loc and the shape of divisors of constants in Loc. -/

open Polynomial NumberField

namespace COF
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

def gO : (𝓞 K)[X] := (gg m).map (Int.castRingHom (𝓞 K))

def fO (i : Fin (m + 1)) : (𝓞 K)[X] := (ff m i.val).map (Int.castRingHom (𝓞 K))

theorem FO_eq : FO K m = gO K m * ∏ i, fO K m i := by
  rw [FO, FF, Polynomial.map_mul, Polynomial.map_prod]; rfl

theorem isUnit_of_dvd_FO (p : (𝓞 K)[X]) (h : p ∣ FO K m) :
    IsUnit (algebraMap (𝓞 K)[X] (Loc K m) p) :=
  (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers (FO K m))).mpr
    ⟨FO K m, Submonoid.mem_powers _, h⟩

def gU : (Loc K m)ˣ := (isUnit_of_dvd_FO K m (gO K m) ⟨_, FO_eq K m⟩).unit

def fU (i : Fin (m + 1)) : (Loc K m)ˣ :=
  (isUnit_of_dvd_FO K m (fO K m i) (by
    rw [FO_eq]; exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)).unit

theorem gU_val : (gU K m : Loc K m) = algebraMap _ _ (gO K m) := rfl

theorem fU_val (i : Fin (m + 1)) : (fU K m i : Loc K m) = algebraMap _ _ (fO K m i) := rfl

/-- the unit attached to exponents k, n -/
def UU (k : ℤ) (n : Fin (m + 1) → ℤ) : (Loc K m)ˣ := gU K m ^ k * ∏ i, fU K m i ^ n i

theorem iota_units (x : (Loc K m)ˣ) (k : ℤ) :
    iota K m ((x ^ k : (Loc K m)ˣ) : Loc K m) = (iota K m x) ^ k := by
  have h := Units.coe_map (iota K m : Loc K m →* RatFunc K) (x ^ k)
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map] at h
  exact h.symm

theorem iota_UU (k : ℤ) (n : Fin (m + 1) → ℤ) :
    iota K m (UU K m k n : Loc K m) =
      toRF K (gO K m) ^ k * ∏ i, toRF K (fO K m i) ^ n i := by
  have h := Units.coe_map (iota K m : Loc K m →* RatFunc K) (UU K m k n)
  rw [UU, map_mul, map_zpow, map_prod, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.coe_prod] at h
  simp only [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map] at h
  simp only [MonoidHom.coe_ofClass, gU_val, fU_val, iota_algebraMap] at h
  rw [UU]; exact h.symm

theorem toRF_gO_ne : toRF K (gO K m) ≠ 0 := by
  intro h
  have : toRF K (FO K m) = 0 := by rw [FO_eq, map_mul, h, zero_mul]
  exact (toRF_FO_unit K m).ne_zero this

theorem toRF_fO_ne (i : Fin (m + 1)) : toRF K (fO K m i) ≠ 0 := by
  intro h
  have : toRF K (FO K m) = 0 := by
    rw [FO_eq, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
  exact (toRF_FO_unit K m).ne_zero this

/-- the irreducible factors over K, indexed by Option (none = g) -/
def PK : Option (Fin (m + 1)) → K[X]
  | none => (gg m).map (Int.castRingHom K)
  | some i => (ff m i.val).map (Int.castRingHom K)

/-- the integer polynomial for exponents b -/
def hZ (b : Option (Fin (m + 1)) → ℕ) : ℤ[X] := gg m ^ b none * ∏ i, ff m i.val ^ b (some i)

theorem prod_PK (b : Option (Fin (m + 1)) → ℕ) :
    ∏ j, PK K m j ^ b j = (hZ m b).map (Int.castRingHom K) := by
  rw [Fintype.prod_option, hZ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod]
  simp only [PK, Polynomial.map_pow]

theorem FK_pow (N : ℕ) : toKX K (FO K m ^ N) = ∏ j, PK K m j ^ N := by
  rw [prod_PK, map_pow, FO, toKX_intPoly, hZ, ← Polynomial.map_pow, FF, mul_pow, Finset.prod_pow]

theorem hZ_primitive (b : Option (Fin (m + 1)) → ℕ) : (hZ m b).IsPrimitive :=
  (pow_primitive _ (gg_primitive m) _).mul
    (prod_primitive _ _ fun i _ => pow_primitive _ (ff_primitive m i.val (by omega)) _)

theorem PK_irreducible (hK : Odd (Module.finrank ℚ K)) (j : Option (Fin (m + 1))) :
    Irreducible (PK K m j) := by
  cases j with
  | none => exact gg_irreducible_K hK m
  | some i => exact ff_irreducible_K hK m i.val (by omega)

theorem toKX_gO : toKX K (gO K m) = PK K m none := toKX_intPoly K _

theorem toKX_fO (i : Fin (m + 1)) : toKX K (fO K m i) = PK K m (some i) := toKX_intPoly K _

theorem zpow_sub_mul {F : Type*} [Field F] (x : F) (hx : x ≠ 0) (b a : ℕ) :
    x ^ ((b : ℤ) - a) * x ^ a = x ^ b := by
  rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

theorem unit_form (hK : Odd (Module.finrank ℚ K)) (u v : Loc K m) (N : ℕ) (hN : N ≠ 0)
    (huv : u * v = N) : ∃ c : 𝓞 K, ∃ k : ℤ, ∃ n : Fin (m + 1) → ℤ,
      u = algebraMap (𝓞 K)[X] (Loc K m) (C c) * (UU K m k n : Loc K m) := by
  classical
  obtain ⟨⟨p, t⟩, hu⟩ := IsLocalization.mk'_surjective (Submonoid.powers (FO K m)) u
  obtain ⟨⟨q, s⟩, hv⟩ := IsLocalization.mk'_surjective (Submonoid.powers (FO K m)) v
  obtain ⟨a, ha⟩ := t.prop
  obtain ⟨b, hb⟩ := s.prop
  simp only at hu hv ha hb
  -- p q = N F^(a+b)
  have h1 : p * q = (N : (𝓞 K)[X]) * (t * s) := by
    apply IsLocalization.injective (Loc K m) (powers_le K m)
    rw [← hu, ← hv, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul] at huv
    rw [huv, map_mul, map_natCast]; rfl
  have h2 : toKX K p ∣ ∏ j, PK K m j ^ (a + b) := by
    rw [← FK_pow, pow_add, ha, hb]
    have h3 : toKX K p ∣ C (N : K) * toKX K (↑t * ↑s) := by
      refine ⟨toKX K q, ?_⟩
      rw [← map_mul, h1]
      simp only [map_mul, map_natCast]
    have h4 := h3.mul_left (C (N : K)⁻¹)
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (by exact_mod_cast hN), C_1, one_mul] at h4
  obtain ⟨U, hU, bb, hbb⟩ := split_prod (PK K m) (a + b) Finset.univ
    (fun j _ => PK_irreducible K m hK j) (toKX K p) h2
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hU
  rw [prod_PK] at hbb
  have hr : IsIntegral ℤ r := integral_of_scaled K r p _ (hZ_primitive m bb) hbb
  let c : 𝓞 K := ⟨r, hr⟩
  refine ⟨c, (bb none : ℤ) - a, fun i => (bb (some i) : ℤ) - a, ?_⟩
  apply iota_injective K m
  have hF : toRF K (FO K m) ^ a ≠ 0 := pow_ne_zero _ (toRF_FO_unit K m).ne_zero
  apply mul_right_cancel₀ hF
  rw [← map_pow, ha, ← hu, iota_mk'_mul, map_mul, iota_algebraMap, iota_UU, ← ha, map_pow]
  have e1 : toRF K p = algebraMap K[X] (RatFunc K) (toKX K p) := rfl
  have e2 : toRF K (C c) = algebraMap K[X] (RatFunc K) (C r) := by
    simp [toRF, toKX]; rfl
  rw [e1, hbb, e2, FO_eq, map_mul (toRF K), map_prod (toRF K), mul_pow, ← Finset.prod_pow]
  simp only [hZ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, map_mul, map_pow,
    map_prod]
  have eg : toRF K (gO K m) = algebraMap K[X] (RatFunc K) ((gg m).map (Int.castRingHom K)) := by
    rw [toRF, RingHom.comp_apply, toKX_gO]; rfl
  have ef : ∀ i : Fin (m + 1), toRF K (fO K m i) =
      algebraMap K[X] (RatFunc K) ((ff m i.val).map (Int.castRingHom K)) := by
    intro i; rw [toRF, RingHom.comp_apply, toKX_fO]; rfl
  simp only [eg, ef]
  have hg0 : algebraMap K[X] (RatFunc K) ((gg m).map (Int.castRingHom K)) ≠ 0 := by
    rw [← eg]; exact toRF_gO_ne K m
  have hf0 : ∀ i : Fin (m + 1), algebraMap K[X] (RatFunc K) ((ff m i.val).map (Int.castRingHom K)) ≠ 0 := by
    intro i; rw [← ef]; exact toRF_fO_ne K m i
  rw [mul_assoc]
  congr 1
  rw [mul_mul_mul_comm, zpow_sub_mul _ hg0, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (zpow_sub_mul _ (hf0 i) _ _).symm

end
end COF
