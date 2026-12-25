import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Polys2

open Polynomial

namespace QSF
noncomputable section

lemma powers_le (m : ℕ) : Submonoid.powers (FP m) ≤ nonZeroDivisors ℤ[X] := by
  rintro x ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (FP_ne_zero m))

instance Bl_isDomain (m : ℕ) : IsDomain (Bl m) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le m)

lemma bl_injective (m : ℕ) : Function.Injective (algebraMap ℤ[X] (Bl m)) :=
  IsLocalization.injective (Bl m) (powers_le m)

instance Bl_charZero (m : ℕ) : CharZero (Bl m) := charZero_of_injective_algebraMap (bl_injective m)

instance Bl_isIntegrallyClosed (m : ℕ) : IsIntegrallyClosed (Bl m) :=
  isIntegrallyClosed_of_isLocalization (Bl m) (Submonoid.powers (FP m)) (powers_le m)

lemma isUnit_FP (m : ℕ) : IsUnit (algebraMap ℤ[X] (Bl m) (FP m)) :=
  IsLocalization.Away.algebraMap_isUnit (FP m)

lemma GG_dvd_FP (m : ℕ) : GG m ∣ FP m := ⟨_, rfl⟩

lemma FF_dvd_FP (m : ℕ) (i : Fin (m + 1)) : FF m i ∣ FP m :=
  Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun j : Fin (m + 1) => FF m j) (Finset.mem_univ i)) _

lemma isUnit_GG (m : ℕ) : IsUnit (algebraMap ℤ[X] (Bl m) (GG m)) :=
  isUnit_of_dvd_unit (map_dvd _ (GG_dvd_FP m)) (isUnit_FP m)

lemma isUnit_FF (m : ℕ) (i : Fin (m + 1)) : IsUnit (algebraMap ℤ[X] (Bl m) (FF m i)) :=
  isUnit_of_dvd_unit (map_dvd _ (FF_dvd_FP m i)) (isUnit_FP m)

/-- the unit G of Bl -/
def uG (m : ℕ) : (Bl m)ˣ := (isUnit_GG m).unit

/-- the unit F_i of Bl -/
def uF (m : ℕ) (i : Fin (m + 1)) : (Bl m)ˣ := (isUnit_FF m i).unit

@[simp] lemma uG_val (m : ℕ) : ((uG m : (Bl m)ˣ) : Bl m) = algebraMap ℤ[X] (Bl m) (GG m) := rfl

@[simp] lemma uF_val (m : ℕ) (i : Fin (m + 1)) :
    ((uF m i : (Bl m)ˣ) : Bl m) = algebraMap ℤ[X] (Bl m) (FF m i) := rfl

/-- Z[X] into Q(X) -/
def iZ : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))

lemma iZ_injective : Function.Injective iZ := by
  intro a b h
  have h1 := RatFunc.algebraMap_injective ℚ h
  exact Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) h1

/-- the embedding of Bl into Q(X) -/
def iota (m : ℕ) : Bl m →+* RatFunc ℚ :=
  IsLocalization.Away.lift (FP m) (g := iZ)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ iZ_injective).mpr (FP_ne_zero m)))

@[simp] lemma iota_algebraMap (m : ℕ) (p : ℤ[X]) : iota m (algebraMap ℤ[X] (Bl m) p) = iZ p :=
  IsLocalization.Away.lift_eq _ _ _

lemma iota_injective (m : ℕ) : Function.Injective (iota m) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨n, a, eq⟩ := IsLocalization.Away.surj (FP m) b
  have e2 := congrArg (iota m) eq
  rw [map_mul, hb, zero_mul, iota_algebraMap] at e2
  have ha : a = 0 := (map_eq_zero_iff _ iZ_injective).mp e2.symm
  rw [ha, map_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ ((isUnit_FP m).ne_zero))

lemma iZ_eq (p : ℤ[X]) : iZ p = algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := rfl

lemma prim_pow (p : ℤ[X]) (hp : p.IsPrimitive) (n : ℕ) : (p ^ n).IsPrimitive := by
  induction n with
  | zero => rw [pow_zero]; exact isPrimitive_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- elements of Bl that are rational constants are integers (adapted from CuspSystemEncoding) -/
lemma iota_const (m : ℕ) (z : Bl m) (q : ℚ)
    (h : iota m z = algebraMap ℚ (RatFunc ℚ) q) : ∃ k : ℤ, q = k := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (FP m) z
  have h1 := congrArg (iota m) e
  rw [map_mul, map_pow, h, iota_algebraMap, iota_algebraMap] at h1
  set P := FP m ^ n with hP
  have hq : algebraMap ℚ (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) (C q) :=
    IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) q
  have h2 : C q * P.map (Int.castRingHom ℚ) = a.map (Int.castRingHom ℚ) := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, hP, Polynomial.map_pow, map_pow, ← hq]
    exact h1
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact q.reduced
  have hdiv : ∀ i, (q.den : ℤ) ∣ P.coeff i := by
    intro i
    have h3 := congrArg (fun p => p.coeff i) h2
    simp only [coeff_C_mul, coeff_map, eq_intCast] at h3
    have h4 : ((q.num * P.coeff i : ℤ) : ℚ) = ((q.den * a.coeff i : ℤ) : ℚ) := by
      push_cast
      rw [← h3, ← mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
    have h5 : q.num * P.coeff i = q.den * a.coeff i := by exact_mod_cast h4
    exact hcop.dvd_of_dvd_mul_left ⟨a.coeff i, h5⟩
  have hu := prim_pow _ (FP_isPrimitive m) n (q.den : ℤ) ((C_dvd_iff_dvd_coeff _ _).mpr hdiv)
  have hd : q.den = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp hd).symm⟩

lemma FPpow_unit (m n : ℕ) : IsUnit (algebraMap ℤ[X] (Bl m) (FP m) ^ n) := (isUnit_FP m).pow n

/-- 73 is not a unit of Bl (adapted from CuspSystemEncoding) -/
lemma not_unit_73 (m : ℕ) : ¬ IsUnit (73 : Bl m) := by
  rintro ⟨w, hw⟩
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (FP m) (((w⁻¹ : (Bl m)ˣ)) : Bl m)
  have h1 : algebraMap ℤ[X] (Bl m) (C 73 * a) = algebraMap ℤ[X] (Bl m) (FP m ^ n) := by
    rw [map_mul, ← e, map_pow, ← mul_assoc]
    have : algebraMap ℤ[X] (Bl m) (C 73) = (w : Bl m) := by rw [hw]; simp [map_ofNat]
    rw [this, Units.mul_inv, one_mul]
  have h2 := bl_injective m h1
  have hu := prim_pow _ (FP_isPrimitive m) n 73 ⟨a, h2.symm⟩
  norm_num [Int.isUnit_iff] at hu

end
end QSF
