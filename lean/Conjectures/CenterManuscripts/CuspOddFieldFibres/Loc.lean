import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Content

/-! The ring Loc = O_K[S][1/F] and its embedding into RatFunc K. -/

open Polynomial NumberField

namespace COF
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

/-- F with coefficients in O_K -/
def FO : (𝓞 K)[X] := (FF m).map (Int.castRingHom (𝓞 K))

abbrev Loc := Localization.Away (FO K m)

/-- polynomials over O_K as polynomials over K -/
def toKX : (𝓞 K)[X] →+* K[X] := Polynomial.mapRingHom (algebraMap (𝓞 K) K)

def toRF : (𝓞 K)[X] →+* RatFunc K := (algebraMap K[X] (RatFunc K)).comp (toKX K)

theorem toKX_injective : Function.Injective (toKX K) :=
  Polynomial.map_injective _ (IsFractionRing.injective (𝓞 K) K)

theorem toRF_injective : Function.Injective (toRF K) :=
  (IsFractionRing.injective K[X] (RatFunc K)).comp (toKX_injective K)

theorem toKX_intPoly (p : ℤ[X]) :
    toKX K (p.map (Int.castRingHom (𝓞 K))) = p.map (Int.castRingHom K) := by
  rw [toKX, coe_mapRingHom, Polynomial.map_map]; congr 1

theorem FF_ne (m : ℕ) : FF m ≠ 0 := (FF_primitive m).ne_zero

theorem FK_ne : (FF m).map (Int.castRingHom K) ≠ 0 := by
  intro h
  exact FF_ne m (Polynomial.map_injective _ (RingHom.injective_int _) (by rw [h, Polynomial.map_zero]))

theorem FO_ne : FO K m ≠ 0 := by
  intro h; apply FK_ne K m; rw [← toKX_intPoly, ← FO, h, map_zero]

theorem toRF_FO_unit : IsUnit (toRF K (FO K m)) := by
  apply IsUnit.mk0
  intro h
  exact FO_ne K m (toRF_injective K (by rw [h, map_zero]))

/-- the embedding of Loc into the rational functions -/
def iota : Loc K m →+* RatFunc K := IsLocalization.Away.lift (FO K m) (toRF_FO_unit K m)

theorem iota_algebraMap (p : (𝓞 K)[X]) : iota K m (algebraMap _ _ p) = toRF K p := by
  rw [iota, IsLocalization.Away.lift, IsLocalization.lift_eq]

theorem powers_le : Submonoid.powers (FO K m) ≤ nonZeroDivisors (𝓞 K)[X] :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (FO_ne K m)

theorem iota_injective : Function.Injective (iota K m) := by
  rw [iota, IsLocalization.Away.lift, IsLocalization.lift_injective_iff]
  intro x y
  constructor
  · intro h; rw [IsLocalization.injective (Loc K m) (powers_le K m) h]
  · intro h; rw [toRF_injective K h]

instance : IsDomain (Loc K m) := (iota_injective K m).isDomain

instance : CharZero (Loc K m) :=
  ⟨fun a b h => by
    have := congrArg (iota K m) h
    simp only [map_natCast] at this
    exact_mod_cast this⟩

instance : IsIntegrallyClosed (Loc K m) :=
  isIntegrallyClosed_of_isLocalization (R := (𝓞 K)[X]) (Loc K m) _ (powers_le K m)

/-- rational numbers which are algebraic integers are integers -/
theorem rat_of_integral (q : ℚ) (h : IsIntegral ℤ (algebraMap ℚ K q)) : ∃ n : ℤ, q = n := by
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ)
      (algebraMap ℚ K).injective).mp h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  exact ⟨n, by rw [← hn]; simp⟩

theorem integral_of_scaled (a : K) (p : (𝓞 K)[X]) (h : ℤ[X]) (hp : h.IsPrimitive)
    (he : toKX K p = C a * h.map (Int.castRingHom K)) : IsIntegral ℤ a := by
  have := content_mem (integralClosure ℤ K).toSubring a h hp (by
    intro j
    have hj := congrArg (fun q => q.coeff j) he
    simp only [toKX, coe_mapRingHom, coeff_map, coeff_C_mul, eq_intCast] at hj
    rw [← hj]
    exact RingOfIntegers.isIntegral_coe _)
  exact this

theorem not_unit_219 : ¬ IsUnit (219 : Loc K m) := by
  rintro ⟨u, hu⟩
  obtain ⟨⟨p, t⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers (FO K m))
    (u⁻¹ : (Loc K m)ˣ).val
  obtain ⟨n, hn⟩ := t.prop
  simp only at hz hn
  have h1 : (219 : Loc K m) * IsLocalization.mk' (Loc K m) p t = 1 := by
    rw [hz, ← hu]; simp
  have h2 : algebraMap (𝓞 K)[X] (Loc K m) (219 * p) = algebraMap (𝓞 K)[X] (Loc K m) t := by
    have := IsLocalization.mk'_spec (Loc K m) p t
    rw [map_mul, map_ofNat, ← this, ← mul_assoc, h1, one_mul]
  have h3 := IsLocalization.injective (Loc K m) (powers_le K m) h2
  rw [← hn] at h3
  have h4 : toKX K p = C (1 / 219 : K) * (FF m ^ n).map (Int.castRingHom K) := by
    have := congrArg (toKX K) h3
    rw [FO, ← Polynomial.map_pow, toKX_intPoly, map_mul, map_ofNat] at this
    rw [← this, ← mul_assoc, show (219 : K[X]) = C 219 from (map_ofNat C 219).symm, ← C_mul]
    norm_num
  have h5 := integral_of_scaled K _ p _ (pow_primitive _ (FF_primitive m) n) h4
  obtain ⟨z, hz⟩ := rat_of_integral K (1 / 219) (by simpa using h5)
  have : (1 / 219 : ℚ) * 219 = z * 219 := by rw [hz]
  norm_num at this
  have h6 : (z : ℚ) * 219 = 1 := by linarith
  have h7 : z * 219 = 1 := by exact_mod_cast h6
  omega

theorem iota_mk'_mul (p : (𝓞 K)[X]) (t : Submonoid.powers (FO K m)) :
    iota K m (IsLocalization.mk' (Loc K m) p t) * toRF K t = toRF K p := by
  have := congrArg (iota K m) (IsLocalization.mk'_spec (Loc K m) p t)
  rwa [map_mul, iota_algebraMap, iota_algebraMap] at this

theorem const_integral (z : Loc K m) (a : K) (h : iota K m z = algebraMap K (RatFunc K) a) :
    IsIntegral ℤ a := by
  obtain ⟨⟨p, t⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers (FO K m)) z
  obtain ⟨n, hn⟩ := t.prop
  simp only at hz hn
  have h1 := iota_mk'_mul K m p t
  rw [hz, h, ← hn, toRF, RingHom.comp_apply, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq, ← map_mul] at h1
  have h2 := IsFractionRing.injective K[X] (RatFunc K) h1
  apply integral_of_scaled K a p _ (pow_primitive _ (FF_primitive m) n)
  rw [← h2, FO, ← Polynomial.map_pow, toKX_intPoly]

end
end COF
