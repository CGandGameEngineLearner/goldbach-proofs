import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.FiniteType

/-! # A principal open containing the finite data of a generic model -/
noncomputable section
open scoped nonZeroDivisors
namespace ERH.CMReduction

/-- Finitely many defining equations that are integral in a localization
already extend over a principal open with denominator in the same submonoid. -/
theorem exists_principal_localization_for_map (R K : Type) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (M : Submonoid R) (regM : M ≤ R⁰)
    (T : Type) [CommRing T] [Algebra R T] [IsLocalization M T] (j : T →ₐ[R] K)
    (S : Type) [CommRing S] [Algebra.FiniteType ℤ S] (i : S →+* T) :
    ∃ (r : M) (U : Subalgebra R K), IsLocalization.Away r.val U ∧
      IsFractionRing U K ∧ ∃ f : S →+* U, U.val.toRingHom.comp f = j.toRingHom.comp i := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := S)
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples M s i
  have reg : Submonoid.powers r.val ≤ R⁰ := Submonoid.powers_le.mpr (regM r.2)
  let U := Localization.subalgebra K (Submonoid.powers r.val) reg
  let T₀ := subalgebraOfSubring (U.toSubring.comap (j.toRingHom.comp i))
  have le : (⊤ : Subalgebra ℤ S) ≤ T₀ := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨a, ha⟩ := hr x hx
    change ∃ (a d : R) (h : d ∈ Submonoid.powers r.val),
      j (i x) = IsLocalization.mk' K a ⟨d, reg h⟩
    refine ⟨a, r, Submonoid.mem_powers _, ?_⟩
    rw [IsFractionRing.mk'_eq_div, eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      (nonZeroDivisors.ne_zero (regM r.2)))]
    have eqn := congrArg j ha.symm
    simpa only [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm] using eqn
  let f := (j.toRingHom.comp i).codRestrict U (fun x ↦ le (show x ∈ (⊤ : Subalgebra ℤ S) from trivial))
  exact ⟨r, U, inferInstance, inferInstance, f, rfl⟩

/-- A finitely generated subring of a fraction field is contained, with its
specified embedding, in one principal localization of the original domain. -/
theorem exists_principal_localization_containing (R K : Type) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Subring K) [Algebra.FiniteType ℤ S] :
    ∃ (r : R) (_ : r ≠ 0) (U : Subalgebra R K), IsLocalization.Away r U ∧
      IsFractionRing U K ∧ S ≤ U.toSubring := by
  obtain ⟨r,U,loc,frac,f,eqn⟩ := exists_principal_localization_for_map R K R⁰ le_rfl K
    (AlgHom.id R K) S S.subtype
  refine ⟨r, nonZeroDivisors.ne_zero r.2, U, loc, frac, fun x hx ↦ ?_⟩
  have hx' : (f ⟨x,hx⟩ : K) = x := RingHom.congr_fun eqn ⟨x,hx⟩
  rw [← hx']
  exact (f ⟨x,hx⟩).2

end ERH.CMReduction
