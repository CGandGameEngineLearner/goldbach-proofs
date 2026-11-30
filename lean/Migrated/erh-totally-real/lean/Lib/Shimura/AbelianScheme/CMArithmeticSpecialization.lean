import Lib.General.Algebra.IntegralLocalSpecialization
import Lib.Shimura.AbelianScheme.CMPrincipalLocalization
import Lib.Shimura.AbelianScheme.CMRestrictedValuation

/-! # Specializing model coefficients on an arithmetic principal open

The coefficients of the generic comparison live in a finite type algebra over
the base field. Only the coefficients of the integral model have to be integral.
The two specialization maps agree on the latter, and the open contains the
centre of the original valuation on the chosen arithmetic field. -/

noncomputable section

open IsDedekindDomain IsLocalRing NumberField
namespace ERH.CMReduction

/-- Specialize the generic comparison and the integral model simultaneously,
preserving a prescribed nonzero denominator on the generic side. -/
theorem exists_arithmetic_open_specialization {F Ω V R S : Type}
    [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CharZero V] [Finite (ResidueField V)]
    [Algebra V Ω] [IsFractionRing V Ω]
    [CommRing R] [IsDomain R] [Algebra F R] [Algebra.FiniteType F R]
    [CommRing S] [Algebra.FiniteType ℤ S]
    (ψ : R →ₐ[F] Ω) (inj : Function.Injective ψ) (α : S →+* R)
    (integral : ∀ x, ψ (α x) ∈ Set.range (algebraMap V Ω)) {g : R} (hg : g ≠ 0) :
    ∃ (L : IntermediateField F Ω) (_ : FiniteDimensional F L) (φ : R →ₐ[F] L)
      (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) (_ : r ∉ w.asIdeal)
      (U : Subalgebra (𝓞 L) L) (_ : IsLocalization.Away r U) (f : S →+* U),
      φ g ≠ 0 ∧ U.val.toRingHom.comp f = φ.toRingHom.comp α ∧
      ∀ z : 𝓞 L, z ∈ w.asIdeal ↔ ∃ y ∈ maximalIdeal V, algebraMap V Ω y = (z : L) := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := ℤ) (A := S)
  have h (x : R) (hx : x ∈ t.image α) : ψ x ∈ Set.range (algebraMap V Ω) := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact integral y
  obtain ⟨L, fin, φ, hφ, hval⟩ := exists_integral_local_specialization
    (V := V) inferInstance ψ inj (t.image α) h hg
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  let _ : NumberField L := ⟨⟩
  obtain ⟨w, T, loc, hT, centre⟩ := exists_restricted_localization (V := V) L.val.toRingHom
  let τ := φ.toRingHom.comp α
  have lands (x : S) : τ x ∈ T := by
    have hx : x ∈ Algebra.adjoin ℤ (t : Set S) := ht ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem z hz => exact (hT _).mpr (hval _ (Finset.mem_image_of_mem _ hz))
    | algebraMap z => simp
    | add x y _ _ hx hy => exact map_add τ x y ▸ T.add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul τ x y ▸ T.mul_mem hx hy
  let M := w.asIdeal.primeCompl
  obtain ⟨r, U, away, _, f, eq⟩ := exists_principal_localization_for_map (𝓞 L) L M
    w.asIdeal.primeCompl_le_nonZeroDivisors T T.val S (τ.codRestrict T lands)
  exact ⟨L, fin, φ, w, r, r.2, U, away, f, hφ, eq, centre⟩

end ERH.CMReduction
