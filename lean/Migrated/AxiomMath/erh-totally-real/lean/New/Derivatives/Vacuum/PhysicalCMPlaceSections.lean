import New.Derivatives.Vacuum.ThetaPushforward

/-! # The local section of a prescribed fractional generator -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety
open scoped TensorProduct

namespace ERH.VacuumDescent.ThetaPushforward

/-- If the denominator of an arithmetic section is a local unit, the local model
has a section with the exact readings of that arithmetic section. Both readings
are taken over the same point of the original scheme, also on the zero divisor. -/
theorem exists_localSection_of_fraction
    {U R K C : Type} [CommRing U] [CommRing R] [Field K] [Field C] [Algebra U K]
    (B : Over (Spec (.of U))) {I : Type} (L : LineBundle B.left I)
    (g : U →+* R) (ι : R →+* C) (σ : K →+* C) (compat : ι.comp g = σ.comp (algebraMap U K))
    (d : U) (unit : IsUnit (g d)) (w : L.H0 U) :
    let A := (Over.pullback (specMap g)).obj B
    let v : A.left ⟶ B.left := pullback.fst B.hom (specMap g)
    ∃ t : (L.pull v).H0 R, ∀ y : Over.mk (specMap σ) ⟶ schemeOver (S := K) B,
      ∃ x : Over.mk (specMap ι) ⟶ A, x.left ≫ v = y.left ≫ projection (S := K) B ∧
        ∀ i, t.val i (.of C) x.left = (extend K B L ((algebraMap U K d)⁻¹ ⊗ₜ[U] w)).val i (.of C) y.left := by
  intro A v
  let π := projection (S := K) B
  let V := schemeOver (S := K) B
  let T := pullSections (X := B) (X' := A) (f := v) g pullback.condition (rfl : L.pull v = _)
  refine ⟨(↑(unit.unit⁻¹) : R) • T w, fun y ↦ ?_⟩
  have base : specMap ι ≫ specMap g = specMap σ ≫ specMap (algebraMap U K) :=
    (ModelDescent.spMap_comp_eq compat).trans (ModelDescent.spMap_comp_eq rfl).symm
  have square : (y.left ≫ π) ≫ B.hom = specMap ι ≫ specMap g := by
    rw [Category.assoc, show π ≫ B.hom = V.hom ≫ specMap (algebraMap U K) from pullback.condition,
      ← Category.assoc, Over.w y]
    exact base.symm
  let x : Over.mk (specMap ι) ⟶ A := Over.homMk (pullback.lift (y.left ≫ π) (specMap ι) square) (pullback.lift_snd ..)
  have proj : x.left ≫ v = y.left ≫ π := pullback.lift_fst ..
  refine ⟨x, proj, fun i ↦ ?_⟩
  change (Spec.preimage (x.left ≫ A.hom)).hom (↑(unit.unit⁻¹) : R) * w.val i (.of C) (x.left ≫ v) =
    (Spec.preimage (y.left ≫ V.hom)).hom (algebraMap U K d)⁻¹ * w.val i (.of C) (y.left ≫ π)
  rw [proj, Over.w x, Over.w y]
  change (Spec.preimage (specMap ι)).hom (↑(unit.unit⁻¹) : R) * _ =
    (Spec.preimage (specMap σ)).hom (algebraMap U K d)⁻¹ * _
  simp only [specMap, Spec.preimage_map, CommRingCat.hom_ofHom, map_units_inv, IsUnit.unit_spec, map_inv₀]
  exact congrArg (fun z : C ↦ z⁻¹ * w.val i (.of C) (y.left ≫ π)) (RingHom.congr_fun compat d)

end ERH.VacuumDescent.ThetaPushforward

namespace ERH.VacuumDescent.CubicalFibreModel

open NumberField

open scoped nonZeroDivisors in
/-- Outside a single rational denominator, every embedding of the marked coefficient
field extends to the chosen valuation ring and the section denominator is a unit. -/
theorem signedPlaceLocalization {K : Type} [Field K] [NumberField K]
    {a : 𝓞 K} (ha : a ≠ 0) (U : Subalgebra (𝓞 K) K) [IsLocalization.Away a U] (d : U⁰) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (σ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬p ∣ N → ∃ g : U →+* embValRing (p := p),
        embValRing.subtype.comp g = σ.comp U.val.toRingHom ∧ IsUnit (g d) := by
  obtain ⟨⟨b, v⟩, eq⟩ := IsLocalization.surj (Submonoid.powers a) (d : U)
  have hb : b ≠ 0 := by
    intro h
    have zero : (d : U) * algebraMap (𝓞 K) U v = 0 := by simpa [h] using eq
    exact (mul_ne_zero (nonZeroDivisors.ne_zero d.property) (IsLocalization.map_units U v).ne_zero) zero
  let J : Ideal (𝓞 K) := Ideal.span {a * b}
  have hj : J ≠ ⊥ := by simpa [J, Ideal.span_singleton_eq_bot] using mul_ne_zero ha hb
  have divides : a * b ∣ (J.absNorm : 𝓞 K) := Ideal.mem_span_singleton.mp J.absNorm_mem
  refine ⟨J.absNorm, fun h ↦ hj (Ideal.absNorm_eq_zero_iff.mp h), ?_⟩
  intro σ p hp place good
  let f := (σ.comp (algebraMap (𝓞 K) K)).codRestrict (embValRing (p := p)).toSubring
    (norm_ringOfIntegers_le (ιₚ.comp σ))
  have nunit : IsUnit (J.absNorm : embValRing (p := p)) := by
    rw [← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
    change ¬ ‖ιₚ (J.absNorm : ℂ)‖ < 1
    rw [map_natCast, (hp.out.coprime_iff_not_dvd.mpr good).norm_natCast_eq_one ℂ_[p]]
    exact lt_irrefl _
  have ab : IsUnit (f a * f b) := isUnit_of_dvd_unit (by simpa only [map_mul, map_natCast] using map_dvd f divides) nunit
  let g : U →+* embValRing (p := p) := IsLocalization.Away.lift a (isUnit_of_mul_isUnit_left ab)
  have cmp : g.comp (algebraMap (𝓞 K) U) = f := IsLocalization.Away.lift_comp a _
  refine ⟨g, IsLocalization.ringHom_ext (Submonoid.powers a) ?_, ?_⟩
  · rw [RingHom.comp_assoc, cmp]
    rfl
  · apply isUnit_of_mul_isUnit_left (y := g (algebraMap (𝓞 K) U v))
    rw [← map_mul, eq]
    change IsUnit ((g.comp (algebraMap (𝓞 K) U)) b)
    rw [cmp]
    exact isUnit_of_mul_isUnit_right ab

end ERH.VacuumDescent.CubicalFibreModel
