import Lib.Shimura.AbelianScheme.CMTypeSpecialization
import Lib.General.Geometry.PointsOfProperSchemes

/-! # Specialization preserving a finite list of point equalities

The equalizer of two sections of a separated scheme is closed. For each
inequality seen at the original complex point, keep a nonzero element of
its defining ideal invertible. One number-field specialization then preserves
both directions of every equality and fixes all algebraic coefficients.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace ERH.CMReduction

private theorem specialize_ideals {R J : Type} [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
    [Fintype J] (i : R →ₐ[ℚ] ℂ) (inj : Function.Injective i) (I : J → Ideal R) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (s : R →+* F),
      (∀ x, IsAlgebraic ℚ (i x) → (s x : ℂ) = i x) ∧
        ∀ j, I j ≤ RingHom.ker (F.val.toRingHom.comp s) ↔ I j ≤ RingHom.ker i.toRingHom := by
  classical
  let bad := {j : J // ¬ I j ≤ RingHom.ker i.toRingHom}
  choose t ht hn using fun j : bad ↦ IsConcreteLE.not_le_iff_exists.mp j.property
  let r := ∏ j : bad, t j
  have nonzero : i r ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hn j
  let φ : Localization.Away r →+* ℂ := IsLocalization.Away.lift r (Ne.isUnit nonzero)
  have hφ : φ.comp (algebraMap R _) = i.toRingHom := IsLocalization.Away.lift_comp r _
  have : Algebra.FiniteType ℚ (Localization.Away r) := (inferInstance : Algebra.FiniteType ℚ R).trans
    (inferInstance : Algebra.FiniteType R (Localization.Away r))
  obtain ⟨F, fin, σ, fixed⟩ := exists_specialization_fixing_algebraic_values φ.toRatAlgHom
  let _ : NumberField F := ⟨⟩
  let s := σ.comp (algebraMap R (Localization.Away r))
  have hi (x : R) : φ (algebraMap R (Localization.Away r) x) = i x := RingHom.congr_fun hφ x
  refine ⟨F, inferInstance, s, fun x hx ↦ (fixed _ (by simpa only [RingHom.toRatAlgHom_apply, hi] using hx)).trans (hi x), ?_⟩
  intro j
  constructor
  · intro h
    by_contra fails
    let a : bad := ⟨j, fails⟩
    have unit : IsUnit (s r) := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).map σ
    have each : s (t a) ≠ 0 := by
      have e := unit.ne_zero
      rw [show s r = ∏ k : bad, s (t k) from map_prod s _ _] at e
      exact Finset.prod_ne_zero_iff.mp e _ (Finset.mem_univ _)
    exact each (F.val.injective (h (ht a)))
  · intro h x hx
    have eqx : x = 0 := inj ((h hx).trans (map_zero i).symm)
    simp [eqx]

/-- All equalities between the listed pairs of points survive specialization,
including their converses. The same arithmetic point fixes the full algebraic
part of the specified complex coefficient map. -/
theorem exists_specialization_preserving_point_equations {R J : Type} [CommRing R]
    [Algebra ℚ R] [Algebra.FiniteType ℚ R] [Fintype J] (i : R →ₐ[ℚ] ℂ) (inj : Function.Injective i)
    {X : Scheme.{0}} [X.IsSeparated] (x y : J → (Spec (.of R) ⟶ X)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (s : R →+* F),
      (∀ a, IsAlgebraic ℚ (i a) → (s a : ℂ) = i a) ∧ ∀ j,
        (New.specMap (F.val.toRingHom.comp s) ≫ x j = New.specMap (F.val.toRingHom.comp s) ≫ y j) ↔
          New.specMap i.toRingHom ≫ x j = New.specMap i.toRingHom ≫ y j := by
  classical
  choose I _ hI using fun j ↦ New.Variety.exists_ideal_le_ker_iff_factors (diag X) (prod.lift (x j) (y j))
  obtain ⟨F, _, s, fixed, checks⟩ := specialize_ideals i inj I
  refine ⟨F, inferInstance, s, fixed, fun j ↦ ?_⟩
  have factor {A : Type} [CommRing A] (f : R →+* A) :
      I j ≤ RingHom.ker f ↔ New.specMap f ≫ x j = New.specMap f ≫ y j := by
    rw [hI j f]
    simp [prod.hom_ext_iff]
  exact (factor _).symm.trans ((checks j).trans (factor _))

end ERH.CMReduction
