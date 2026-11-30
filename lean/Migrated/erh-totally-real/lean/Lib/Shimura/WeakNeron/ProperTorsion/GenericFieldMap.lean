import Lib.Shimura.WeakNeron.ProperTorsion.GenericSections
/-! # Pullback on the function field and the rank of a finite flat cover -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion.GenericDegree

variable {k : Type} [Field k] {B : Over (Spec (.of k))} [IsIntegral B.left]

theorem rankAtStalk_bot {A C : Type} [CommRing A] [IsDomain A] [AddCommGroup C] [Module A C] :
    Module.rankAtStalk (R := A) C ⊥ = Module.finrank A C := by
  have h : (⊥ : PrimeSpectrum A).asIdeal.primeCompl ≤ nonZeroDivisors A := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ Ideal.zero_mem _)
  rw [Module.rankAtStalk, IsLocalization.finrank_eq _ _ h]
  exact IsLocalizedModule.finrank_eq _ (LocalizedModule.mkLinearMap _ C) h

/-- Keep the two fields abstract while installing the scalar action of the
given homomorphism, including for an endomorphism of one field. -/
def ringDegree {L M : Type} [Field L] [Field M] (φ : L →+* M) : ℕ :=
  letI := φ.toAlgebra
  Module.finrank L M

theorem finrank_at_generic {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [Flat f] [Surjective f] [LocallyOfFinitePresentation f]
    (x : Y) :
    ringDegree (RationalUnits.fieldMap f (specializes_of_eq (generic_eq_of_surjective f))) = f.finrank x := by
  let := (RationalUnits.fieldMap f (specializes_of_eq (generic_eq_of_surjective f))).toAlgebra
  change Module.finrank Y.functionField X.functionField = f.finrank x
  obtain ⟨_, ⟨U, hU, rfl⟩, h, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint Y)) isOpen_univ
  change IsAffineOpen U at hU
  have h' : genericPoint X ∈ f ⁻¹ᵁ U := by
    change f (genericPoint X) ∈ U
    rw [generic_eq_of_surjective]; exact h
  have : Nonempty U := ⟨⟨_,h⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_,h'⟩⟩
  let := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hU
  have : Module.Flat Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := by
    have hh := f.flat_appLE hU (hU.preimage f) le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at hh
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  have := functionField_isFractionRing_of_isAffineOpen X _ (hU.preimage f)
  let : Algebra Γ(Y, U) X.functionField :=
    ((algebraMap Y.functionField X.functionField).comp (algebraMap Γ(Y, U) Y.functionField)).toAlgebra
  have : IsScalarTower Γ(Y, U) Y.functionField X.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField := IsScalarTower.of_algebraMap_eq fun a =>
    RationalUnits.fieldMap_germ f _ h h' a
  have hp : IsPullback (hU.preimage f).fromSpec (Spec.map (f.app U)) f hU.fromSpec :=
    (IsOpenImmersion.isPullback _ _ _ _ (by
      rw [Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec f hU (hU.preimage f)])
      (by simp)).flip
  rw [IsFractionRing.finrank_eq Γ(Y, U) Y.functionField Γ(X, f ⁻¹ᵁ U) X.functionField, ← rankAtStalk_bot]
  refine Eq.trans (Scheme.Hom.finrank_SpecMap_algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) _).symm
    ((Scheme.Hom.finrank_of_isPullback _ _ _ _ hp _).trans ?_)
  exact (Scheme.Hom.isLocallyConstant_finrank f).apply_eq_of_preconnectedSpace _ _

private theorem finrank_over_fieldRange {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (e : L →ₐ[K] M) :
    ringDegree e.toRingHom = Module.finrank e.fieldRange M := by
  let := e.toRingHom.toAlgebra
  change Module.finrank L M = _
  refine Algebra.finrank_eq_of_equiv_equiv e.equivFieldRange.toRingEquiv (RingEquiv.refl M) (RingHom.ext fun x => ?_)
  exact e.equivFieldRange_apply_coe x

theorem fieldRange_finrank (f : B ⟶ B) [IsFinite f.left] [Flat f.left] [Surjective f.left]
    [LocallyOfFinitePresentation f.left] (x : B.left) :
    letI := (baseMap B).toAlgebra
    Module.finrank (endMap f (generic_eq_of_surjective f.left)).fieldRange B.left.functionField =
      f.left.finrank x := by
  let := (baseMap B).toAlgebra
  let e := endMap f (generic_eq_of_surjective f.left)
  have he : e.toRingHom = RationalUnits.fieldMap f.left (specializes_of_eq (generic_eq_of_surjective f.left)) := rfl
  calc
    _ = ringDegree e.toRingHom := (finrank_over_fieldRange e).symm
    _ = ringDegree (RationalUnits.fieldMap f.left (specializes_of_eq (generic_eq_of_surjective f.left))) := congrArg ringDegree he
    _ = _ := finrank_at_generic f.left x

end New.WeakNeron.ProperTorsion.GenericDegree
