import Lib.Shimura.AbelianScheme.Basic

/-! # Split tori, their coordinates and their smooth relative dimension -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct Pointwise
namespace New.WeakNeron.ProperTorsion

universe u

abbrev ZU : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)

noncomputable abbrev torusRing (R : CommRingCat.{u}) (X : Type u) [AddCommGroup X] : CommRingCat.{u} :=
  CommRingCat.of (AddMonoidAlgebra R X)

noncomputable instance (R : CommRingCat.{u}) (X : Type u) [AddCommGroup X] :
    HopfAlgebra R (torusRing R X) :=
  inferInstanceAs (HopfAlgebra R (AddMonoidAlgebra R X))

noncomputable abbrev splitTorusAff (R : CommRingCat.{u}) (X : Type u) [AddCommGroup X] :
    Over (Spec R) :=
  (Spec (torusRing R X)).asOver (Spec R)

noncomputable def toZ (S : Scheme.{u}) : S ⟶ Spec ZU := specULiftZIsTerminal.from S

noncomputable def splitTorus (S : Scheme.{u}) (X : Type u) [AddCommGroup X] : Over S :=
  (Over.pullback (toZ S)).obj (splitTorusAff ZU X)

noncomputable instance (S : Scheme.{u}) (X : Type u) [AddCommGroup X] :
    GrpObj (splitTorus S X) :=
  Functor.grpObjObj

noncomputable abbrev Gm (S : Scheme.{u}) : Over S := splitTorus S (ULift.{u} ℤ)


open AddMonoidAlgebra

theorem ringHom_uliftInt_ext {A : Type*} [Semiring A] (f g : ULift.{u} ℤ →+* A) : f = g := by
  ext x
  exact RingHom.congr_fun (RingHom.ext_int (f.comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm.toRingHom)
       (g.comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm.toRingHom)) x.down

theorem ringHom_ext_ZU {A Y : Type*} [Semiring A] [AddCommGroup Y]
    {f g : AddMonoidAlgebra (ULift.{u} ℤ) Y →+* A} (h : ∀ y, f (single y 1) = g (single y 1)) :
    f = g := by
  refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) h
  exact RingHom.congr_fun (ringHom_uliftInt_ext (f.comp AddMonoidAlgebra.singleZeroRingHom)
    (g.comp AddMonoidAlgebra.singleZeroRingHom)) b

variable {S : Scheme.{u}}

noncomputable def torusFst (S : Scheme.{u}) (Y : Type u) [AddCommGroup Y] :
    (splitTorus S Y).left ⟶ Spec (torusRing ZU Y) :=
  pullback.fst (splitTorusAff ZU Y).hom (toZ S)

noncomputable def coord {Z : Over S} {Y : Type u} [AddCommGroup Y] (g : Z ⟶ splitTorus S Y) :
    torusRing ZU Y ⟶ Γ(Z.left, ⊤) :=
  (Scheme.ΓSpecIso (torusRing ZU Y)).inv ≫ (g.left ≫ torusFst S Y).appTop

theorem coord_injective {Z : Over S} {Y : Type u} [AddCommGroup Y] {g g' : Z ⟶ splitTorus S Y}
    (h : coord g = coord g') : g = g' := by
  have h1 : (g.left ≫ torusFst S Y).appTop = (g'.left ≫ torusFst S Y).appTop := by
    simpa only [coord, Iso.hom_inv_id_assoc] using congrArg (fun φ => (Scheme.ΓSpecIso (torusRing ZU Y)).hom ≫ φ) h
  have h2 : g.left ≫ torusFst S Y = g'.left ≫ torusFst S Y := by
    exact ext_of_isAffine h1
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h2
  · exact (Over.w g).trans (Over.w g').symm


theorem torus_std (A X : Type) [CommRing A] [Nontrivial A] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] :
    Algebra.IsStandardSmoothOfRelativeDimension (Module.finrank ℤ X) A (AddMonoidAlgebra A X) := by
  classical
  let b := Module.finBasis ℤ X
  let f : (Fin (Module.finrank ℤ X) →₀ ℕ) →+ X :=
    b.repr.symm.toLinearMap.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have hf : Function.Injective f := b.repr.symm.injective.comp (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective)
  let P := MvPolynomial (Fin (Module.finrank ℤ X)) A
  let φ : P →ₐ[A] AddMonoidAlgebra A X := AddMonoidAlgebra.mapDomainAlgHom A A f
  have hφ : ∀ m a, φ (MvPolynomial.monomial m a) = AddMonoidAlgebra.single (f m) a := fun m a =>
    AddMonoidAlgebra.mapDomain_single
  let _ : Algebra P (AddMonoidAlgebra A X) := φ.toRingHom.toAlgebra
  have : IsScalarTower A P (AddMonoidAlgebra A X) := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  let one : Fin (Module.finrank ℤ X) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  have hr : ∀ n : ℕ, algebraMap P (AddMonoidAlgebra A X) (MvPolynomial.monomial one 1) ^ n =
      AddMonoidAlgebra.single (n • f one) 1 := fun n => by
    show φ _ ^ n = _
    rw [hφ, AddMonoidAlgebra.single_pow, one_pow]
  have : IsLocalization.Away (MvPolynomial.monomial one (1 : A) : P) (AddMonoidAlgebra A X) := by
    refine IsLocalization.Away.mk _ ?_ (fun s => ?_) (fun a c h => ⟨0, by rw [AddMonoidAlgebra.mapDomain_injective hf h]⟩)
    · refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-f one) 1) ?_
      show φ _ * _ = _
      rw [hφ, AddMonoidAlgebra.single_mul_single, add_neg_cancel, _root_.one_mul]; rfl
    · induction s using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by simp⟩
      | add s t hs ht =>
        obtain ⟨n, a, ha⟩ := hs
        obtain ⟨m, c, hc⟩ := ht
        refine ⟨n + m, a * MvPolynomial.monomial one 1 ^ m + c * MvPolynomial.monomial one 1 ^ n, ?_⟩
        rw [map_add (f := _), map_mul, map_mul, map_pow, map_pow, ← ha, ← hc]; ring
      | single x a =>
        let n : ℕ := ∑ i, (b.repr x i).natAbs
        refine ⟨n, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (b.repr x i + n).toNat) a, ?_⟩
        show _ = φ _
        rw [hr, hφ, AddMonoidAlgebra.single_mul_single, _root_.mul_one]
        congr 1
        apply b.repr.injective
        ext i
        have h₁ : (b.repr x i).natAbs ≤ n := Finset.single_le_sum (f := fun i => (b.repr x i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp [f, one]
        omega
  have : Algebra.IsStandardSmooth A P := Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential.2
    ⟨inferInstance, _, KaehlerDifferential.mvPolynomialBasis A _, by rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, (KaehlerDifferential.mvPolynomialBasis_apply A _ i).symm⟩⟩
  have : Algebra.IsStandardSmoothOfRelativeDimension (Module.finrank ℤ X) A P :=
    (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth _).2 (by
      rw [rank_eq_card_basis (KaehlerDifferential.mvPolynomialBasis A _), Fintype.card_fin])
  have := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := AddMonoidAlgebra A X)
    (MvPolynomial.monomial one (1 : A) : P)
  have h := Algebra.IsStandardSmoothOfRelativeDimension.trans (Module.finrank ℤ X) 0 A P (AddMonoidAlgebra A X)
  rwa [zero_add] at h

theorem torus_dim (S : Scheme.{0}) (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] :
    SmoothOfRelativeDimension (Module.finrank ℤ X) (splitTorus S X).hom := by
  have h : SmoothOfRelativeDimension (Module.finrank ℤ X) (splitTorusAff ZU X).hom :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Module.finrank ℤ X))).2
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 (torus_std _ X)))
  exact (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (IsPullback.of_hasPullback _ _) h

end New.WeakNeron.ProperTorsion
