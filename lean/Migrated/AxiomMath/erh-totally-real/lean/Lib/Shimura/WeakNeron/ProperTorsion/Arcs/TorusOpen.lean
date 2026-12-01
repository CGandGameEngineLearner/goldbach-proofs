import Lib.Shimura.WeakNeron.ProperTorsion.FiniteKernel
import Lib.Shimura.WeakNeron.ProperTorsion.TorusPoints
import Lib.Shimura.WeakNeron.ProperTorsion.Arcs.Coordinates

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj

noncomputable section
namespace New.WeakNeron.ProperTorsion.TorOpen
open SplitTorusPoints ArcInf

universe u
section
variable (S : Scheme.{u})

instance isCommMonObj (X : Type u) [AddCommGroup X] : IsCommMonObj (splitTorus S X) :=
  inferInstanceAs (IsCommMonObj ((Over.pullback (toZ S)).obj (splitTorusAff ZU X)))

theorem isPullback_torusFst (X : Type u) [AddCommGroup X] :
    IsPullback (torusFst S X) (splitTorus S X).hom (splitTorusAff ZU X).hom (toZ S) :=
  IsPullback.of_hasPullback _ _

end

section Affine

variable (R : Type u) [CommRing R] (X : Type u) [AddCommGroup X]

abbrev intAlgebra : Algebra ZU.{u} R := ULift.algebra' ℤ R

attribute [local instance] intAlgebra

open scoped AlgebraMonoidAlgebra

theorem isScalarTower_groupRing :
    IsScalarTower ZU.{u} (AddMonoidAlgebra ZU.{u} X) (AddMonoidAlgebra R X) :=
  ⟨fun r a b => by
    obtain ⟨n⟩ := r
    change (n • a) • b = n • (a • b)
    simp only [Algebra.smul_def, map_mul, _root_.mul_assoc, eq_intCast, map_intCast]⟩

theorem isPullback_groupRing :
    IsPullback (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom X (algebraMap ZU.{u} R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R X))))
      (splitTorusAff ZU X).hom (toZ (Spec (.of R))) := by
  have := isScalarTower_groupRing R X
  have : Algebra.IsPushout ZU.{u} (AddMonoidAlgebra ZU.{u} X) R (AddMonoidAlgebra R X) :=
    AddMonoidAlgebra.instIsPushout'
  rw [show toZ (Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap ZU.{u} R)) from
    specULiftZIsTerminal.hom_ext _ _]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout ZU.{u} (AddMonoidAlgebra ZU.{u} X) R (AddMonoidAlgebra R X))

end Affine
section
variable (S : Scheme.{u})

theorem of_affine (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (X : Type u)
    [AddCommGroup X]
    (h : P (Spec.map (CommRingCat.ofHom (algebraMap ZU.{u} (AddMonoidAlgebra ZU.{u} X))))) :
    P (splitTorus S X).hom :=
  P.of_isPullback (isPullback_torusFst S X) h

instance isAffineHom_hom (X : Type u) [AddCommGroup X] : IsAffineHom (splitTorus S X).hom :=
  of_affine S @IsAffineHom X inferInstance

instance flat_hom (X : Type u) [AddCommGroup X] : Flat (splitTorus S X).hom :=
  of_affine S @Flat X (Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance))

instance surjective_hom (X : Type u) [AddCommGroup X] : Surjective (splitTorus S X).hom :=
  ⟨fun s => ⟨(η : 𝟙_ (Over S) ⟶ splitTorus S X).left s, by
    rw [← Scheme.Hom.comp_apply, Over.w]; rfl⟩⟩

instance locallyOfFinitePresentation_hom (X : Type u) [AddCommGroup X] [Module.Finite ℤ X] :
    LocallyOfFinitePresentation (splitTorus S X).hom := by
  refine of_affine S @LocallyOfFinitePresentation X
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 ?_)
  have : IsNoetherianRing ZU.{u} :=
    isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm
  have : AddGroup.FG X := Module.Finite.iff_addGroup_fg.1 ‹_›
  have : AddMonoid.FG X := AddGroup.fg_iff_addMonoid_fg.1 this
  exact RingHom.finitePresentation_algebraMap.2
    (Algebra.FinitePresentation.of_finiteType.1 inferInstance)

instance geometricallyIntegral_hom (X : Type u) [AddCommGroup X] [UniqueSums X] :
    GeometricallyIntegral (splitTorus S X).hom := by
  refine ⟨fun K _ y W fst snd h => ?_⟩
  have h2 := h.paste_horiz (isPullback_torusFst S X)
  rw [show y ≫ toZ S = toZ _ from specULiftZIsTerminal.hom_ext _ _] at h2
  have : IsDomain (AddMonoidAlgebra K X) := NoZeroDivisors.to_isDomain _
  exact IsIntegral.of_isIso ((isPullback_groupRing K X).isoIsPullback _ _ h2).hom

instance geometricallyConnected_hom (X : Type u) [AddCommGroup X] [UniqueSums X] :
    GeometricallyConnected (splitTorus S X).hom :=
  ⟨fun _ _ y _ fst snd h =>
    have := (geometricallyIntegral_hom S X).1 y fst snd h
    inferInstance⟩

end

theorem exists_ringHom (k : Type) [Field k] (q : Polynomial k) :
    ∃ ψ : AddMonoidAlgebra k (ULift.{0} ℤ) →+* Localization.Away (Polynomial.X * q),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ)) ∧
      ψ.comp (algebraMap k _) = algebraMap k _ ∧
      ψ (AddMonoidAlgebra.single (ULift.up 1) 1) = algebraMap (Polynomial k) _ Polynomial.X := by
  let L := Localization.Away (Polynomial.X * q)
  have hu : IsUnit (algebraMap (Polynomial k) L Polynomial.X) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := L) (Polynomial.X * q)
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  let ψ' : LaurentPolynomial k →+* L := IsLocalization.Away.lift (Polynomial.X : Polynomial k) hu
  have hψ : ψ'.comp (algebraMap (Polynomial k) _) = algebraMap _ _ :=
    IsLocalization.Away.lift_comp _ hu
  let e : AddMonoidAlgebra k (ULift.{0} ℤ) ≃ₐ[k] LaurentPolynomial k :=
    AddMonoidAlgebra.domCongr k k AddEquiv.ulift
  have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ')) := by
    have a1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (LaurentPolynomial k)))) :=
      IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial k)
    have a2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ') ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (LaurentPolynomial k)))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
      exact IsOpenImmersion.of_isLocalization (Polynomial.X * q)
    exact IsOpenImmersion.of_comp _ (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (LaurentPolynomial k))))
  refine ⟨ψ'.comp e.toRingEquiv.toRingHom, ?_, ?_, ?_⟩
  · rw [CommRingCat.ofHom_comp, Spec.map_comp]
    have : IsIso (CommRingCat.ofHom e.toRingEquiv.toRingHom) := e.toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  · ext c
    have : e (algebraMap k _ c) = algebraMap (Polynomial k) _ (algebraMap k _ c) := by
      rw [e.commutes]; simp
    change ψ' (e (algebraMap k _ c)) = _
    rw [this, ← RingHom.comp_apply, hψ, ← IsScalarTower.algebraMap_apply]
  · have : e (AddMonoidAlgebra.single (ULift.up 1) 1) = algebraMap (Polynomial k) _ Polynomial.X := by
      simp [e]; rfl
    change ψ' (e _) = _
    rw [this, ← RingHom.comp_apply, hψ]

theorem exists_of_ringHom (k L : Type) [CommRing k] [CommRing L] [Algebra k L]
    (ψ : AddMonoidAlgebra k (ULift.{0} ℤ) →+* L)
    (h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ))) (h2 : ψ.comp (algebraMap k _) = algebraMap k _)
    (t : L) (h3 : ψ (AddMonoidAlgebra.single (ULift.up 1) 1) = t) :
    ∃ jj : algOver k L ⟶ Gm (Spec (.of k)), IsOpenImmersion jj.left ∧ ∀ x y z : L →ₐ[k] k,
      (algOverHom x ≫ jj) * (algOverHom y ≫ jj) = algOverHom z ≫ jj → x t * y t = z t := by
  let := intAlgebra k
  let X := ULift.{0} ℤ
  let v := isPullback_groupRing k X
  let w := isPullback_torusFst (Spec (.of k)) X
  let e := v.isoIsPullback _ _ w
  have e₁ := IsPullback.isoIsPullback_hom_fst _ _ v w
  have e₂ := IsPullback.isoIsPullback_hom_snd _ _ v w
  let jj : algOver k L ⟶ Gm (Spec (.of k)) := Over.homMk (specMap ψ ≫ e.hom) (by
    rw [Category.assoc, show e.hom ≫ _ = _ from e₂, ← Spec.map_comp]
    exact congrArg (fun f : k →+* L => specMap f) h2)
  refine ⟨jj, IsOpenImmersion.comp (specMap ψ) e.hom, fun x y z heq => ?_⟩
  let a : torusRing ZU X := AddMonoidAlgebra.single (ULift.up 1) 1
  have key (u : L →ₐ[k] k) : (Scheme.ΓSpecIso (.of k)).hom ((coord (algOverHom u ≫ jj)).hom a) = u t := by
    have E : (algOverHom u ≫ jj).left ≫ torusFst (Spec (.of k)) X =
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom X (algebraMap ZU k)) ≫
          CommRingCat.ofHom ψ ≫ CommRingCat.ofHom u.toRingHom) := by
      change (specMap u.toRingHom ≫ specMap ψ ≫ e.hom) ≫ _ = _
      rw [Category.assoc, Category.assoc, show e.hom ≫ _ = _ from e₁, Spec.map_comp, Spec.map_comp,
        Category.assoc]
    change ((Scheme.ΓSpecIso _).inv ≫ ((algOverHom u ≫ jj).left ≫ _).appTop ≫
      (Scheme.ΓSpecIso (.of k)).hom) a = _
    rw [E, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    change u (ψ (AddMonoidAlgebra.mapRingHom _ _ (AddMonoidAlgebra.single _ 1))) = _
    simpa only [AddMonoidAlgebra.mapRingHom_single, map_one] using congrArg u h3
  rw [← key x, ← key y, ← key z, ← heq, coord_mul_single, map_mul]

theorem exists_open_part : ∀ (k : Type) [Field k] (q : Polynomial k), ∃ jj : algOver k (Localization.Away (Polynomial.X * q)) ⟶ Gm (Spec (.of k)), IsOpenImmersion jj.left ∧ ∀ x y z : Localization.Away (Polynomial.X * q) →ₐ[k] k, (algOverHom x ≫ jj) * (algOverHom y ≫ jj) = algOverHom z ≫ jj → x (algebraMap (Polynomial k) _ Polynomial.X) * y (algebraMap (Polynomial k) _ Polynomial.X) = z (algebraMap (Polynomial k) _ Polynomial.X) := by
  intro k _ q
  obtain ⟨ψ, h1, h2, h3⟩ := exists_ringHom k q
  exact exists_of_ringHom k _ ψ h1 h2 _ h3

end New.WeakNeron.ProperTorsion.TorOpen
end
