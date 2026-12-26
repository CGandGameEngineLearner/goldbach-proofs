/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSections

/-!
# Multiplication by sections on underlying sheaves of `Λ`-modules

Let `R` be a sheaf of rings with two identifications `e`, `e'` with the constant ring `Λ`. A
family `r` of sections of `R`, compatible with restriction, with `r * e(λ) = r * e'(λ)` for all
`λ`, gives a map from the underlying sheaf of `Λ`-modules for `e` to that for `e'`:
multiplication by `r` (`finiteSectionMul`).

For the identity identification, taking underlying sheaves of `Λ`-modules is inverse to the
canonical realization (`etaleOriginRealizationCompIso`). For the automorphism of the constant
ring induced by a ring automorphism `τ` of `Λ`, it is restriction of scalars along `τ`
(`finiteSectionFunctorConstIso`).

## Main definitions

* `AlgebraicGeometry.Scheme.finiteSectionMul`
* `AlgebraicGeometry.Scheme.etaleOriginRingConstIso`
* `AlgebraicGeometry.Scheme.etaleOriginRealizationCompIso`
* `AlgebraicGeometry.Scheme.finiteSectionFunctorConstIso`

## Main statements

* `AlgebraicGeometry.Scheme.finiteSectionMul_sum`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} (Λ : Type (u + 1)) [CommRing Λ]
  {R : Sheaf (ProEt.topology T) CommRingCat.{u + 1}}

/-- Multiplication by a family `r` of sections compatible with restriction, from the underlying
sheaf of `Λ`-modules for `e` to that for `e'`, when `r * e(λ) = r * e'(λ)` for all `λ`. -/
def finiteSectionMul (e e' : etaleOriginRing T Λ ≅ R)
    (r : ∀ U, ((sheafCompose (ProEt.topology T)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U)
    (hr : ∀ {U V : T.ProEtᵒᵖ} (f : U ⟶ V), ((sheafCompose (ProEt.topology T)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.map f (r U) = r V)
    (h : ∀ U (l : Λ), r U * (finiteSectionScalars Λ e).app U l =
      r U * (finiteSectionScalars Λ e').app U l) :
    finiteSectionFunctor Λ e ⟶ finiteSectionFunctor Λ e' where
  app M := ObjectProperty.homMk
    { app U := ModuleCat.ofHom (X := ((finiteSectionFunctor Λ e).obj M).obj.obj U)
        (Y := ((finiteSectionFunctor Λ e').obj M).obj.obj U)
        { toFun x := r U • (show M.val.obj U from x)
          map_add' x y := smul_add (r U) (show M.val.obj U from x) y
          map_smul' l x := by
            change r U • (((finiteSectionScalars Λ e).app U l : ((sheafCompose (ProEt.topology T)
                (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U) •
                (show M.val.obj U from x)) =
              ((finiteSectionScalars Λ e').app U l : ((sheafCompose (ProEt.topology T)
                (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U) •
                r U • (show M.val.obj U from x)
            rw [smul_smul, smul_smul, h]
            exact congrArg (· • (show M.val.obj U from x))
              (@mul_comm (R.obj.obj U) _ (r U) ((finiteSectionScalars Λ e').app U l)) }
      naturality U V f := by
        ext x
        change r V • M.val.map f (show M.val.obj U from x) =
          M.val.map f (r U • (show M.val.obj U from x))
        rw [PresheafOfModules.map_smul, hr] }
  naturality M N φ := by
    apply ObjectProperty.hom_ext
    ext U x
    change r U • φ.val.app U (show M.val.obj U from x) =
      φ.val.app U (r U • (show M.val.obj U from x))
    exact (map_smul (φ.val.app U).hom (r U) _).symm

/-- `finiteSectionMul` is multiplication by `r` on sections. -/
theorem finiteSectionMul_app_hom_app_apply (e e' : etaleOriginRing T Λ ≅ R) (r) (hr) (h)
    (M : proEtaleRingModules T R) (U : T.ProEtᵒᵖ)
    (x : ((finiteSectionFunctor Λ e).obj M).obj.obj U) :
    ((finiteSectionMul Λ e e' r hr h).app M).hom.app U x =
      r U • (show M.val.obj U from x) :=
  rfl

/-- If `∑ rᵢ² = 1`, then the composites of multiplication by `rᵢ` through the identifications
`eᵢ` add up to the identity. -/
theorem finiteSectionMul_sum {ι : Type*} (s : Finset ι) (e : etaleOriginRing T Λ ≅ R)
    (e' : ι → (etaleOriginRing T Λ ≅ R))
    (r : ι → ∀ U, ((sheafCompose (ProEt.topology T)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U)
    (hr : ∀ i {U V : T.ProEtᵒᵖ} (f : U ⟶ V), ((sheafCompose (ProEt.topology T)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.map f (r i U) = r i V)
    (h : ∀ i U (l : Λ), r i U * (finiteSectionScalars Λ e).app U l =
      r i U * (finiteSectionScalars Λ (e' i)).app U l)
    (hsum : ∀ U, ∑ i ∈ s, r i U * r i U = 1) :
    ∑ i ∈ s, finiteSectionMul Λ e (e' i) (r i) (hr i) (h i) ≫
      finiteSectionMul Λ (e' i) e (r i) (hr i) (fun U l ↦ (h i U l).symm) = 𝟙 _ := by
  ext M U x
  have hS : ∀ (t : Finset ι), ((∑ i ∈ t, finiteSectionMul Λ e (e' i) (r i) (hr i) (h i) ≫
      finiteSectionMul Λ (e' i) e (r i) (hr i) (fun U l ↦ (h i U l).symm)).app M).hom.app U x =
        (∑ i ∈ t, r i U * r i U) • (show M.val.obj U from x) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j t hj ih =>
      rw [Finset.sum_cons, Finset.sum_cons, NatTrans.app_add, Sheaf.Hom.add_app, add_smul,
        ← ih]
      change r j U • r j U • (show M.val.obj U from x) + _ = _
      rw [smul_smul]
  rw [hS, hsum, one_smul]
  rfl

variable (T) in
/-- The automorphism of the constant ring induced by a ring automorphism `τ` of `Λ`. -/
def etaleOriginRingConstIso (τ : Λ ≃+* Λ) : etaleOriginRing T Λ ≅ etaleOriginRing T Λ :=
  (constantSheaf (ProEt.topology T) CommRingCat.{u + 1}).mapIso τ.toCommRingCatIso

/-- The constant automorphism induced by `τ` sends the constant section `λ` to `τ λ`. -/
theorem finiteSectionScalars_etaleOriginRingConstIso_app (τ : Λ ≃+* Λ) (U : T.ProEtᵒᵖ)
    (l : Λ) :
    (finiteSectionScalars Λ (etaleOriginRingConstIso T Λ τ)).app U l =
      (etaleOriginScalars T Λ).app U (τ l) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality (ProEt.topology T)
    ((Functor.const T.ProEtᵒᵖ).map τ.toCommRingCatIso.hom)) U) l).symm

/-- The constant scalar sections of the identity identification are the constant sections. -/
theorem finiteSectionScalars_refl :
    finiteSectionScalars Λ (Iso.refl (etaleOriginRing T Λ)) = etaleOriginScalars T Λ := by
  ext U l
  rfl

variable (T) in
/-- The realization for the identity identification is the canonical realization. -/
theorem finiteSectionRealization_refl :
    finiteSectionRealization Λ (Iso.refl (etaleOriginRing T Λ)) = etaleOriginRealization T Λ := by
  simp only [finiteSectionRealization, etaleOriginRealization, finiteSectionScalars_refl]

variable (T) in
/-- Taking underlying sheaves of `Λ`-modules for the identity identification is inverse to the
canonical realization. -/
def etaleOriginRealizationCompIso :
    etaleOriginRealization T Λ ⋙ finiteSectionFunctor Λ (Iso.refl (etaleOriginRing T Λ)) ≅
      𝟭 _ :=
  let F := finiteSectionFunctor Λ (Iso.refl (etaleOriginRing T Λ))
  let c : F ⋙ etaleOriginRealization T Λ ≅ 𝟭 _ :=
    eqToIso (by rw [finiteSectionRealization_refl]) ≪≫
      finiteSectionCounitIso Λ (Iso.refl (etaleOriginRing T Λ))
  Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ c ≪≫ Functor.rightUnitor _) F ≪≫ F.asEquivalence.counitIso

variable (T) in
/-- The underlying sheaf of `Λ`-modules for the constant automorphism induced by `τ` is the one
for the identity, with scalars restricted along `τ`; this is the identity on sections. -/
def finiteSectionFunctorConstIso (τ : Λ ≃+* Λ) :
    finiteSectionFunctor Λ (etaleOriginRingConstIso T Λ τ) ≅
      finiteSectionFunctor Λ (Iso.refl (etaleOriginRing T Λ)) ⋙
        sheafCompose (ProEt.topology T) (ModuleCat.restrictScalars.{u + 1} τ.toRingHom) :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (fun U ↦ by
    let A := ((finiteSectionFunctor Λ (etaleOriginRingConstIso T Λ τ)).obj M).obj.obj U
    let B := ((finiteSectionFunctor Λ (Iso.refl (etaleOriginRing T Λ)) ⋙
      sheafCompose (ProEt.topology T)
        (ModuleCat.restrictScalars.{u + 1} τ.toRingHom)).obj M).obj.obj U
    refine (Iso.mk (ModuleCat.ofHom (X := A) (Y := B)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ })
      (ModuleCat.ofHom (X := B) (Y := A)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ }) rfl rfl : A ≅ B)
    all_goals
      intro l x
      have h := finiteSectionScalars_etaleOriginRingConstIso_app Λ τ U l
    · exact congrArg (fun r : ((sheafCompose (ProEt.topology T)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj (etaleOriginRing T Λ)).obj.obj U ↦
          r • (show M.val.obj U from x)) h
    · exact congrArg (fun r : ((sheafCompose (ProEt.topology T)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj (etaleOriginRing T Λ)).obj.obj U ↦
          r • (show M.val.obj U from x)) h.symm)
    (fun _ ↦ rfl))) (fun _ ↦ rfl)

end AlgebraicGeometry.Scheme
