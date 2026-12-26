/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSections
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSectionsMul
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.ConstantRingAutomorphism
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryRetract
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleOrigin
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleOriginRestrictScalars

/-!
# Étale origin of underlying sheaves of `Λ`-modules

For a ring automorphism `σ` of the constant sheaf of rings `Λ` on the pro-étale site, twisting a
sheaf of `Λ`-modules by `σ` (`finiteSectionTwist`) preserves bounded below étale origin
(`plusEtaleOrigin_finiteSectionTwist`). Consequently, for any identification `e` of the constant
ring with the finite coefficient ring, the underlying sheaf of `Λ`-modules of a complex with an
étale origin witness has bounded below étale origin (`plusEtaleOrigin_finiteSectionFunctor`).

For finite `Λ`, `σ` is locally constant with values in the ring automorphisms `τ` of `Λ`
(`exists_idempotents_etaleOriginRing_iso`). Multiplication by the corresponding idempotents
(`finiteSectionMul`) makes the twist by `σ` a direct summand of the sum of the twists by the
constant automorphisms `τ`. A twist by a constant `τ` is restriction of scalars along `τ`
(`finiteSectionTwistConstIso`), which preserves étale origin.

## Main definitions

* `AlgebraicGeometry.Scheme.finiteSectionTwist`
* `AlgebraicGeometry.Scheme.finiteSectionTwistConstIso`

## Main statements

* `AlgebraicGeometry.Scheme.plusEtaleOrigin_finiteSectionTwist`
* `AlgebraicGeometry.Scheme.plusEtaleOrigin_finiteSectionFunctor`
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

/-- Twisting a sheaf of `Λ`-modules by a ring automorphism `σ` of the constant sheaf of rings:
the same sections, with `Λ` acting through `σ`. -/
def finiteSectionTwist (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ) ⥤
      Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ) :=
  etaleOriginRealization T Λ ⋙ finiteSectionFunctor Λ σ

/-- Twisting is additive. -/
instance (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    (finiteSectionTwist Λ σ).Additive := by
  unfold finiteSectionTwist
  infer_instance

/-- Twisting is left exact. -/
instance (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    PreservesFiniteLimits (finiteSectionTwist Λ σ) := by
  unfold finiteSectionTwist
  infer_instance

/-- Twisting is right exact. -/
instance (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    PreservesFiniteColimits (finiteSectionTwist Λ σ) := by
  unfold finiteSectionTwist
  infer_instance

/-- Twisting by a constant ring automorphism `τ` of `Λ` is restriction of scalars along `τ`. -/
def finiteSectionTwistConstIso (τ : Λ ≃+* Λ) :
    finiteSectionTwist Λ (etaleOriginRingConstIso T Λ τ) ≅
      sheafCompose (ProEt.topology T) (ModuleCat.restrictScalars.{u + 1} τ.toRingHom) :=
  Functor.isoWhiskerLeft _ (finiteSectionFunctorConstIso T Λ τ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleOriginRealizationCompIso T Λ) _ ≪≫ Functor.leftUnitor _

/-- Twisting by a constant ring automorphism `τ` of `Λ` preserves bounded below étale origin. -/
theorem plusEtaleOrigin_finiteSectionTwist_etaleOriginRingConstIso (τ : Λ ≃+* Λ)
    (N : DerivedCategory (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ)))
    (hN : ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T N) :
    ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T
      ((finiteSectionTwist Λ (etaleOriginRingConstIso T Λ τ)).mapDerivedCategory.obj N) :=
  ObjectProperty.prop_of_iso _
    ((Functor.mapDerivedCategoryNatIso (finiteSectionTwistConstIso Λ τ)).symm.app N)
    (ProEtale.DerivedCategory.plusEtaleOrigin_mapDerivedCategory_restrictScalars τ N hN)

/-- Twisting by a ring automorphism of the constant sheaf of rings preserves bounded below étale
origin. -/
theorem plusEtaleOrigin_finiteSectionTwist [Finite Λ]
    (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ)
    (N : DerivedCategory (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ)))
    (hN : ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T N) :
    ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T
      ((finiteSectionTwist Λ σ).mapDerivedCategory.obj N) := by
  classical
  obtain ⟨s, e, hsum, hidem, hσ⟩ := exists_idempotents_etaleOriginRing_iso σ
  let R := etaleOriginRing T Λ
  let Tt : T.ProEt := Scheme.ProEt.mk (𝟙 T)
  let toT (U : T.ProEtᵒᵖ) : op Tt ⟶ U :=
    (MorphismProperty.Over.homMk U.unop.hom (Category.comp_id _) : U.unop ⟶ Tt).op
  have htoT {U V : T.ProEtᵒᵖ} (f : U ⟶ V) : toT U ≫ f = toT V := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    exact (Category.comp_id _).symm.trans (Over.w f.unop.toCommaMorphism)
  let c (U : T.ProEtᵒᵖ) (l : Λ) : R.obj.obj U :=
    (toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of Λ))).app U l
  have hc (U : T.ProEtᵒᵖ) (l : Λ) : R.obj.map (toT U) (c (op Tt) l) = c U l :=
    (ConcreteCategory.congr_hom ((toSheafify (ProEt.topology T)
      ((Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of Λ))).naturality (toT U)) l).symm
  let r (τ : s) (U : T.ProEtᵒᵖ) : ((sheafCompose (ProEt.topology T)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U :=
    R.obj.map (toT U) (e τ)
  have hr (τ : s) {U V : T.ProEtᵒᵖ} (f : U ⟶ V) : ((sheafCompose (ProEt.topology T)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.map f (r τ U) = r τ V := by
    change R.obj.map f (R.obj.map (toT U) (e τ)) = R.obj.map (toT V) (e τ)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, htoT]
  have h (τ : s) (U : T.ProEtᵒᵖ) (l : Λ) : r τ U * (finiteSectionScalars Λ σ).app U l =
      r τ U * (finiteSectionScalars Λ (etaleOriginRingConstIso T Λ τ.1)).app U l := by
    rw [finiteSectionScalars_etaleOriginRingConstIso_app]
    change R.obj.map (toT U) (e τ) * σ.hom.hom.app U (c U l) =
      R.obj.map (toT U) (e τ) * c U (τ.1 l)
    rw [← hc U l, ← hc U (τ.1 l), ← ConcreteCategory.comp_apply, σ.hom.hom.naturality,
      ConcreteCategory.comp_apply, ← map_mul, ← map_mul, hσ]
  have hs (U : T.ProEtᵒᵖ) : ∑ τ ∈ Finset.univ, r τ U * r τ U = 1 := by
    change ∑ τ : s, R.obj.map (toT U) (e τ) * R.obj.map (toT U) (e τ) = 1
    simp_rw [← map_mul, hidem, ← map_sum]
    rw [Finset.sum_coe_sort s e, hsum, map_one]
  refine Functor.prop_mapDerivedCategory_obj_of_sum_eq_id
    (ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T)
    (finiteSectionTwist Λ σ)
    (fun τ : s ↦ finiteSectionTwist Λ (etaleOriginRingConstIso T Λ τ.1))
    (fun τ ↦ Functor.whiskerLeft _ (finiteSectionMul Λ _ _ (r τ) (hr τ) (h τ)))
    (fun τ ↦ Functor.whiskerLeft _
      (finiteSectionMul Λ _ _ (r τ) (hr τ) (fun U l ↦ (h τ U l).symm))) ?_ N
    (fun τ ↦ plusEtaleOrigin_finiteSectionTwist_etaleOriginRingConstIso Λ τ.1 N hN)
  have hS := finiteSectionMul_sum Λ Finset.univ σ _ r hr h hs
  refine NatTrans.ext (funext fun M ↦ ?_)
  have := congr_app hS ((etaleOriginRealization T Λ).obj M)
  simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app] at this
  simp only [NatTrans.app_sum, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app]
  exact this

variable {R : Sheaf (ProEt.topology T) CommRingCat.{u + 1}}

/-- Restricting the scalars along an identification `a` of the constant ring with `R` turns the
underlying sheaf of `Λ`-modules for `e` into the twist by `e ≪≫ a.symm`, by the identity on
sections. -/
def finiteSectionFunctorRestrictIso (e a : etaleOriginRing T Λ ≅ R) :
    finiteSectionFunctor Λ e ≅
      proEtaleRingRestrictScalars a.hom ⋙ finiteSectionFunctor Λ (e ≪≫ a.symm) :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (fun U ↦ by
    let A := ((finiteSectionFunctor Λ e).obj M).obj.obj U
    let B := ((finiteSectionFunctor Λ (e ≪≫ a.symm)).obj
      ((proEtaleRingRestrictScalars a.hom).obj M)).obj.obj U
    refine (Iso.mk (ModuleCat.ofHom (X := A) (Y := B)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ })
      (ModuleCat.ofHom (X := B) (Y := A)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ }) rfl rfl : A ≅ B)
    all_goals
      intro l x
      have h : a.hom.hom.app U ((finiteSectionScalars Λ (e ≪≫ a.symm)).app U l) =
          (finiteSectionScalars Λ e).app U l := by
        change a.hom.hom.app U (a.inv.hom.app U (e.hom.hom.app U _)) = e.hom.hom.app U _
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
          ← ObjectProperty.FullSubcategory.comp_hom, a.inv_hom_id]
        rfl
    · exact congrArg (fun r : ((sheafCompose (ProEt.topology T)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U ↦
          r • (show M.val.obj U from x)) h.symm
    · exact congrArg (fun r : ((sheafCompose (ProEt.topology T)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U ↦
          r • (show M.val.obj U from x)) h)
    (fun _ ↦ rfl))) (fun _ ↦ rfl)

/-- The underlying sheaf of `Λ`-modules of a complex with an étale origin witness has bounded
below étale origin, for any identification of the constant ring with the finite coefficient
ring. -/
theorem plusEtaleOrigin_finiteSectionFunctor [Finite Λ]
    (e : etaleOriginRing T Λ ≅ finiteOriginFunctionRing T Λ)
    (K : DerivedCategory (proEtaleRingModules T (finiteOriginFunctionRing T Λ)))
    (W : FiniteEtaleOriginWitness T Λ K) :
    ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T
      ((finiteSectionFunctor Λ e).mapDerivedCategory.obj K) := by
  let a := finiteOriginConstantIso T Λ
  have : PreservesFiniteLimits (proEtaleRingRestrictScalars a.hom) :=
    (proEtaleRingRestrictScalars_properties a.hom).1
  have : PreservesFiniteColimits (proEtaleRingRestrictScalars a.hom) :=
    (proEtaleRingRestrictScalars_properties a.hom).2.1
  have hN := plusEtaleOrigin_finiteSectionTwist Λ (e ≪≫ a.symm) _
    (ProEtale.DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj W.complex.2)
  refine ObjectProperty.prop_of_iso _ ?_ hN
  exact (Functor.mapDerivedCategoryCompIso _ _).symm.app _ ≪≫
    (finiteSectionFunctor Λ (e ≪≫ a.symm)).mapDerivedCategory.mapIso
      ((Functor.mapDerivedCategoryCompIso _ _).app _ ≪≫ W.iso) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).app _ ≪≫
    (Functor.mapDerivedCategoryNatIso (finiteSectionFunctorRestrictIso Λ e a)).symm.app K

end AlgebraicGeometry.Scheme
