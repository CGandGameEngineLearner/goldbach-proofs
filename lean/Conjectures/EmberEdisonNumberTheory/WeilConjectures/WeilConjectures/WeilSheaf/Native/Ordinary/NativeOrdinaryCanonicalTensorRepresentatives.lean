/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.Weil.NativeWeilClosedModels
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.Ordinary.NativeOrdinaryTensorRepresentatives
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.DerivedHomPrecomposition
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.DerivedHom
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.Mod.Transpose
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BifunctorHomCone
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BifunctorHomComplex
import all Mathlib.Algebra.Homology.DerivedCategory.Basic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.ShortComplex.HomologicalComplex
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.IsoAlgebra
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Ringed.RingedDerivedTensorNativeSupplement

/-! # Retaining the canonical localization normalization of ordinary tensor models

The tensor model is the existing explicit localization tensorator, followed by the inverse
signed total comparison.

## References

* Stacks Project, Tags 06YS, 06YT and 0FPT.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open WeilConjectures
namespace AlgebraicGeometry.ProEtaleWeilSheaf

/-- Retain the summand formula and the localization tensorator of the canonical model. -/
theorem native_ordinary_canonical_tensor_representatives (l : ℕ) [Fact l.Prime] (Y : Scheme.{u}) :
    ∃ β : SymmetricCategory (DerivedCategory (ProEtale.AdicSheaf l Y)),
    ∃ model : ∀ P Q : CochainComplex (ProEtale.AdicSheaf l Y) ℤ,
      NativeOrdinaryKFlat l Y P →
        (DerivedCategory.Q.obj Q ⊗ DerivedCategory.Q.obj P ≅
          DerivedCategory.Q.obj (ordinaryTensorTotal l Y P Q)),
    ∃ swap : ∀ P Q : CochainComplex (ProEtale.AdicSheaf l Y) ℤ,
      ordinaryTensorTotal l Y P Q ≅ ordinaryTensorTotal l Y Q P,
      (∀ (P Q P' Q' : CochainComplex (ProEtale.AdicSheaf l Y) ℤ)
        (hP : NativeOrdinaryKFlat l Y P) (hP' : NativeOrdinaryKFlat l Y P')
        (f : P ⟶ P') (g : Q ⟶ Q'),
        (DerivedCategory.Q.map g ⊗ₘ DerivedCategory.Q.map f) ≫ (model P' Q' hP').hom =
          (model P Q hP).hom ≫ DerivedCategory.Q.map
            (HomologicalComplex.mapBifunctorMap f g (ordinaryTensorBifunctor l Y) (.up ℤ))) ∧
      NativeOrdinarySignedSwap l Y swap ∧
      (∀ (P Q : CochainComplex (ProEtale.AdicSheaf l Y) ℤ)
        (hP : NativeOrdinaryKFlat l Y P) (hQ : NativeOrdinaryKFlat l Y Q),
        (β.toBraidedCategory.braiding (DerivedCategory.Q.obj Q)
            (DerivedCategory.Q.obj P)).hom ≫ (model Q P hQ).hom =
          (model P Q hP).hom ≫ DerivedCategory.Q.map (swap P Q).hom) ∧
    (∃ κ : ∀ P Q : CochainComplex (ProEtale.AdicSheaf l Y) ℤ,
        ordinaryTensorTotal l Y P Q ≅ Q ⊗ P,
      (∀ (P Q : CochainComplex (ProEtale.AdicSheaf l Y) ℤ)
        (p q n : ℤ) (hpq : p + q = n) (hqp : q + p = n),
        Mod.tensorπ (Q.X q) (P.X p) ≫
            (HomologicalComplex.ιMapBifunctor P Q (ordinaryTensorBifunctor l Y)
              (.up ℤ) p q n hpq).hom ≫ ((κ P Q).hom.f n).hom =
          (p * q).negOnePow •
            (Mod.tensorObjπ (Q.X q) (P.X p) ≫
              (HomologicalComplex.ιTensorObj Q P q p n hqp).hom)) ∧
      ∀ (P Q : CochainComplex (ProEtale.AdicSheaf l Y) ℤ)
        (hP : NativeOrdinaryKFlat l Y P) (_hQ : NativeOrdinaryKFlat l Y Q),
        HEq (model P Q hP).hom
          (Functor.LaxMonoidal.μ DerivedCategory.Q Q P ≫
            DerivedCategory.Q.map (κ P Q).inv)) := by
  refine ⟨RingedDerivedNative.derivedSymmetric, GenericOrdinaryTensor.ordinaryModel,
    GenericOrdinaryTensor.ordinarySwap, GenericOrdinaryTensor.ordinaryModel_naturality,
    GenericOrdinaryTensor.ordinarySwap_signed, GenericOrdinaryTensor.ordinaryModel_braiding,
    GenericOrdinaryTensor.ordinaryTotalIso, ?_, ?_⟩
  · intro P Q p q n hpq hqp
    change Mod.tensorπ (Q.X q) (P.X p) ≫
      (HomologicalComplex.ιMapBifunctor P Q
        (GenericOrdinaryTensor.ordinaryBifunctor) (.up ℤ) p q n hpq ≫
          (GenericOrdinaryTensor.ordinaryTotalIso P Q).hom.f n).hom = _
    rw [GenericOrdinaryTensor.ordinaryTotalIso_ι]
    simp only [Units.smul_def, Mod.zsmul_hom, Mod.comp_hom', Preadditive.comp_zsmul,
      ← Category.assoc, PrecompositionAux.tensorComponent_π]
  · intro P Q hP hQ
    rfl

end AlgebraicGeometry.ProEtaleWeilSheaf
