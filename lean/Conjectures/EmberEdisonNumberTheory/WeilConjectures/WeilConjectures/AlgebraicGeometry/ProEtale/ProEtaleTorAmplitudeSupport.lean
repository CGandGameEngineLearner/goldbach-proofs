/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleTorAmplitude
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleCohomologicalSupport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ProperBaseChange.KFlatResolutionGeneral
import Mathlib.Algebra.Homology.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleInverseImage
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients

/-!
# Tor amplitude bounds the cohomological support

Pro-étale Tor amplitude is invariant under isomorphism, and a complex on the small pro-étale
site with Tor amplitude in `[a, b]` has its cohomology concentrated in `[a, b]`.

## Implementation details

The proof tests the Tor amplitude condition against the tensor unit, whose derived tensor
product with a K-flat resolution recovers the complex.

## References

* [Stacks, Tag 08FZ]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Pro-étale Tor amplitude is invariant under isomorphism. -/
theorem HasProEtaleTorAmplitude.of_iso {X : Scheme.{u}} {A : Type u} [CommRing A]
    {K L : proEtaleDerivedCategory X A} (e : K ≅ L) {a b : ℤ}
    (h : HasProEtaleTorAmplitude X A K a b) : HasProEtaleTorAmplitude X A L a b :=
  ⟨h.1, fun P Q he f hf hQ M i hi ↦ h.2 P Q (he.map (fun z ↦ z ≪≫ e.symm)) f hf hQ M i hi⟩

/-- A complex with pro-étale Tor amplitude in `[a, b]` has cohomological support in
`[a, b]`. -/
theorem proEtaleCohomologicalSupport_subset_of_hasProEtaleTorAmplitude (X : Scheme.{u})
    (A : Type u) [CommRing A] (K : proEtaleDerivedCategory X A) (a b : ℤ)
    (h : HasProEtaleTorAmplitude X A K a b) :
    proEtaleCohomologicalSupport K ⊆ Set.Icc a b := by
  classical
  let R : Sheaf (ProEt.topology X) CommRingCat.{u + 1} := proEtaleConstantRing X A
  let C := SheafOfModules.{u + 1}
    ((sheafCompose _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R)
  let := HasDerivedCategory.standard C
  let : EssentiallySmall.{u + 1} X.ProEt := essentiallySmallSelf.{u} _
  let := SheafOfModules.isMonoidal_W_independentCoefficients.{u + 1, u, u + 1} R
  let := SheafOfModules.monoidalCategory.{u, u + 1, u + 1} R
  have := SheafOfModules.tensorPreadditive.{u + 1, u, u + 1} R
  have : (DerivedCategory.Q (C := C)).EssSurj :=
    Localization.essSurj _ (HomologicalComplex.quasiIso C (.up ℤ))
  let L := (DerivedCategory.Q (C := C)).objPreimage K
  let e : DerivedCategory.Q.obj L ≅ K :=
    (DerivedCategory.Q (C := C)).objObjPreimageIso K
  obtain ⟨P, f, hP, _, hf, _⟩ :=
    CochainComplex.exists_isKFlatResolutionGeneral.{u + 1, u} (R := R) L
  have : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C f).2 hf
  let et : derivedTensor X A L
      ((HomologicalComplex.single C (.up ℤ) 0).obj (MonoidalCategory.tensorUnit C))
      P f hf hP ≅ K :=
    DerivedCategory.Q.mapIso (HomologicalComplex.rightUnitor P) ≪≫
      asIso (DerivedCategory.Q.map f) ≪≫ e
  intro i hi
  by_contra hout
  have hoff : i < a ∨ b < i := by
    change ¬ (a ≤ i ∧ i ≤ b) at hout
    omega
  have hz := h.2 L P ⟨e⟩ f hf hP (MonoidalCategory.tensorUnit C) i hoff
  exact hi (hz.of_iso ((DerivedCategory.homologyFunctor C i).mapIso et.symm))

end AlgebraicGeometry.Scheme
