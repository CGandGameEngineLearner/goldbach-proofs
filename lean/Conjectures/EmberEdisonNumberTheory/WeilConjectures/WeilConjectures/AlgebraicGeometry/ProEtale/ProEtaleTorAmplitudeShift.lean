/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleTorAmplitude
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleInverseImage
public import Mathlib.Algebra.Homology.BifunctorShift
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Shifts and pro-étale Tor amplitude

K-flatness of complexes of sheaves of modules on the small pro-étale site is stable under
shifts (`AlgebraicGeometry.Scheme.isKFlatTensor_shift`), and if `K` has pro-étale Tor amplitude
in `[a, b]`, then `K⟦n⟧` has pro-étale Tor amplitude in `[a - n, b - n]`
(`AlgebraicGeometry.Scheme.HasProEtaleTorAmplitude.shift`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

/-- K-flatness of complexes of sheaves of modules on the small pro-étale site is stable under
shifts. -/
theorem isKFlatTensor_shift {Y : Scheme.{u}} {R : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
    {P : CochainComplex (SheafOfModules.{u + 1} ((sheafCompose (ProEt.topology Y)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R)) ℤ}
    (hP : CochainComplex.IsKFlatTensor.{u + 1, u} P) (n : ℤ) :
    CochainComplex.IsKFlatTensor.{u + 1, u} (P⟦n⟧) := by
  let := SheafOfModules.isMonoidal_W_independentCoefficients.{u + 1, u, u + 1} R
  let := SheafOfModules.monoidalCategory.{u, u + 1, u + 1} R
  let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{u} _
  have := SheafOfModules.tensorPreadditive.{u + 1, u, u + 1} R
  intro F hF
  exact ((hP F hF).shift n).of_iso
    (CochainComplex.mapBifunctorShift₂Iso F P (MonoidalCategory.curriedTensor _) n).symm

/-- If `K` has pro-étale Tor amplitude in `[a, b]`, then `K⟦n⟧` has pro-étale Tor amplitude in
`[a - n, b - n]`. -/
theorem HasProEtaleTorAmplitude.shift {Y : Scheme.{u}} {A : Type u} [CommRing A]
    {K : proEtaleDerivedCategory Y A} {a b : ℤ} (h : HasProEtaleTorAmplitude Y A K a b)
    (n : ℤ) : HasProEtaleTorAmplitude Y A (K⟦n⟧) (a - n) (b - n) := by
  let R := proEtaleConstantRing Y A
  let C := SheafOfModules.{u + 1}
    ((sheafCompose (ProEt.topology Y) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R)
  let := HasDerivedCategory.standard C
  let := SheafOfModules.isMonoidal_W_independentCoefficients.{u + 1, u, u + 1} R
  let := SheafOfModules.monoidalCategory.{u, u + 1, u + 1} R
  let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{u} _
  have := SheafOfModules.tensorPreadditive.{u + 1, u, u + 1} R
  refine ⟨by linarith [h.1], fun L P e f hf hP M i hi ↦ ?_⟩
  obtain ⟨e⟩ := e
  have hz := h.2 (L⟦-n⟧) (P⟦-n⟧)
    ⟨(DerivedCategory.Q.commShiftIso (-n)).app L ≪≫ (shiftFunctor _ (-n)).mapIso e ≪≫
      (shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app K⟩
    (f⟦-n⟧') inferInstance (isKFlatTensor_shift hP (-n)) M (n + i) (by omega)
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M
  refine (((DerivedCategory.homologyFunctor C (n + i)).mapIso (DerivedCategory.Q.mapIso
    (CochainComplex.mapBifunctorShift₁Iso P S (MonoidalCategory.curriedTensor C) (-n)) ≪≫
      (DerivedCategory.Q.commShiftIso (-n)).app
        (CochainComplex.mapBifunctor P S (MonoidalCategory.curriedTensor C)))) ≪≫
    ((DerivedCategory.homologyFunctor C 0).shiftIso (-n) (n + i) i (by omega)).app _).isZero_iff.1
    hz

end AlgebraicGeometry.Scheme
