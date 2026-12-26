/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.Weil.Tensor.NativeWeilTensorRingedTripleComplex
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SixFunctors.TransportedTensorComparison

/-! # Defining squares for the explicit native chain associator

Transport the explicit chain models through localization.

## References

* Stacks Project, Tags 06YN, 06YU, 0FPQ and 0FPT.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option Elab.async false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite WeilConjectures
namespace AlgebraicGeometry.ProEtaleWeilSheaf

attribute [local irreducible] SheafOfModules.monoidalCategory
  Functor.mapDerivedCategory Functor.mapDerivedCategoryFactors
  DerivedCategory instCategoryDerivedCategory DerivedCategory.Q

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]
  (b : NativeWeilTensorRingedBridge k₀ l X)
  (T : ProEtaleWeilSheaf k₀ l X ⥤ ProEtaleWeilSheaf k₀ l X ⥤
    ProEtaleWeilSheaf k₀ l X)
  [T.Additive] [∀ P, (T.obj P).Additive]
  [∀ P Q : CochainComplex (ProEtaleWeilSheaf k₀ l X) ℤ, P.HasMapBifunctor Q T]
  (adj : T ⊣₂ ihomBifunctor k₀ l X)
  (A : NativeWeilRingedTensorComplexes b T adj)

-- The ringed cochain monoidal structure needs a deep search for its graded tensor instances.
/-- The explicit preimage associator satisfies its defining ringed model square. -/
theorem nativeRingedAssociatorComplex_square
    (P Q N : CochainComplex (ProEtaleWeilSheaf k₀ l X) ℤ) :
    letI := SheafOfModules.isMonoidal_W_independentCoefficients b.R
    letI := SheafOfModules.monoidalCategory b.R
    let Ec := b.native.functor.mapHomologicalComplex (.up ℤ)
    Ec.map (nativeRingedAssociatorComplex b T adj A P Q N).hom ≫
        (nativeRingedTripleRight b T adj A P Q N).hom =
      (nativeRingedTripleLeft b T adj A P Q N).hom ≫
        (α_ (Ec.obj P) (Ec.obj Q) (Ec.obj N)).hom := by
  have := SheafOfModules.isMonoidal_W_independentCoefficients b.R
  let := SheafOfModules.monoidalCategory b.R
  dsimp only [nativeRingedAssociatorComplex]
  exact preimageAssociator_square (b.native.functor.mapHomologicalComplex (.up ℤ))
    (X := (b.native.functor.mapHomologicalComplex (.up ℤ)).obj P)
    (Y := (b.native.functor.mapHomologicalComplex (.up ℤ)).obj Q)
    (Z := (b.native.functor.mapHomologicalComplex (.up ℤ)).obj N)
    (nativeRingedTripleLeft b T adj A P Q N) (nativeRingedTripleRight b T adj A P Q N)

end AlgebraicGeometry.ProEtaleWeilSheaf
