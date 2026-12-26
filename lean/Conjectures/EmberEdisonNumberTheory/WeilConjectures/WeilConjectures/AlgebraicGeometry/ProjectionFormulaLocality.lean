/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedOpenRestrictionMaps
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedTensorStructure
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedPullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SchemeDerivedDirectImage
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.AffineDerivedPullbackTensorTilde
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedDirectImageOpenRestriction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectionFormulaLocalityLocalToGlobal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectionFormulaLocalityGlobalToLocal

/-! # Locality of the projection-formula isomorphism

The map `φ` below is the canonical projection-formula map for `f`, `E`, and
`K`; the statement records that its being an isomorphism is local on an open
cover of the target.

## References

* Stacks Project, Cohomology, Equation 20.54.2.1, and Perfect, Lemma 36.22.1 (Tag 08EU).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u w v

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

set_option autoImplicit false

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings X.toRingedSpace))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))]

/-- Isomorphy of the projection-formula map can be checked on an open cover
(Stacks, Tag 08EU). -/
theorem projectionFormula_isIso_iff_openCover
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (E : schemeDerivedCategory X) (K : schemeDerivedCategory Y)
    (I : Type v) (U : I → Y.Opens)
    (hcover : ∀ y : Y, ∃ i : I, y ∈ U i)
    (φ : ((schemeDerivedDirectImage f).obj E) ⊗ K ⟶
      (schemeDerivedDirectImage f).obj
        (E ⊗ ((derivedPullback f).obj K))) :
    IsIso φ ↔ ∀ i : I,
      IsIso ((schemeOpenRestriction Y (U i)).mapDerivedCategory.map φ) := by
  constructor
  · exact projectionFormula_global_to_local f E K I U φ
  · exact projectionFormula_local_to_global f E K I U hcover φ

end AlgebraicGeometry
