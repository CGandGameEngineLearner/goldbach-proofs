/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Instances.Discrete
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.BaseChangeConventions
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ZeroDimensionalBaseChangePointsGeometry
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ZeroDimensionalBaseChangePointsFibrePoint
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ZeroDimensionalBaseChangePointsFibreTopology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ZeroDimensionalBaseChangePointsFibreHomeomorphism

/-!
# Points of a zero-dimensional scheme after field extension

## References

* [Stacks, Tag 00KH]
* [Stacks, Tag 00P4]
* [Stacks, Tag 00FV]
* [Stacks, Tag 01JT]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe v

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- A zero-dimensional finite-type scheme over an algebraically closed field has the
same finite discrete set of points after extension of the ground field. -/
theorem zeroDimensional_baseChange_points
    (k k' : Type v) [Field k] [Field k'] [IsAlgClosed k] [Algebra k k']
    (C : Scheme.{v}) [C.Over (Spec (.of k))]
    [IsSeparated (C ↘ Spec (.of k))]
    [LocallyOfFiniteType (C ↘ Spec (.of k))]
    [QuasiCompact (C ↘ Spec (.of k))]
    (hC : topologicalKrullDim C ≤ 0) :
    Finite C ∧ DiscreteTopology C ∧
      (∀ c : C, c ∈ closedPoints C ∧
        IsIso ((C ↘ Spec (.of k)).residueFieldMap c)) ∧
      (∀ c : C, ∃! z : (pullback (C ↘ Spec (.of k))
          (Spec.map (CommRingCat.ofHom (algebraMap k k'))) : Scheme.{v}),
        (pullback.fst (C ↘ Spec (.of k))
          (Spec.map (CommRingCat.ofHom (algebraMap k k')))).base z = c) ∧
      topologicalKrullDim
          (pullback (C ↘ Spec (.of k))
            (Spec.map (CommRingCat.ofHom (algebraMap k k'))) : Scheme.{v}) ≤ 0 ∧
      IsHomeomorph
        (pullback.fst (C ↘ Spec (.of k))
          (Spec.map (CommRingCat.ofHom (algebraMap k k')))).base := by
  obtain ⟨hfinite, hdiscrete, hclosed⟩ :=
    zeroDimensional_baseChange_geometry k C hC
  exact ⟨hfinite, hdiscrete, hclosed,
    zeroDimensional_baseChange_fibre_points k k' C hC,
    zeroDimensional_baseChange_fibre_topology k k' C hC,
    zeroDimensional_baseChange_fibre_homeomorphism k k' C hC⟩

end AlgebraicGeometry
