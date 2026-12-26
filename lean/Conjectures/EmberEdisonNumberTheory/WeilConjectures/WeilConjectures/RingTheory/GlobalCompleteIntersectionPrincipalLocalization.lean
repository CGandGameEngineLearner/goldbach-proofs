/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.CompleteIntersectionOverField
public import Mathlib.RingTheory.Localization.Away.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.GlobalCompleteIntersectionEquidimensional
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.Extension.Presentation.Basic

/-!
# Principal localization of a global complete intersection

A principal localization of a global complete intersection over a field is again a global
complete intersection over that field.

## Implementation details

The presentation is the composite of a presentation of the original algebra with
`Presentation.localizationAway`, reindexed by `Fin (n + 1)` and `Fin (c + 1)`. For the
dimension, the localized spectrum is an open subspace of the original one; equidimensionality
gives dimension `n - c` at any of its points.

## References

* [Stacks, Tag 00SA]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

namespace Algebra

/-- A principal localization of a global complete intersection over a field is a global
complete intersection over that field. -/
theorem isGlobalCompleteIntersection_localizationAway
    (k : Type u) (T : Type v) [Field k] [CommRing T] [Algebra k T]
    (hT : IsGlobalCompleteIntersection k T) (g : T) :
    IsGlobalCompleteIntersection k (Localization.Away g) := by
  classical
  by_cases hzero : Subsingleton (Localization.Away g)
  · exact Or.inl hzero
  have : Nontrivial (Localization.Away g) := not_subsingleton_iff_nontrivial.mp hzero
  have : Nontrivial T := (algebraMap T (Localization.Away g)).domain_nontrivial
  rcases hT with hT | ⟨n, c, f, hcn, ⟨e⟩, hdim⟩
  · exact False.elim (zero_ne_one (hT.elim 0 1))
  let A := MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)
  have : Nontrivial A := e.toEquiv.nontrivial
  let P : Presentation k T (Fin n) (Fin c) :=
    (Presentation.naive (v := f)).ofAlgEquiv e
  let Q := (Presentation.localizationAway (Localization.Away g) g).comp P
  let ev : Fin (n + 1) ≃ Unit ⊕ Fin n :=
    Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let er : Fin (c + 1) ≃ Unit ⊕ Fin c :=
    Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let Q' := Q.reindex ev er
  refine Or.inr ⟨n + 1, c + 1, Q'.relation, Nat.add_le_add_right hcn 1, ?_, ?_⟩
  · rw [Q'.span_range_relation_eq_ker]
    exact ⟨Q'.quotientEquiv.restrictScalars k⟩
  · rw [Nat.add_sub_add_right]
    let H := PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv
    let j := H.symm ∘ PrimeSpectrum.comap (algebraMap T (Localization.Away g))
    have hj : Topology.IsOpenEmbedding j :=
      H.symm.isOpenEmbedding.comp (PrimeSpectrum.localization_away_isOpenEmbedding _ g)
    have hA : topologicalKrullDim (PrimeSpectrum A) = (↑(n - c) : WithBot ℕ∞) := by
      rw [← H.isHomeomorph.topologicalKrullDim_eq] at hdim
      exact hdim
    have hlocal := AlgebraicGeometry.topologicalKrullDimAt_spec_quotient_mvPolynomial_of_eq
      k n c f inferInstance ⟨hcn, hA⟩
    rw [hj.isEmbedding.topologicalKrullDim_eq_range]
    apply le_antisymm
    · exact (topologicalKrullDim_subspace_le _ _).trans_eq hA
    · obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum (Localization.Away g)))
      rw [← hlocal (j x)]
      exact iInf₂_le (TopologicalSpace.Opens.mk (Set.range j) hj.isOpen_range)
        (Set.mem_range_self x)

end Algebra
