import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H08Constant

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/SmoothAffine.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open FunctionField IsLocalRing Polynomial

namespace Curve

theorem FunctionField.Dominates.coe_eq_of_formallySmooth {F K : Type*} [Field F] [Field K]
    [Algebra F K] [IsFunctionField F K] {W : ValuationSubring K} {B : Subalgebra F K}
    [IsFractionRing B K] [Algebra.EssFiniteType F B] [Algebra.FormallySmooth F B]
    (h : Dominates W B) : (B : Set K) = W :=
  have : IsIntegrallyClosed B := .of_formallySmooth F B
  h.coe_eq_of_trdeg_le_one (IsFunctionField.trdeg_eq F K).le

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] [PerfectField k]

theorem smooth_of_coe_localAt_eq {B : Subalgebra k K} [Algebra.FiniteType k B]
    (normal : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → (localAt B W : Set K) = W) :
    Algebra.Smooth k B := by
  have presentation : Algebra.FinitePresentation k B :=
    Algebra.FinitePresentation.of_finiteType.1 ‹_›
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun ⟨p, _⟩ ↦ ?_), presentation⟩

  obtain ⟨W, hW, rfl⟩ := exists_eq_centre p
  have constants : W.IsOver k := fun a ↦ hW (B.algebraMap_mem a)
  have : Algebra.FormallySmooth k (localAt B W) := by
    rw [show localAt B W = constants.toSubalgebra from SetLike.coe_injective (normal W hW)]
    obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq W constants
    · exact .of_equiv Subalgebra.topEquiv.symm
    · exact (P.isLocalCoordinates P.ord_uniformizer).formallySmooth

  let e := Localization.algEquiv (centre B W hW).primeCompl (localAt B W)
  exact .of_equiv (e.symm.restrictScalars k)

end Curve
