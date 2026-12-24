import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H05LinearSys
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H17Punctured

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/VectorField/Basic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField WithZero

namespace Curve

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsFunctionField K L]

theorem mem_range_of_derivation_eq_zero [CharZero K] [IsIntegrallyClosedIn K L]
    {D : Derivation K L L} (hD : D ≠ 0) {g : L} (zero : D g = 0) :
    g ∈ Set.range (algebraMap K L) := by
  refine IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (IsAlgebraic.isIntegral (by_contra fun hg ↦ hD ?_))
  ext f
  simp [apply_eq_derivation_mul_apply (Transcendental.diff_ne_zero hg) D f, zero]

variable [IsAlgClosed K] (genus_le : genus K L ≤ 1)
include genus_le

theorem sections_neg_divForm_ne_bot {ω : Ω[L⁄K]} (hω : ω ≠ 0) : (-divForm ω).sections ≠ ⊥ := by

  have riemann := riemann_roch hω (-divForm ω)
  have double (zero : (divForm ω + divForm ω).ell = 0) : genus K L = 0 := by
    simp only [← ell_divForm_eq_genus hω, Divisor.ell_eq_zero_iff, Submodule.eq_bot_iff] at zero ⊢
    exact fun f hf ↦ mul_self_eq_zero.1 (zero _ (Divisor.mul_mem_sections hf hf))
  rw [sub_neg_eq_add, map_neg, deg_divForm hω] at riemann
  exact Divisor.ell_eq_zero_iff.not.1 (by omega)

theorem exists_regular_derivation_of_genus_le_one : ∃ D : Derivation K L L,
    D ≠ 0 ∧ ∀ P : Place K L, Set.MapsTo D P.ring P.ring := by

  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := K) (K := L)
  have dt := ht.diff_ne_zero
  obtain ⟨f, hf, f_ne⟩ := (Submodule.ne_bot_iff _).1 (sections_neg_divForm_ne_bot genus_le dt)
  refine ⟨f • derivation K t, fun zero ↦ f_ne ?_, fun P ↦ (P.mapsTo_ring_iff dt _).2 ?_⟩
  · simpa [derivation_self dt] using congr($zero t)
  · simpa [derivation_self dt] using hf P

end Curve
