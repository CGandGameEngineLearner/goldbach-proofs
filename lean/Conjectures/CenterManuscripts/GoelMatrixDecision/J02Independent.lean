import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/LinearAlgebra/Subspace/Independent.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

variable {K V A ι κ : Type*} [Ring K] [AddCommGroup V] [Module K V] [DecidableEq A] [Fintype ι]
  [Fintype κ] {W : A → Submodule K V} {s : ι → A} {t : κ → A} {v : ι → V} {w : κ → V}

theorem iSupIndep.sum_filter_eq (independent : iSupIndep W) (hv : ∀ i, v i ∈ W (s i))
    (hw : ∀ j, w j ∈ W (t j)) (eq : ∑ i, v i = ∑ j, w j) (a : A) :
    ∑ i with s i = a, v i = ∑ j with t j = a, w j := by

  have embeds : Function.Injective (DirectSum.coeLinearMap W) := independent.dfinsupp_lsum_injective
  have direct : ∑ i, DirectSum.of (W ·) (s i) ⟨v i, hv i⟩ =
      ∑ j, DirectSum.of (W ·) (t j) ⟨w j, hw j⟩ := embeds (by simpa using eq)
  simpa [Finset.sum_filter, DirectSum.coe_of_apply, apply_ite Subtype.val] using
    congr(($direct a : V))
