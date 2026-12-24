import Conjectures.CenterManuscripts.GoelRationalQuotients.G12Relation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/PowerSum/LowerBound.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/
-- Normalization bounds for coefficients of a rational hyperplane.
open NumberField Real Finset

namespace SparseRat
theorem ratio_box {x : ℚ} {t : ℕ} (h : absLogHeight₁ x ≤ t) :
    x.num.natAbs ≤ 3 ^ t ∧ x.den ≤ 3 ^ t := by
  have eq := absLogHeight₁_ratCast (K := ℚ) x
  rw [Rat.cast_id] at eq
  have pos : 0 < max (x.num.natAbs : ℝ) x.den :=
    lt_of_lt_of_le (by exact_mod_cast x.den_pos) (le_max_right _ _)
  have ht : max (x.num.natAbs : ℝ) x.den ≤ (3 : ℝ) ^ t := by
    calc
      _ = rexp (absLogHeight₁ x) := by rw [eq, exp_log pos]
      _ ≤ rexp t := exp_le_exp.mpr h
      _ = rexp 1 ^ t := by simp
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) _
  exact_mod_cast max_le_iff.mp ht

theorem ratio_bound {ι : Type} [Finite ι] {z : ι → ℚ} {h : ℕ}
    (hz : absLogHeight z ≤ h) (i j : ι) :
    (z i / z j).num.natAbs ≤ 3 ^ h ∧ (z i / z j).den ≤ 3 ^ h :=
  ratio_box ((absLogHeight₁_div_le_absLogHeight z i j).trans hz)

end SparseRat
