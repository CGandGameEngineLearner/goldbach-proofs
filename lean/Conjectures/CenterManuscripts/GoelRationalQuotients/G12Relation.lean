import Conjectures.CenterManuscripts.GoelRationalQuotients.G11Integral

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
open NumberField Module Real Finset Subspace

namespace PowerSum
variable {K ι : Type} [Field K] [NumberField K] [WittVanishing.HasSmallInterpolants K]
  [Fintype ι] [DecidableEq ι] {a x : ι → K} {k : ι} {S : Finset (Place K)}

theorem integral_relation (ha : a k ≠ 0)
    (unit : ∀ w ∉ S, ∀ i ≠ k, w.abs (x i) = 1)
    {t : ℕ} {η Λ : ℝ} (form : affineAbsLogHeight a ≤ η)
    (large : subspaceThreshold (Fintype.card ι) 2 (finrank ℚ K) t *
      (1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S}) ≤ Λ)
    (height : absLogHeight x ≤ ((t : ℝ) + 1) * Λ)
    (close :
      ((∀ w ∉ S, w.abs (x k) ≤ 1) ∧ absLogHeight₁ (x k) + Λ ≤ proximityOn S (x k / a ⬝ᵥ x)) ∨
      ((∀ w ∉ S, w.abs (x k) = 1) ∧ Λ ≤ proximityOn S (x k / a ⬝ᵥ x))) :
    ∃ z ≠ 0, z ⬝ᵥ x = 0 ∧
      absLogHeight z ≤ 4 ^ (Fintype.card ι) * ((Fintype.card ι) + 1) ^ 2 * (1 + η) := by
  classical
  have : Nonempty ι := ⟨k⟩
  let L := sumSystem x S ha
  have form_le (c i) : affineAbsLogHeight (L.frame c i) ≤ η := by
    apply le_trans _ form
    apply absLogHeight_le_of_range_subset
    rw [frame_sumSystem]
    split_ifs <;> simp [Option.forall, Option.exists, Pi.single_apply, ← or_assoc, em']
  have h0 : 0 ≤ (Fintype.card ι : ℝ) * absLogHeight x :=
    mul_nonneg (by positivity) (absLogHeight_nonneg _)
  have h1 : (Fintype.card ι : ℝ) * absLogHeight x + Λ ≤ Subspace.logSize (L.proximity x) := by
    rcases close with ⟨integral,loc⟩|⟨eq,loc⟩
    · refine le_trans ?_ (proximity_with_one_integral ha unit integral)
      linarith only [loc]
    · refine le_trans (add_le_add le_rfl loc) (le_logSize_proximity ha ?_)
      intro w hw i
      by_cases hi : i = k
      · subst i; exact eq w hw
      · exact unit w hw i hi
  have h2 : absLogHeight x / ((t:ℝ) + 1) ≤ Λ :=
    (div_le_iff₀' (by positivity)).2 height
  refine L.exists_hyperplane (R := 2) t (Nat.le_self_pow Fintype.card_ne_zero 2) form_le
    (le_trans large ((le_add_of_nonneg_left h0).trans h1)) ?_
  rw [add_mul, one_div_mul_eq_div]
  exact le_trans (add_le_add_right h2 _) h1
end PowerSum
