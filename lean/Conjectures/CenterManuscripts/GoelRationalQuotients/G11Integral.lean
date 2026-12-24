import Conjectures.CenterManuscripts.GoelMatrixDecision.G04LowerBound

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


-- Extension of PowerSum.le_logSize_proximity for an S-integral coordinate.
open NumberField Module Real Finset Subspace

namespace PowerSum
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
  {a x : ι → K} {k : ι} {S : Finset (Place K)}

theorem proximity_with_one_integral (ha : a k ≠ 0)
    (unit : ∀ w ∉ S, ∀ i ≠ k, w.abs (x i) = 1)
    (integral : ∀ w ∉ S, w.abs (x k) ≤ 1) :
    Fintype.card ι * absLogHeight x + proximityOn S (x k / a ⬝ᵥ x) - absLogHeight₁ (x k) ≤
      Subspace.logSize ((sumSystem x S ha).proximity x) := by
  let L := sumSystem x S ha
  have gain (w : Place K) : log⁺ (w.abs (x k / a ⬝ᵥ x)) =
      ∑ i, log (w.abs (x i)) - ∑ i, log (w.abs (L.value x w i)) := by
    have coordinate (i) (other : i ≠ k) : L.value x w i = x i := by
      simp [L, FormSystem.value, frame_sumSystem, other]
    rw [← sum_sub_distrib, Fintype.sum_eq_single k (by simp +contextual [coordinate]),
      FormSystem.value, frame_sumSystem]
    obtain lt | le := lt_or_ge 1 (w.abs (x k) / w.abs (a ⬝ᵥ x))
    ·
      obtain ⟨hx, ne⟩ := div_ne_zero_iff.1 (one_pos.trans lt).ne'
      simp [L, sumSystem, lt, log_div hx ne, posLog_eq_log (lt.le.trans (le_abs_self _))]
    ·
      simp [L, sumSystem, le, le.not_gt, posLog_eq_zero_iff, abs_div]


  have local_le (w : Place K) :
      Fintype.card ι * log (⨆ l, w.abs (x l)) - ∑ i, log (w.abs (x i)) +
        Set.indicator S (fun w ↦ log⁺ (w.abs (x k / a ⬝ᵥ x))) w - log⁺ (w.abs ((x k)⁻¹))
          ≤ ∑ i, L.proximity x w i := by
    by_cases hw : w ∈ S
    · apply le_trans (sub_le_self _ posLog_nonneg)
      grw [Set.indicator_of_mem (mem_coe.2 hw), gain, ← L.le_proximity x hw]
      simp
    · have : Nonempty ι := ⟨k⟩
      have hh : log (⨆ l, w.abs (x l)) ≤ 0 := by
        apply log_nonpos ((w.abs.nonneg (x k)).trans (le_ciSup (Finite.bddAbove_range (fun i ↦ w.abs (x i))) k))
        exact ciSup_le fun i ↦ if h : i = k then h.symm ▸ integral w hw else (unit w hw i h).le
      have hz : ∑ i, log (w.abs (x i)) = log (w.abs (x k)) :=
        Fintype.sum_eq_single k fun i hi ↦ by rw [unit w hw i hi, log_one]
      rw [hz, Set.indicator_of_notMem (by simpa using hw), add_zero,
          map_inv₀, posLog_apply, log_inv]
      have hs := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card ι)) hh
      have hp : ∑ i, L.proximity x w i = 0 := by
        simp [L, sumSystem, FormSystem.proximity, hw]
      rw [hp]
      linarith only [hs, le_max_right (0:ℝ) (-log (w.abs (x k)))]
  have finP := L.hasFiniteSupport_proximity x
  have finL := Place.hasFiniteSupport_log_iSup_abs x
  have finX (i) := Place.hasFiniteSupport_log_abs (x i)
  have finA := (Place.hasFiniteSupport_log_abs (x k / a ⬝ᵥ x)).posLog.indicator (↑S)
  have finB := (Place.hasFiniteSupport_log_abs ((x k)⁻¹)).posLog
  rw [Subspace.logSize, ← placeAverage_sum]
  grw [← placeAverage_mono local_le, placeAverage_sub, placeAverage_add, placeAverage_sub,
    placeAverage_const_mul, placeAverage_sum]
  rw [← absLogHeight₁_eq_placeAverage ((x k)⁻¹), absLogHeight₁_inv]
  simp [absLogHeight_eq_placeAverage, proximityOn]
end PowerSum
