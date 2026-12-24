import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.G10Main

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

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {t n : ℕ} {a b x : ι → K} {k : ι}
  {S : Finset (Place K)}

section Units

noncomputable def proximityOn (S : Finset (Place K)) (y : K) : ℝ :=
  placeAverage (Set.indicator S fun w ↦ log⁺ (w.abs y))

theorem proximityOn_nonneg (y : K) : 0 ≤ proximityOn S y :=
  placeAverage_nonneg (Set.indicator_nonneg fun _ _ ↦ posLog_nonneg)

theorem proximityOn_eq_absLogHeight₁ {y : K} (le : ∀ w ∉ S, w.abs y ≤ 1) :
    proximityOn S y = absLogHeight₁ y := by
  rw [proximityOn, absLogHeight₁_eq_placeAverage, Set.indicator_eq_self.2]
  exact Function.support_subset_iff'.2 fun w hw ↦ by simpa [posLog_eq_zero_iff] using le w hw

theorem log_le_finrank_mul_proximityOn {w : Place K} (hw : w ∈ S) (y : K) :
    log (w.abs y) ≤ finrank ℚ K * proximityOn S y := by
  have finiteY := (Place.hasFiniteSupport_log_abs y).posLog.indicator (↑S)
  grw [proximityOn, ← le_finrank_mul_placeAverage (Set.indicator_nonneg fun _ _ ↦ posLog_nonneg) w]
  simp [hw, posLog_apply]

variable [DecidableEq ι]

variable (S x) in
open Classical in

noncomputable def sumSystem (ha : a k ≠ 0) : FormSystem K ι Bool where
  frame replace := if replace then .updateRow 1 k a else 1
  independent replace := Matrix.linearIndependent_rows_of_det_ne_zero <| by
    cases replace <;> simp [← Matrix.cramer_transpose_apply, ha]
  places := S
  chart w := 1 < w.abs (x k / a ⬝ᵥ x)

theorem frame_sumSystem (ha : a k ≠ 0) (replace : Bool) (i : ι) :
    (sumSystem x S ha).frame replace i = if replace ∧ i = k then a else Pi.single i 1 := by
  ext j
  cases replace <;> simp [sumSystem, Matrix.updateRow_apply, Matrix.one_eq_pi_single, ite_apply]

theorem le_logSize_proximity (ha : a k ≠ 0) (unit : ∀ w ∉ S, ∀ i, w.abs (x i) = 1) :
    Fintype.card ι * absLogHeight x + proximityOn S (x k / a ⬝ᵥ x) ≤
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
        Set.indicator S (fun w ↦ log⁺ (w.abs (x k / a ⬝ᵥ x))) w ≤ ∑ i, L.proximity x w i := by
    by_cases hw : w ∈ S
    · grw [Set.indicator_of_mem (mem_coe.2 hw), gain, ← L.le_proximity x hw]
      simp
    ·
      have := Nonempty.intro k
      simp [L, sumSystem, FormSystem.proximity, hw, unit w hw]

  have finP := L.hasFiniteSupport_proximity x
  have finL := Place.hasFiniteSupport_log_iSup_abs x
  have finX (i) := Place.hasFiniteSupport_log_abs (x i)
  have finA := (Place.hasFiniteSupport_log_abs (x k / a ⬝ᵥ x)).posLog.indicator (↑S)
  rw [Subspace.logSize, ← placeAverage_sum]
  grw [← placeAverage_mono local_le, placeAverage_add, placeAverage_sub,
    placeAverage_const_mul, placeAverage_sum]
  simp [absLogHeight_eq_placeAverage, proximityOn]

end Units

theorem exists_places (hb : ∀ i, b i ≠ 0) : ∃ S : Finset (Place K), (∀ v, .infinite v ∈ S) ∧
    (∀ w ∉ S, ∀ i, w.abs (b i) = 1) ∧
      truncatedCount {v | .finite v ∈ S} ≤ 2 * ∑ i, absLogHeight₁ (b i) := by

  classical
  obtain ⟨T, finite, count_le, ord_lt⟩ := exists_truncatedCount_le_natAbs_ord_lt b one_pos
  let S : Finset (Place K) := univ.image .infinite ∪ finite.toFinset.image .finite
  refine ⟨S, by simp [S], fun w hw i ↦ ?_, by simpa [S] using count_le⟩
  cases w with
  | infinite v => simp [S] at hw
  | finite v =>

    simpa [Place.abs_finite_eq_one_iff, v.valuation_eq_exp_neg_ord (hb i)] using
      ord_lt v (by simpa [S] using hw) i

end PowerSum
