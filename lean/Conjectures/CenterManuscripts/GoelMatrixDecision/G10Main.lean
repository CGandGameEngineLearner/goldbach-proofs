import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.G08HyperplaneOfGap

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/Main.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField Module Matrix Real

namespace Subspace

def subspaceThreshold (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 3)

namespace FormSystem

private theorem lt_two_pow_of_le_pow_mul {m W k M : ℕ} (pos : 0 < W) (hk : k ≤ W)
    (le : m ≤ W ^ k * M) : m < 2 ^ (2 * W ^ 2 * (Nat.log 2 M + 1)) := by
  set l := Nat.log 2 M + 1
  have length_le : W * W + l ≤ 2 * W ^ 2 * l := by
    nlinarith only [pow_pos pos 2, show 0 < l by omega]
  calc m ≤ (2 ^ W) ^ W * M := by grw [le, ← W.lt_two_pow_self, hk]
    _ < (2 ^ W) ^ W * 2 ^ l := by
        gcongr
        exact Nat.lt_pow_succ_log_self one_lt_two M
    _ ≤ _ := by grw [← pow_mul, ← pow_add, length_le]

section Constant

variable {n R d t q X : ℕ} (one_le : 1 ≤ n)
  (hX : X = 10 * (2 ^ n) ^ 3 * n * (n ^ 2 + 1) * (n * (t + 1) + 1))
include one_le hX

private theorem eight_le_invMargin : 8 ≤ X := by
  grw [hX, ← Nat.one_le_two_pow, ← t.zero_le, ← one_le]
  norm_num

private theorem errorRatio_le : (2 ^ n + 1) ^ 2 * ((q + 2) * (n + 1) ^ 2 * (8 * d)) ≤
    heightThreshold (2 ^ n) (q + d) X q := by

  have two_le : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  calc _ ≤ (2 * 2 ^ n) ^ 2 * ((2 ^ n + (q + d)) * (2 * (n ^ 2 + 1)) * (8 * (q + d))) := by
        gcongr ?_ ^ 2 * (?_ * ?_ * ?_) <;> nlinarith
    _ = (q + d) * (1 * (2 ^ n) ^ 2 * 1 * (n ^ 2 + 1) * 1) * (64 * (2 ^ n + (q + d))) := by ring
    _ ≤ (q + d) * X * (64 * (2 ^ n + (q + d))) := by

        rw [hX]
        gcongr <;> omega
    _ ≤ _ := mul_le_heightThreshold two_le (eight_le_invMargin one_le hX) ..

private theorem heightThreshold_sq_le (hq : q ≤ R ^ n) :
    heightThreshold (2 ^ n) (q + d) X q ^ 2 ≤ subspaceThreshold n R d t := by

  obtain ⟨W, hW⟩ : ∃ W, W = 16 * (n + R + 1) := ⟨_, rfl⟩
  rw [subspaceThreshold, ← hW, heightThreshold, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  set l := Nat.log 2 ((d + 1) * (t + 1)) + 1
  set z := (max ((q + d + 1) * 2 ^ n) X).size
  show 2 ^ 48 * (5 * (q + 1) * (2 ^ n) ^ 2) * X ^ 4 * z ^ 3 * 2 ≤
    W ^ (3 * n + 37) * (t + 1) ^ 4 * l ^ 3

  obtain ⟨_, _, _⟩ : 32 ≤ W ∧ 3 * n + 5 ≤ W ∧ 16 * (R + 1) ≤ W := by omega
  clear hW
  have q_lt : q + 1 ≤ (R + 1) ^ n := hq.trans_lt (Nat.pow_lt_pow_left R.lt_add_one (by omega))
  have X_le : X ≤ (2 ^ n) ^ 3 * W ^ 5 * (t + 1) :=
    calc X ≤ W * (2 ^ n) ^ 3 * W * W ^ 2 * (W * (t + 1)) := by
          rw [hX]
          gcongr <;> nlinarith
      _ = _ := by ring

  have frames_lt : (q + d + 1) * 2 ^ n < 2 ^ (2 * W ^ 2 * l) :=
    lt_two_pow_of_le_pow_mul (pos := by omega) (hk := by omega) <|
      calc _ ≤ (q + 1) * (d + 1) * 2 ^ n := by gcongr; nlinarith
        _ ≤ W ^ n * ((d + 1) * (t + 1)) * W ^ n := by
            grw [q_lt, ← t.zero_le]
            gcongr <;> omega
        _ = W ^ (2 * n) * ((d + 1) * (t + 1)) := by ring
  have X_lt : X < 2 ^ (2 * W ^ 2 * l) :=
    lt_two_pow_of_le_pow_mul (k := 3 * n + 5) (pos := by omega) (hk := by omega) <|
      calc X ≤ (W ^ n) ^ 3 * W ^ 5 * ((d + 1) * (t + 1)) := by
            grw [X_le, ← d.zero_le]
            gcongr <;> omega
        _ = _ := by ring
  have z_le : z ≤ 2 * W ^ 2 * l := Nat.size_le.2 (max_lt frames_lt X_lt)

  have powers_le : (q + 1) * (2 ^ n) ^ 14 ≤ W ^ (3 * n) :=
    calc _ ≤ (R + 1) ^ n * (2 ^ 14) ^ n := by grw [q_lt, pow_right_comm]
      _ = (16 * (R + 1) * 32 * 32) ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ (W * W * W) ^ n := by gcongr
      _ = W ^ (3 * n) := by ring
  calc _ ≤ 2 ^ 48 * (5 * (q + 1) * (2 ^ n) ^ 2) * ((2 ^ n) ^ 3 * W ^ 5 * (t + 1)) ^ 4 *
          (2 * W ^ 2 * l) ^ 3 * 2 := by grw [z_le, X_le]
    _ = (q + 1) * (2 ^ n) ^ 14 * (5 * 2 ^ 52 * W ^ 26) * ((t + 1) ^ 4 * l ^ 3) := by ring
    _ ≤ W ^ (3 * n) * (W ^ 11 * W ^ 26) * ((t + 1) ^ 4 * l ^ 3) := by

        grw [powers_le, show 5 * 2 ^ 52 ≤ 32 ^ 11 by norm_num]
        gcongr
    _ = _ := by ring

end Constant

variable {K ι φ : Type} [Field K] [NumberField K] [WittVanishing.HasSmallInterpolants K] [Fintype ι]
  [Nonempty ι] [Fintype φ] (S : FormSystem K ι φ) {R : ℕ} {η : ℝ} {x : ι → K}

theorem exists_hyperplane (t : ℕ) (card_le : (Fintype.card φ) ≤ R ^ (Fintype.card ι))
    (height_le : ∀ c i, affineAbsLogHeight (S.frame c i) ≤ η)
    (large : subspaceThreshold (Fintype.card ι) R (finrank ℚ K) t *
      (1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S.places}) ≤
        logSize (S.proximity x))
    (near : ((Fintype.card ι) + 1 / (t + 1)) * absLogHeight x ≤ logSize (S.proximity x)) :
    ∃ y ≠ 0, y ⬝ᵥ x = 0 ∧ absLogHeight y ≤ 4 ^ (Fintype.card ι) * ((Fintype.card ι) + 1) ^ 2 * (1 + η) := by

  let : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  have hη : 0 ≤ η := (affineAbsLogHeight_nonneg _).trans <|
    height_le (S.chart (.infinite (Classical.arbitrary _))) (Classical.arbitrary _)
  have one_le : (1 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.card_pos
  have d_pos : 0 < (finrank ℚ K) := finrank_pos

  have discr_nonneg := log_abs_discr_nonneg K
  have places_nonneg := truncatedCount_nonneg (S := {v | .finite v ∈ S.places})
  set E := 1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S.places} with hE
  set Λ := 8 * (finrank ℚ K) * E with hΛ
  have E_le : E ≤ Λ := le_mul_of_one_le_left (by linarith) (mod_cast by omega)
  have data_le : η + logDegreeRootDiscr K ≤ Λ := by

    grw [logDegreeRootDiscr_le_mul, hΛ, hE, ← places_nonneg]
    nlinarith [show (1 : ℝ) ≤ (finrank ℚ K) from mod_cast d_pos]

  obtain ⟨B, μ, forms_le, side_mem, volume_eq, fits, finite, mean_le⟩ :=
    S.exists_box x height_le data_le hη (by linarith)
  set V := logSize (S.proximity x)
  have V_nonneg : 0 ≤ V := large.trans' (by positivity)

  have volume_le : logSize B.side ≤ (Fintype.card ι) * V := by linarith [volume_eq]
  have rows_le (f i) : absLogHeight (B.frame f i) ≤ 1 + η := by linarith [forms_le f i]
  have one_le_add : 1 ≤ 1 + η := by linarith
  obtain ⟨Y, length, basis⟩ := B.exists_isMinkowskiBasis side_mem

  set γ := V / (((Fintype.card ι) ^ 2 + 1) * ((Fintype.card ι) * (t + 1) + 1)) with hγ
  have room : (Fintype.card ι) * (absLogHeight x - V + (Fintype.card ι) * γ) + γ ≤ -logSize B.side :=
    calc _ ≤ (Fintype.card ι) * (V / ((Fintype.card ι) + 1 / (t + 1)) - V + (Fintype.card ι) * γ) + γ := by
          grw [← (le_div_iff₀' (by positivity)).2 near]
      _ = -(((Fintype.card ι) - 1) * V) := by rw [hγ]; field
      _ = -logSize B.side := by rw [volume_eq]
  set X := 10 * (2 ^ (Fintype.card ι)) ^ 3 * (Fintype.card ι) * ((Fintype.card ι) ^ 2 + 1) * ((Fintype.card ι) * (t + 1) + 1) with hX
  have gap_eq : 10 * (2 ^ (Fintype.card ι)) ^ 3 * ((Fintype.card ι) * V / X) = γ := by
    rw [hγ, hX]
    push_cast
    field

  set T := heightThreshold (2 ^ (Fintype.card ι)) ((Fintype.card φ) + (finrank ℚ K)) X (Fintype.card φ) with hT
  have threshold : T * ((2 ^ (Fintype.card ι) + 1) ^ 2 * B.error) ≤ (Fintype.card ι) * V :=
    have ratio_le : (2 ^ (Fintype.card ι) + 1) ^ 2 * B.error ≤ T * E := by
      grw [hT, ← errorRatio_le Fintype.card_pos hX]
      simp [AdelicBox.error, hΛ, mul_assoc]
    calc _ ≤ (T ^ 2 : ℕ) * E := by grw [ratio_le, sq, Nat.cast_mul, mul_assoc]
      _ ≤ subspaceThreshold (Fintype.card ι) R (finrank ℚ K) t * E := by
          grw [heightThreshold_sq_le Fintype.card_pos hX card_le]
      _ ≤ (Fintype.card ι) * V := by grw [large, ← one_le, one_mul]

  have eight_le : 8 ≤ X := eight_le_invMargin Fintype.card_pos hX
  exact B.exists_hyperplane (s := absLogHeight x - V) one_le_add rows_le volume_le basis eight_le
    (large := threshold) (hγ := gap_eq.le) fits finite mean_le room

end FormSystem

end Subspace
