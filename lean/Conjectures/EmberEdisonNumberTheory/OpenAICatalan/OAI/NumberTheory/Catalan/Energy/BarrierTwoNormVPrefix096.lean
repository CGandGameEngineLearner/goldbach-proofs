import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVPrefix048
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock056
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock064
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock072
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock080
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock088
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock096

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

theorem barrierV2_norm_prefix_56 :
    (∑ k ∈ Finset.range 56,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1289566570 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (48 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_48 barrierV2_norm_block_56
  have hc : (1288705246 / 1000000000 : ℝ) + 861324 / 1000000000 =
      1289566570 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_64 :
    (∑ k ∈ Finset.range 64,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1290163878 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (56 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_56 barrierV2_norm_block_64
  have hc : (1289566570 / 1000000000 : ℝ) + 597308 / 1000000000 =
      1290163878 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_72 :
    (∑ k ∈ Finset.range 72,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1290583641 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (64 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_64 barrierV2_norm_block_72
  have hc : (1290163878 / 1000000000 : ℝ) + 419763 / 1000000000 =
      1290583641 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_80 :
    (∑ k ∈ Finset.range 80,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1290881186 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (72 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_72 barrierV2_norm_block_80
  have hc : (1290583641 / 1000000000 : ℝ) + 297545 / 1000000000 =
      1290881186 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_88 :
    (∑ k ∈ Finset.range 88,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291093422 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (80 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_80 barrierV2_norm_block_88
  have hc : (1290881186 / 1000000000 : ℝ) + 212236 / 1000000000 =
      1291093422 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_96 :
    (∑ k ∈ Finset.range 96,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291245562 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (88 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_88 barrierV2_norm_block_96
  have hc : (1291093422 / 1000000000 : ℝ) + 152140 / 1000000000 =
      1291245562 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

end

end OAI.InternalCatalan
