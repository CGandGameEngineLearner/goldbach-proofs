import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVPrefix096
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock104
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock112
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock120
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock128
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock136
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock144

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

theorem barrierV2_norm_prefix_104 :
    (∑ k ∈ Finset.range 104,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291355084 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (96 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_96 barrierV2_norm_block_104
  have hc : (1291245562 / 1000000000 : ℝ) + 109522 / 1000000000 =
      1291355084 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_112 :
    (∑ k ∈ Finset.range 112,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291434220 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (104 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_104 barrierV2_norm_block_112
  have hc : (1291355084 / 1000000000 : ℝ) + 79136 / 1000000000 =
      1291434220 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_120 :
    (∑ k ∈ Finset.range 120,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291491595 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (112 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_112 barrierV2_norm_block_120
  have hc : (1291434220 / 1000000000 : ℝ) + 57375 / 1000000000 =
      1291491595 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_128 :
    (∑ k ∈ Finset.range 128,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291533320 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (120 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_120 barrierV2_norm_block_128
  have hc : (1291491595 / 1000000000 : ℝ) + 41725 / 1000000000 =
      1291533320 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_136 :
    (∑ k ∈ Finset.range 136,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291563751 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (128 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_128 barrierV2_norm_block_136
  have hc : (1291533320 / 1000000000 : ℝ) + 30431 / 1000000000 =
      1291563751 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_144 :
    (∑ k ∈ Finset.range 144,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291586004 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (136 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_136 barrierV2_norm_block_144
  have hc : (1291563751 / 1000000000 : ℝ) + 22253 / 1000000000 =
      1291586004 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

end

end OAI.InternalCatalan
