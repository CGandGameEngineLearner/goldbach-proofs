import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVPrefix192
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock200
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock208
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock216
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock224
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock225

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

theorem barrierV2_norm_prefix_200 :
    (∑ k ∈ Finset.range 200,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291640668 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (192 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_192 barrierV2_norm_block_200
  have hc : (1291638022 / 1000000000 : ℝ) + 2646 / 1000000000 =
      1291640668 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_208 :
    (∑ k ∈ Finset.range 208,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291642634 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (200 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_200 barrierV2_norm_block_208
  have hc : (1291640668 / 1000000000 : ℝ) + 1966 / 1000000000 =
      1291642634 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_216 :
    (∑ k ∈ Finset.range 216,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291644097 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (208 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_208 barrierV2_norm_block_216
  have hc : (1291642634 / 1000000000 : ℝ) + 1463 / 1000000000 =
      1291644097 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_224 :
    (∑ k ∈ Finset.range 224,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291645188 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (216 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_216 barrierV2_norm_block_224
  have hc : (1291644097 / 1000000000 : ℝ) + 1091 / 1000000000 =
      1291645188 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_225 :
    (∑ k ∈ Finset.range 225,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291645220 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (224 + 1),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_224 barrierV2_norm_block_225
  have hc : (1291645188 / 1000000000 : ℝ) + 32 / 1000000000 =
      1291645220 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

end

end OAI.InternalCatalan
