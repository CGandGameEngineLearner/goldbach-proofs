import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVPrefix144
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock152
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock160
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock168
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock176
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock184
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormVBlock192

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

theorem barrierV2_norm_prefix_152 :
    (∑ k ∈ Finset.range 152,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291602316 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (144 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_144 barrierV2_norm_block_152
  have hc : (1291586004 / 1000000000 : ℝ) + 16312 / 1000000000 =
      1291602316 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_160 :
    (∑ k ∈ Finset.range 160,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291614303 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (152 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_152 barrierV2_norm_block_160
  have hc : (1291602316 / 1000000000 : ℝ) + 11987 / 1000000000 =
      1291614303 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_168 :
    (∑ k ∈ Finset.range 168,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291623128 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (160 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_160 barrierV2_norm_block_168
  have hc : (1291614303 / 1000000000 : ℝ) + 8825 / 1000000000 =
      1291623128 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_176 :
    (∑ k ∈ Finset.range 176,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291629641 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (168 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_168 barrierV2_norm_block_176
  have hc : (1291623128 / 1000000000 : ℝ) + 6513 / 1000000000 =
      1291629641 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_184 :
    (∑ k ∈ Finset.range 184,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291634456 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (176 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_176 barrierV2_norm_block_184
  have hc : (1291629641 / 1000000000 : ℝ) + 4815 / 1000000000 =
      1291634456 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

theorem barrierV2_norm_prefix_192 :
    (∑ k ∈ Finset.range 192,
      barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (1291638022 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (184 + 8),
    barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierV2_norm_prefix_184 barrierV2_norm_block_192
  have hc : (1291634456 / 1000000000 : ℝ) + 3566 / 1000000000 =
      1291638022 / 1000000000 := by norm_num
  rw [hc] at h
  exact h

end

end OAI.InternalCatalan
