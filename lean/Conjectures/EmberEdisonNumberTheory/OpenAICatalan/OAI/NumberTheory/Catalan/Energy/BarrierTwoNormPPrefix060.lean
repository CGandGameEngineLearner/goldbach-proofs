import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormPBlock008
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormPBlock016
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormPBlock024
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormPBlock032
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormPBlock040
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormPBlock048
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormPBlock056
import Conjectures.EmberEdisonNumberTheory.OpenAICatalan.OAI.NumberTheory.Catalan.Energy.BarrierTwoNormPBlock060

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

theorem barrierP2_norm_prefix_8 :
    (∑ k ∈ Finset.range 8,
      barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (63955376 / 1000000000 : ℝ) := by
  simpa only [Nat.zero_add] using barrierP2_norm_block_8


theorem barrierP2_norm_prefix_16 :
    (∑ k ∈ Finset.range 16,
      barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (66099843 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (8 + 8),
    barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierP2_norm_prefix_8 barrierP2_norm_block_16
  have hc : (63955376 / 1000000000 : ℝ) + 2144467 / 1000000000 =
      66099843 / 1000000000 := by norm_num
  rw [hc] at h
  exact h


theorem barrierP2_norm_prefix_24 :
    (∑ k ∈ Finset.range 24,
      barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (66277863 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (16 + 8),
    barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierP2_norm_prefix_16 barrierP2_norm_block_24
  have hc : (66099843 / 1000000000 : ℝ) + 178020 / 1000000000 =
      66277863 / 1000000000 := by norm_num
  rw [hc] at h
  exact h


theorem barrierP2_norm_prefix_32 :
    (∑ k ∈ Finset.range 32,
      barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (66284386 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (24 + 8),
    barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierP2_norm_prefix_24 barrierP2_norm_block_32
  have hc : (66277863 / 1000000000 : ℝ) + 6523 / 1000000000 =
      66284386 / 1000000000 := by norm_num
  rw [hc] at h
  exact h


theorem barrierP2_norm_prefix_40 :
    (∑ k ∈ Finset.range 40,
      barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (66291864 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (32 + 8),
    barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierP2_norm_prefix_32 barrierP2_norm_block_40
  have hc : (66284386 / 1000000000 : ℝ) + 7478 / 1000000000 =
      66291864 / 1000000000 := by norm_num
  rw [hc] at h
  exact h


theorem barrierP2_norm_prefix_48 :
    (∑ k ∈ Finset.range 48,
      barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (66295287 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (40 + 8),
    barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierP2_norm_prefix_40 barrierP2_norm_block_48
  have hc : (66291864 / 1000000000 : ℝ) + 3423 / 1000000000 =
      66295287 / 1000000000 := by norm_num
  rw [hc] at h
  exact h


theorem barrierP2_norm_prefix_56 :
    (∑ k ∈ Finset.range 56,
      barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (66295839 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (48 + 8),
    barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierP2_norm_prefix_48 barrierP2_norm_block_56
  have hc : (66295287 / 1000000000 : ℝ) + 552 / 1000000000 =
      66295839 / 1000000000 := by norm_num
  rw [hc] at h
  exact h


theorem barrierP2_norm_prefix_60 :
    (∑ k ∈ Finset.range 60,
      barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (66295876 / 1000000000 : ℝ) := by
  change (∑ k ∈ Finset.range (56 + 4),
    barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤ _
  rw [Finset.sum_range_add]
  have h := add_le_add barrierP2_norm_prefix_56 barrierP2_norm_block_60
  have hc : (66295839 / 1000000000 : ℝ) + 37 / 1000000000 =
      66295876 / 1000000000 := by norm_num
  rw [hc] at h
  exact h


end

end OAI.InternalCatalan
