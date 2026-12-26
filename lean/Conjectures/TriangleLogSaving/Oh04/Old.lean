import Conjectures.TriangleLogSaving.Oh04.Base

namespace OI
open Finset OE JG13KPrime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma distinct_masks :
    rangeAll 175 (fun i => decide (B i < 2^171) &&
      rangeAll i (fun j => B i != B j)) = true := by decide +kernel

private lemma original_info {i : ℕ} (hi : i < 175) :
    B i < 2^171 ∧ ∀ j < i, B i ≠ B j := by
  have h := (rangeAll_eq_true_iff _ _).mp distinct_masks _ hi
  simpa only [Bool.and_eq_true,decide_eq_true_eq,rangeAll_eq_true_iff,bne_iff_ne] using h

lemma row_inj_lt {i j : ℕ} (hi : i < 175) (hj : j < 175) (he : row i = row j) :
    i = j := by
  have hm : B i = B j := by
    rw [row_eq i hi,row_eq j hj] at he
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 171
    · have h := Finset.ext_iff.mp he k
      apply Bool.eq_iff_iff.mpr
      simpa only [mem_bits,hk,true_and] using h
    have hp : 2^171 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((original_info hi).1.trans_le hp),
        Nat.testBit_lt_two_pow ((original_info hj).1.trans_le hp)]
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((original_info hj).2 _ hl hm.symm).elim
  · exact hl
  exact ((original_info hi).2 _ hl hm).elim

theorem row_inj : Set.InjOn row (↑keep : Set ℕ) := by
  intro i hi j hj
  exact row_inj_lt (mem_range.mp (mem_sdiff.mp hi).1) (mem_range.mp (mem_sdiff.mp hj).1)

theorem keep_card : keep.card = 169 := by
  have hs : lost ⊆ I := by
    intro i hi
    simp only [lost,mem_insert,mem_singleton] at hi
    apply mem_range.mpr
    omega
  rw [keep,card_sdiff_of_subset hs,I,card_range,show lost.card = 6 by decide +kernel]

theorem old_card : old.card = 169 := by rw [old,card_image_of_injOn row_inj,keep_card]

end OI
