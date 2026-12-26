import Conjectures.TriangleLogSaving.Oo02.Basic

namespace OO02
open Finset OF04 OF05 OF02Frame OA07Frame
open scoped Classical
noncomputable section

-- Intersect the membership masks of every row of block i.
-- Only bit i survives, so no other block contains all these rows.
private def checkNumber (t : Bool) (i : ℕ) : Bool :=
  let l := rows t i
  decide (2 ≤ l.length ∧ l.length ≤ 1072 ∧
    common l (2 ^ size t - 1) = 2 ^ i)

private def peaks (t : Bool) : List ℕ :=
  (List.range (size t)).filter fun i => decide ((rows t i).length = 1072)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem checkedNumbers (t : Bool) :
    (List.range (size t)).all (checkNumber t) = true ∧
    (peaks t).length = (if t then 1 else 3) := by
  cases t <;> decide +kernel

theorem numbers (t : Bool) :
    (∀ i < size t, 2 ≤ (block t i).card ∧ (block t i).card ≤ 1072) ∧
    (∀ i < size t, ∀ j < size t, i ≠ j → ¬ block t i ⊆ block t j) ∧
    ((range (size t)).filter fun i => (block t i).card = 1072).card =
      (if t then 1 else 3) := by
  obtain ⟨hall,hpeak⟩ := checkedNumbers t
  have info (i : ℕ) (hi : i < size t) :
      2 ≤ (rows t i).length ∧ (rows t i).length ≤ 1072 ∧
      common (rows t i) (2 ^ size t - 1) = 2 ^ i := by
    exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [block_card]
    exact ⟨(info i hi).1,(info i hi).2.1⟩
  · intro i hi j hj hne hsub
    have hbit : (common (rows t i) (2 ^ size t - 1)).testBit j = true := by
      apply common_iff.mpr
      refine ⟨by rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact hj,?_⟩
      intro e he
      unfold rows at he
      obtain ⟨hm,hb⟩ := List.mem_filter.mp he
      exact (has_bit (i := j) hm).mp (hsub ((has_bit (i := i) hm).mpr hb))
    rw [(info i hi).2.2,Nat.testBit_two_pow,decide_eq_true_eq] at hbit
    exact hne (by first | exact hbit | exact hbit.symm)
  · have he : ((range (size t)).filter fun i => (block t i).card = 1072) =
        (peaks t).toFinset := by
      ext i
      simp only [peaks,mem_filter,mem_range,List.mem_toFinset,List.mem_filter,
        List.mem_range,decide_eq_true_eq,block_card]
    have hn : (peaks t).Nodup := List.nodup_range.filter _
    rw [he,List.toFinset_card_of_nodup hn]
    exact hpeak

end
end OO02
