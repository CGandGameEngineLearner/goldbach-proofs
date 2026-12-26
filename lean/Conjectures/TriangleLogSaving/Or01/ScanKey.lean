import Conjectures.TriangleLogSaving.Or01.ScanBits

namespace OR01.Triples
open Finset
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 64000000 in
private lemma columns_ok :
    ∀ i ∈ I, ∀ x ∈ D,
      (column x).testBit i = (decide (i ∉ L) && (K.code false i).testBit x) := by
  decide +kernel

private lemma column_spec {x : ℕ} (hx : x ∈ D) (i : ℕ) :
    (column x).testBit i = true ↔ i ∈ I \ L ∧ x ∈ r i := by
  by_cases hi : i ∈ I
  · rw [columns_ok i hi x hx,Bool.and_eq_true,decide_eq_true_eq,mem_sdiff]
    by_cases hl : i ∈ L
    · simp [hl]
    · rw [← mark_row (mem_sdiff.mpr ⟨hi,hl⟩),mem_mark]
      simp [hi,hl]
  · have bound : ¬ i < 175 := fun h => hi (mem_range.mpr h)
    rw [column,Nat.testBit_mod_two_pow,decide_eq_false bound]
    simp [hi]

private lemma single_iff (M : ℕ) (S : Finset ℕ) (h : ∀ i, M.testBit i = true ↔ i ∈ S) :
    one M = true ↔ S.card = 1 := by
  rw [one,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo,Nat.isPowerOfTwo,card_eq_one]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i,?_⟩
    ext j
    rw [← h,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
    exact eq_comm
  · rintro ⟨i,rfl⟩
    refine ⟨i,Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.mpr ?_⟩
    rw [h,mem_singleton,Nat.testBit_two_pow,decide_eq_true_eq]
    exact eq_comm

private lemma xor_true (a b : Bool) :
    (a ^^ b) = true ↔ (a = true ↔ ¬ b = true) := by
  cases a <;> cases b <;> decide

lemma one_iff {x y u : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D) :
    one ((column x ^^^ column y) &&& (column x ^^^ column u)) = true ↔
    count B (x,y,x,u) = 1 := by
  rw [count,B,filter_image,card_image_of_injOn]
  · apply single_iff
    intro i
    rw [mem_filter,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor,Nat.testBit_xor,
      xor_true,xor_true,column_spec hx,column_spec hy,column_spec hu]
    by_cases hi : i ∈ I \ L <;> simp [hit,hi]
  · intro i hi j hj he
    exact row_inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 he

end OR01.Triples
