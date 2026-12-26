import Conjectures.TriangleLogSaving.Os01.Decode

namespace OS01.Coord
open Finset OL.Law

private lemma read_bit {W : Finset ℕ} (hW : W ∈ laws) (x : ℕ) :
    dot (2^x) (mark W) = (mark W).testBit x := by
  have hx : ∀ i ∈ D, (2^x : ℕ).testBit i = true ↔ i ∈ ({x} : Finset ℕ) := by
    intro i _
    simp [Nat.testBit_two_pow,eq_comm]
  have h := dot_spec (mem_powerset.mp (mem_filter.mp hW).1) hx
    (fun i _ => mem_mark W i)
  apply Bool.eq_iff_iff.mpr
  rw [mem_mark, ← (show ∀ b : Bool, ¬ b = false ↔ b = true by decide), h]
  by_cases hw : x ∈ W <;> simp [hw]

lemma classify {W : Finset ℕ} (hW : W ∈ laws) :
    ∃ j ∈ range 16, mark W = stripe j := by
  have hl : mark W &&& 51 ≤ 51 := Nat.and_le_right
  obtain ⟨j,hj,hp⟩ := keys _ (mem_range.mpr (Nat.lt_succ_of_le hl))
    (by rw [Nat.and_assoc,Nat.and_self])
  obtain ⟨lt,rep⟩ := decode j hj
  refine ⟨j,hj,Nat.eq_of_testBit_eq ?_⟩
  intro x
  by_cases hx : x ∈ D
  · rw [← read_bit hW,projection hW hx,← hp,trim,rep x hx]
  · have hx' : 171 ≤ x := le_of_not_gt (fun h => hx (mem_range.mpr h))
    have hw : x ∉ W := fun h => hx (mem_powerset.mp (mem_filter.mp hW).1 h)
    have hs : stripe j < 2^x := lt.trans_le (Nat.pow_le_pow_right (by decide) hx')
    rw [Nat.testBit_lt_two_pow hs]
    exact Bool.eq_false_iff.mpr (fun h => hw ((mem_mark W x).mp h))

end OS01.Coord
