import Conjectures.TriangleLogSaving.Of05.Tests

namespace OF05
open OA07Frame Finset

-- The two bit sets and the column membership test use the encoding of OF02.
def eligible (a b : ℕ) : Bool :=
  let A : ℕ := 0x7fb7ffbeefdf7fffff4f7abb0000000000000000000
  let B : ℕ := 0x2f7fbff7dfb78aff79fffff7c000000000000000000
  decide (a < b) && (A.testBit a == A.testBit b) &&
    (B.testBit a == B.testBit b) && !((cols a).any fun i => rb i == (2^a ||| 2^b))

def winners : List (ℕ × ℕ) :=
  (List.range 171).flatMap fun a =>
    ((List.range 171).filter fun b => eligible a b && allPass a b).map (fun b => (a,b))

def complete : Bool :=
  (List.range 171).all fun a =>
    (List.range 171).all fun b => !eligible a b || fails a b || allPass a b

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma count_ok : winners.length = 399 := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma complete_ok : complete = true := by decide +kernel

lemma winners_mem (a b : ℕ) :
    (a,b) ∈ winners ↔ a ∈ D ∧ b ∈ D ∧ eligible a b = true ∧ allPass a b = true := by
  simp [winners, D, and_assoc]

lemma win_nodup : winners.Nodup := by
  unfold winners
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => List.Nodup.map (fun x y h => congrArg Prod.snd h) (List.nodup_range.filter _), ?_⟩
  apply (List.nodup_range (n := 171)).imp
  intro a b h
  apply List.disjoint_left.mpr
  intro p ha hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, he⟩ := List.mem_map.mp hb
  exact h (congrArg Prod.fst he.symm)

lemma either_pass_or_fail {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (h : eligible a b = true) :
    fails a b = true ∨ allPass a b = true := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp complete_ok a
    (List.mem_range.mpr (mem_range.mp ha))) b (List.mem_range.mpr (mem_range.mp hb))
  simpa only [h, Bool.not_true, Bool.false_or, Bool.or_eq_true] using hh

end OF05
