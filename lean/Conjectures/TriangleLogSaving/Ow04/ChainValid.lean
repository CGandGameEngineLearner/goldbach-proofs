import Conjectures.TriangleLogSaving.Ow04.ChainData
import Conjectures.TriangleLogSaving.Ow04.MeetCover

/- Adapted for OW04 from rrnadesuwa's Ou04/Cover.lean, goldbach-proofs
   ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We verify lists of nested rows and inclusion of each indexed clique. -/
noncomputable section
namespace OWFixed.Meet
open Finset

private def chainOK (s : Slot) : Bool :=
  decide (s ≠ []) && decide s.Nodup &&
    s.all fun i => decide (i < 184) && s.all fun j =>
      (code i &&& code j) == code i || (code j &&& code i) == code j

private lemma code_subset {i j : ℕ} (h : (code i &&& code j) = code i) :
    row i ⊆ row j := by
  intro x hx
  obtain ⟨hx, ht⟩ := mem_row.mp hx
  apply mem_row.mpr
  refine ⟨hx, ?_⟩
  have hb := congrArg (fun k : ℕ => k.testBit x) h
  simpa only [Nat.testBit_and, ht, Bool.true_and] using hb

private theorem chain_sound {s : Slot} (h : chainOK s = true) : admissible s := by
  simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, ?_, ?_⟩
  · intro i hi
    exact mem_range.mpr (h.2 i (List.mem_toFinset.mp hi)).1
  · intro i hi j hj
    exact ((h.2 i (List.mem_toFinset.mp hi)).2 j (List.mem_toFinset.mp hj)).imp
      code_subset code_subset

private def chainBits : List ℕ → ℕ
  | [] => 0
  | i :: t => 2 ^ i ||| chainBits t

private def represents (n : ℕ) (A : Finset ℕ) := ∀ i : ℕ, n.testBit i = true ↔ i ∈ A

private lemma chain_spec (s : Slot) : represents (chainBits s) (sides s) := by
  intro j
  unfold sides
  induction s with
  | nil => simp [chainBits]
  | cons i t ih =>
    simp only [chainBits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, List.toFinset_cons, mem_insert, ih]
    exact or_congr eq_comm Iff.rfl

private theorem union_spec {n m : ℕ} {A B : Finset ℕ}
    (ha : represents n A) (hb : represents m B) : represents (n ||| m) (A ∪ B) := by
  intro i
  rw [Nat.testBit_or, Bool.or_eq_true, ha i, hb i, mem_union]

private theorem disjoint_spec {n m : ℕ} {A B : Finset ℕ}
    (ha : represents n A) (hb : represents m B) (h : (n &&& m) = 0) : Disjoint A B := by
  apply disjoint_left.mpr
  intro i hi hj
  have ht : (n &&& m).testBit i = true := by
    rw [Nat.testBit_and, (ha i).mpr hi, (hb i).mpr hj]
    rfl
  simp only [h, Nat.zero_testBit, Bool.false_eq_true] at ht

private def frameOK (k : ℕ) (f : Frame) : Bool :=
  let a := chainBits f.a
  let b := chainBits f.b
  let c := chainBits f.c
  let d := chainBits f.d
  chainOK f.a && chainOK f.b && chainOK f.c && chainOK f.d &&
    ((a &&& b) == 0) && (((a ||| b) &&& c) == 0) && (((a ||| b ||| c) &&& d) == 0) &&
    ((mask k &&& (a ||| b ||| c ||| d)) == mask k)

private theorem frame_sound {k : ℕ} {f : Frame} (h : frameOK k f = true) :
    f.Valid ∧ cluster k ⊆ f.foot := by
  simp only [frameOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hab⟩,habc⟩,habcd⟩,hm⟩ := h
  have h1 := chain_spec f.a
  have h2 := chain_spec f.b
  have h3 := chain_spec f.c
  have h4 := chain_spec f.d
  have h12 := union_spec h1 h2
  have h123 := union_spec h12 h3
  refine ⟨⟨chain_sound ha, chain_sound hb, chain_sound hc, chain_sound hd,
    disjoint_spec h1 h2 hab, disjoint_spec h12 h3 habc, disjoint_spec h123 h4 habcd⟩, ?_⟩
  intro i hi
  apply (union_spec h123 h4 i).mp
  have he := congrArg (fun n : ℕ => n.testBit i) hm
  simpa only [Nat.testBit_and, (mem_cluster.mp hi).2, Bool.true_and] using he

set_option maxRecDepth 16384 in
set_option maxHeartbeats 70000000 in
private theorem all_frames :
    (List.range 1507).all (fun k => frameOK k (frame k)) = true := by
  decide +kernel

theorem valid_frame (k : ℕ) (hk : k < 1507) :
    (frame k).Valid ∧ cluster k ⊆ (frame k).foot :=
  frame_sound (List.all_eq_true.mp all_frames k (List.mem_range.mpr hk))

end OWFixed.Meet
end
