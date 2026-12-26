import Conjectures.TriangleLogSaving.Oj02.Choices
import Conjectures.TriangleLogSaving.Oj02.SepMask

namespace OJ.Opt
open Finset Verify

def parity (u : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => parity u n ^^ u.testBit n

def dot (u w : ℕ) := parity (u &&& w) 171

theorem dot_add (u v w : ℕ) :
    dot (u ^^^ v) w = (dot u w ^^ dot v w) := by
  have h (n : ℕ) : parity ((u ^^^ v) &&& w) n =
      (parity (u &&& w) n ^^ parity (v &&& w) n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [parity,ih,Nat.testBit_and,Nat.testBit_xor]
      generalize parity (u &&& w) n = a
      generalize parity (v &&& w) n = b
      cases a <;> cases b <;> cases u.testBit n <;> cases v.testBit n <;>
        cases w.testBit n <;> rfl
  exact h 171

private theorem parity_spec (u n : ℕ) :
    parity u n = false ↔ Even ((range n).filter fun x => u.testBit x).card := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity,range_add_one,filter_insert]
    have hn : n ∉ ((range n).filter fun x => u.testBit x) :=
      fun h => notMem_range_self (mem_filter.mp h).1
    cases he : u.testBit n with
    | false => simpa only [Bool.false_eq_true,ite_false,Bool.xor_false] using ih
    | true =>
      rw [ite_eq_left rfl,card_insert_of_notMem hn]
      rw [Nat.even_iff] at ih ⊢
      cases h : parity u n <;> rw [h] at ih <;> simp at ih ⊢ <;> omega


theorem dot_spec {u w : ℕ} {U W : Finset ℕ} (hw : W ⊆ D)
    (hu : ∀ x ∈ D, u.testBit x = true ↔ x ∈ U)
    (hW : ∀ x ∈ D, w.testBit x = true ↔ x ∈ W) :
    dot u w = false ↔ Even (U ∩ W).card := by
  have he : (D.filter fun x => (u &&& w).testBit x) = U ∩ W := by
    ext x
    by_cases hx : x ∈ D
    · simp only [mem_filter,mem_inter,hx,true_and,Nat.testBit_and,Bool.and_eq_true,
        hu x hx,hW x hx]
    · exact iff_of_false (fun h => hx (mem_filter.mp h).1)
        (fun h => hx (hw (mem_inter.mp h).2))
  rw [← he]
  exact parity_spec _ _

theorem view_eq (w : ℕ) : ∀ x ∈ D, w.testBit x = true ↔ x ∈ bitsView w := by
  intro x hx
  simp [bitsView,hx]

def full := 2^171 - 1

theorem full_eq : ∀ x ∈ D, full.testBit x = true ↔ x ∈ D := by
  intro x _
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact mem_range.symm

theorem GN : G ⊆ N := by decide +kernel
theorem XD : X ⊆ D := by decide +kernel
theorem IN : I ⊆ N := by
  intro i hi
  exact mem_range.mpr (Nat.lt_trans (mem_range.mp hi) (by decide : 175 < 176))

theorem original {i : ℕ} (hi : i ∈ I) : ∀ x ∈ D, (M i).testBit x = true ↔ x ∈ r i := by
  have hn : i ≠ 175 := ne_of_lt (mem_range.mp hi)
  simpa only [src, ite_eq_right hn] using M_spec i (IN hi)

private theorem disj : ∀ i ∈ G, ∀ x ∈ X, (M i).testBit x = false := by
  decide +kernel

theorem triple_spec {i n : ℕ} (hi : i ∈ G) (hn : bitsView n ⊆ X) :
    ∀ x ∈ D, (M i ^^^ n).testBit x = true ↔ x ∈ src i ∪ bitsView n := by
  intro x hx
  rw [mem_union, ← M_spec i (GN hi) x hx, ← view_eq n x hx, Nat.testBit_xor]
  cases e : n.testBit x with
  | false => simp
  | true =>
    rw [disj i hi x (hn ((view_eq n x hx).mp e))]
    simp

def base (i : ℕ) := if i = 175 then 175 else 30

theorem base_mem (i : ℕ) : base i ∈ [30,175] := by
  unfold base
  split <;> simp

theorem base_choices (i : ℕ) : choices (base i) = choices i := by
  unfold base
  split
  · subst i
    rfl
  · simp [choices, *]

end OJ.Opt
