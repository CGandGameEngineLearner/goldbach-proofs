import Conjectures.TriangleLogSaving.Hj06.Check
import Conjectures.TriangleLogSaving.Hj06.Full
import Mathlib.Data.Finset.Card

namespace H6
open Finset

def flip (s : ℕ) := Nat.xor s (Nat.shiftLeft 1 (label s))

def trace : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | n+1, s => insert (label s) (trace n (flip s))

theorem trace_card (n s : ℕ) : (trace n s).card ≤ n := by
  induction n generalizing s with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

private theorem flip_ne (s x : ℕ) (h : x ≠ label s) :
    (flip s).testBit x = s.testBit x := by
  change (s ^^^ (1 <<< label s)).testBit x = s.testBit x
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne (Ne.symm h)]
  simp

theorem trace_valid (v u n s : ℕ) (h : testSlots v u n s = true) :
    (∀ x, s.testBit x = true → x ∈ trace n s) ∧
    (∀ x ∈ trace n s, v.testBit (slot u x) = true) := by
  induction n generalizing s with
  | zero =>
    rw [testSlots, Nat.beq_eq] at h
    subst s
    simp [trace]
  | succ n ih =>
    rw [testSlots, Bool.and_eq_true, Nat.beq_eq] at h
    have hv : v.testBit (slot u (label s)) = true := by
      have hh := h.1
      change (v >>> slot u (label s)) &&& 1 = 1 at hh
      rwa [Nat.and_one_is_mod, Nat.mod_two_eq_one_iff_testBit_zero,
        Nat.testBit_shiftRight, Nat.add_zero] at hh
    obtain ⟨ha,hb⟩ := ih (flip s) h.2
    rw [trace]
    constructor
    · intro x hx
      by_cases he : x = label s
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (ha x ((flip_ne s x he).trans hx)))
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact hv
      · exact hb x hx

theorem slot_bounds (u x : ℕ) (hx : x < 4096) :
    slot u x < 262144 ∧ slot u x % 4096 = x := by
  let r := (u >>> x) &&& repMask
  let y := 63 &&& (r % 32767)
  have hy : y ≤ 63 := Nat.and_le_left
  change x + (y <<< 12) < 262144 ∧ (x + (y <<< 12)) % 4096 = x
  rw [Nat.shiftLeft_eq, show 2^12 = (4096:ℕ) by decide]
  omega

def swapped (u x0 j0 x : ℕ) : ℕ := bif Nat.beq x x0 then j0 else slot u x

theorem swapped_eq (u x0 j0 : ℕ) : swapped u x0 j0 x0 = j0 := by
  rw [swapped, show Nat.beq x0 x0 = true by rw [Nat.beq_eq]]
  rfl

theorem swapped_ne (u x0 j0 x : ℕ) (h : x ≠ x0) :
    swapped u x0 j0 x = slot u x := by
  rw [swapped, show Nat.beq x x0 = false by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact h]
  rfl

private theorem add_front (V : Finset ℕ) (hv : V ⊆ range 127) (r x n : ℕ)
    (hr : r < 2^128) (h : killed V r.testBit) (h' : ∀ j < n, killed V (row x j)) :
    ∀ j < n+1, killed V (row (r ||| (x <<< 128)) j) := by
  intro j hj
  cases j with
  | zero =>
    refine killed_congr h ?_
    intro t ht
    have lt := mem_range.mp (hv ht)
    simp [row, Nat.testBit_shiftLeft, show ¬t ≥ 128 by omega]
  | succ j =>
    refine killed_congr (h' j (by omega)) ?_
    intro t ht
    have lt : 128 ≤ 128*(j+1)+t := by omega
    have z := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) lt))
    unfold row
    rw [Nat.testBit_or, z, Bool.false_or, Nat.testBit_shiftLeft,
      decide_eq_true lt, Bool.true_and, show 128*(j+1)+t-128=128*j+t by omega]

theorem fetch_lt (f : ℕ → ℕ) (k : ℕ) : fetch f k < 2^128 :=
  Nat.lt_of_le_of_lt Nat.and_le_left (by decide : cut < 2^128)

theorem matrix_killed (f : ℕ → ℕ) (base u x0 j0 n s : ℕ)
    (V : Finset ℕ) (hv : V ⊆ range 127)
    (h : ∀ x ∈ trace n s, killed V (fetch f (base+swapped u x0 j0 x)).testBit) :
    ∀ j < n, killed V (row (matrix f base u x0 j0 n s) j) := by
  induction n generalizing s with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [trace] at h
    rw [matrix]
    exact add_front V hv _ _ n (fetch_lt f _) (h _ (mem_insert_self _ _))
      (ih (flip s) fun x hx => h _ (mem_insert_of_mem hx))

end H6
