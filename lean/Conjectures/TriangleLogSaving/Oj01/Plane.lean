import Conjectures.TriangleLogSaving.Oj01.Data

/- SPDX-License-Identifier: Apache-2.0
The block and stack calculations are adapted from OH05.Pairs
by carl-joseph-lee in goldbach-proofs. Each bit 171*z+t below tests
whether the two points z and t lie on opposite sides of the row. -/
namespace OJOne
open Finset

def ones : ℕ := 2^171-1
def full : ℕ := 2^(171*171)-1
def block (x p : ℕ) := (p &&& ones) <<< (171*x)

/-- Repeat a mask in 2^n successive blocks. -/
def stack (p : ℕ) : ℕ → ℕ
  | 0 => p &&& ones
  | n + 1 =>
    let a := stack p n
    a ||| a <<< (171*2^n)


def stripes (p : ℕ) : ℕ :=
  (List.range 171).foldr (fun x r => (if p.testBit x then block x ones else 0) ||| r) 0

def plane (p : ℕ) := stripes p ^^^ stack p 8

variable {x z : ℕ}

theorem full_bit (hx : x ∈ D) (hz : z ∈ D) :
    full.testBit (171*x+z) = true := by
  rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have : x < 171 := mem_range.mp hx
  have : z < 171 := mem_range.mp hz
  omega

theorem block_bit (u p : ℕ) (hz : z ∈ D) :
    (block u p).testBit (171*x+z) = true ↔ x = u ∧ p.testBit z = true := by
  have : z < 171 := mem_range.mp hz
  rw [block, Nat.testBit_shiftLeft, Nat.testBit_and, ones, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨lo, hp, hi⟩
    have eq : x = u := by omega
    subst u
    simpa using hp
  · rintro ⟨rfl, hp⟩
    exact ⟨by omega, by simpa using hp, by omega⟩

theorem stack_bit (n p : ℕ) (hz : z ∈ D) :
    (stack p n).testBit (171*x+z) = true ↔ x < 2^n ∧ p.testBit z = true := by
  have : z < 171 := mem_range.mp hz
  induction n generalizing x with
  | zero =>
    rw [stack, Nat.testBit_and, ones, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, pow_zero]
    by_cases eq : x = 0
    · simp [eq, this]
    · have h : ¬171*x+z < 171 := by omega
      simp [h, eq]
  | succ n ih =>
    rw [stack, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, pow_succ]
    simp only [ih]
    by_cases h : x < 2^n
    · have lo : ¬171*x+z ≥ 171*2^n := by omega
      have dbl : x < 2^n*2 := by omega
      simp [h, lo, dbl]
    have ge : 171*x+z ≥ 171*2^n := by omega
    rw [show 171*x+z-171*2^n = 171*(x-2^n)+z by omega]
    simp only [ih]
    have eq : x-2^n < 2^n ↔ x < 2^n*2 := by omega
    simp [h, ge, eq]

theorem fold_bit {α : Type} (L : List α) (f : α → ℕ) (n : ℕ) :
    (L.foldr (fun a r => f a ||| r) 0).testBit n = true ↔
      ∃ a ∈ L, (f a).testBit n = true := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.testBit_or, ih]


theorem idx_ok (hx : x ∈ D) : (idx x).Nodup ∧ ∀ i ∈ idx x, i ∈ N := by
  have h := List.all_eq_true.mp checkedPoints x (List.mem_range.mpr (mem_range.mp hx))
  simp only [checkPoint, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun i hi => mem_range.mpr (h.1.2 i hi)⟩

theorem code_ok (b : Bool) (hx : x ∈ D) {i : ℕ} (hi : i ∈ N) :
    (code b i).testBit x = true ↔ x ∈ row (plan b) i := by
  have h := List.all_eq_true.mp checkedPoints x (List.mem_range.mpr (mem_range.mp hx))
  simp only [checkPoint, Bool.and_eq_true, List.all_eq_true] at h
  have r₀ := h.2 i (List.mem_range.mpr (mem_range.mp hi)) b (by cases b <;> simp)
  rw [beq_iff_eq.mp r₀]
  have ir : initial x i = true ↔ x ∈ r i := by
    simp [initial, r, hx, List.any_eq_true]
  simp only [addition, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ir,
    row, src, mem_union]
  have h175 : 175 ∈ G := by decide
  by_cases e : i = 175 <;> by_cases g : i ∈ G <;> simp [e, g, h175]

theorem stripes_bit (p : ℕ) (hx : x ∈ D) (hz : z ∈ D) :
    (stripes p).testBit (171*x+z) = true ↔ p.testBit x = true := by
  have h₁ : x < 171 := mem_range.mp hx
  have h₂ : z < 171 := mem_range.mp hz
  unfold stripes
  rw [fold_bit]
  constructor
  · rintro ⟨j, _, h⟩
    split at h
    · obtain ⟨rfl,_⟩ := (block_bit _ _ hz).mp h
      assumption
    · simp at h
  · intro h
    exact ⟨x, List.mem_range.mpr h₁, by
      simp only [h, ↓reduceIte]
      rw [block_bit _ _ hz]
      exact ⟨rfl, (Nat.testBit_two_pow_sub_one 171 z).trans (decide_eq_true h₂)⟩⟩

theorem plane_bit (b : Bool) {i : ℕ} (hi : i ∈ N) (hx : x ∈ D) (hz : z ∈ D) :
    (plane (code b i)).testBit (171*x+z) = true ↔ sep (row (plan b) i) x z := by
  have h₁ : x < 171 := mem_range.mp hx
  have h₂ : x < 2^8 := by norm_num; omega
  have a := (stripes_bit (code b i) hx hz).trans (code_ok b hx hi)
  have c := stack_bit (x := x) 8 (code b i) hz
  rw [and_iff_right h₂, code_ok b hz hi] at c
  rw [plane, Nat.testBit_xor]
  unfold sep
  cases h₃ : (stripes (code b i)).testBit (171*x+z) <;>
    cases h₄ : (stack (code b i) 8).testBit (171*x+z) <;>
    simp_all

end OJOne
