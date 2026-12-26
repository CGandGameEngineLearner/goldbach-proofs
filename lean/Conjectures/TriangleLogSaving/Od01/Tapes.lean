import Mathlib
import Conjectures.TriangleLogSaving.Od01.Space

/- RawD -/

namespace Reed
open Finset
def hit (t x i : ℕ) := (List.range 6).any fun j => (t / 2^(8*(6*x+j))) % 256 == i+1
theorem hit_eq (a x i : ℕ) (h : x ∈ D) : x ∈ recRows a i ↔ hit a x i = true := by
  simp only [recRows, mem_filter, h, true_and, hit, List.any_eq_true,
    List.mem_range,mem_range,beq_iff_eq]
def raw (b x i : ℕ) : Bool :=
  let c := x == 69 || x == 73 || x == 120 || x == 130
  if b = 0 then hit t x i else if b = 1 then hit u x i else
  if i = 110 then c else if i = 112 then (hit t x 110 || hit t x 112) && !c
  else hit t x i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000000 in
theorem values0 : (List.range 171).all (fun x => (List.range 175).all fun i =>
    (code 0 i).testBit x == raw 0 x i) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000000 in
theorem values1 : (List.range 171).all (fun x => (List.range 175).all fun i =>
    (code 1 i).testBit x == raw 1 x i) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000000 in
theorem values2 : (List.range 171).all (fun x => (List.range 175).all fun i =>
    (code 2 i).testBit x == raw 2 x i) = true := by
  decide +kernel
end Reed

/- RowsD -/

namespace Reed
open Finset
theorem actual (b : ℕ) (hb : b < 3) (i : ℕ) (hi : i ∈ I) : row b i = cells (code b i) := by
  have lt : i < 175 := mem_range.mp hi
  have vals : (List.range 171).all (fun x => (List.range 175).all fun j =>
      (code b j).testBit x == raw b x j) = true := by
    interval_cases b
    · exact values0
    · exact values1
    · exact values2
  ext x
  rw [mem_cells]
  by_cases h : x ∈ D
  · have lx : x < 171 := mem_range.mp h
    have eq := List.all_eq_true.mp (List.all_eq_true.mp vals x (List.mem_range.mpr lx)) i
      (List.mem_range.mpr lt)
    rw [beq_iff_eq] at eq
    rw [eq, and_iff_right h]
    by_cases h₀ : b = 0
    · simp [raw, row, h₀, old, hit_eq _ _ _ h]
    by_cases h₁ : b = 1
    · simp [raw, row, h₁, second, hit_eq _ _ _ h]
    by_cases hi₁ : i = 110
    · simp [raw, row, h₀, h₁, hi₁, hybrid, or_assoc]
    by_cases hi₂ : i = 112
    · simp [raw, row, h₀, h₁, hi₂, hybrid, old, hit_eq _ _ _ h, and_assoc]
    · simp [raw, row, h₀, h₁, hi₁, hi₂, hybrid, old, hit_eq _ _ _ h]
  · simp only [h,false_and,iff_false,row]
    have xl : 171 ≤ x := Nat.le_of_not_gt (mt mem_range.mpr h)
    split_ifs
    · simp [old, recRows, h]
    · simp [second, recRows, h]
    · unfold hybrid
      split_ifs <;> simp [old, recRows, h]
      omega
end Reed
