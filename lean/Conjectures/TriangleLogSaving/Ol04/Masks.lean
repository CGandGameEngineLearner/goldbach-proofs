import Conjectures.TriangleLogSaving.Ol04.Rows
namespace OL
open Finset
private def decoded (x : ℕ) : List ℕ :=
  (List.range 6).map fun j => tape / 2^(8*(6*x+j)) % 256
private def agrees (i : ℕ) : Bool :=
  (List.range 171).all fun x => (R i).testBit x == (decoded x).contains (i+1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
private theorem checked : (List.range 175).all agrees = true := by decide +kernel

theorem R_eq : ∀ i ∈ I, ∀ x ∈ D, (R i).testBit x = true ↔ x ∈ r i := by
  intro i hi x hx
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr (Finset.mem_range.mp hi))
  have he := List.all_eq_true.mp h x (List.mem_range.mpr (Finset.mem_range.mp hx))
  rw [beq_iff_eq.mp he]
  simp only [decoded, List.contains_iff_mem, List.mem_map, List.mem_range, r,
    Finset.mem_filter, hx, true_and, Finset.mem_range]
end OL
