import Conjectures.TriangleLogSaving.Oe02.Arrays

/-!
The six bytes for a point give the incident rows, numbered from one.
Comparison with the transposed table uses the checked list-mask lemmas
from minervaowl7's JG13.
-/
namespace OE
open Finset JG13KPrime

private def sixBytes (x : ℕ) : List ℕ :=
  (List.range 6).map fun j => tape / 2^(8*(6*x+j)) % 256

private def checkTransposed (i : ℕ) : Bool :=
  rangeAll 171 fun x =>
    (B i).testBit x == (listMask (sixBytes x) 0).testBit (i+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem transposed : rangeAll 175 checkTransposed = true := by decide +kernel

theorem mem_row {i x : ℕ} (hi : i < 175) (hx : x < 171) :
    x ∈ row i ↔ (B i).testBit x = true := by
  have hr := (rangeAll_eq_true_iff 175 checkTransposed).mp transposed i hi
  have heq := eq_of_beq ((rangeAll_eq_true_iff 171 _).mp hr x hx)
  rw [heq, listMask_zero_testBit, List.contains_iff_mem]
  simp only [row, D, mem_filter, mem_range, hx, true_and, sixBytes, List.mem_map,
    List.mem_range]

end OE
