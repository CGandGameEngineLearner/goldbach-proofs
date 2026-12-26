import Conjectures.TriangleLogSaving.Ow04.Winners
import Conjectures.TriangleLogSaving.Ow04.OWBase

namespace OWBridge
open Finset

/- Recover the original tape index by skipping the six missing labels.
   The final fifteen labels comprise the twelve fixed cuts and three repairs. -/
private def old (i : ℕ) : ℕ :=
  if i < 30 then i else if i < 36 then i + 1 else if i < 45 then i + 2
  else if i < 100 then i + 3 else if i < 117 then i + 4
  else if i < 168 then i + 5 else i + 6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem retained : (range 169).image old = OU02.I \ OU02.L := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem codes_match : ∀ i ∈ range 169,
    K.code false (old i) = OWFixed.code i := by
  decide +kernel

private theorem original_rows : OU02.B = (range 169).image OWFixed.row := by
  rw [OU02.B, ← retained, image_image]
  apply image_congr
  intro i hi
  have h : old i ∈ OU02.I \ OU02.L := by
    rw [← retained]
    exact mem_image_of_mem old hi
  rw [Function.comp_apply, OU02.row_eq h]
  unfold K.R OWFixed.row
  rw [codes_match i hi]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem added_rows :
    OU02.H₀ ∪ three = (Ico 169 184).image OWFixed.row := by
  decide +kernel

theorem table_eq : OU02.M₀ ∪ three = OWFixed.I.image OWFixed.row := by
  have split : OWFixed.I = range 169 ∪ Ico 169 184 := by
    ext i
    simp only [OWFixed.I, mem_range, mem_union, mem_Ico]
    omega
  rw [OU02.M₀, union_assoc, original_rows, added_rows, split, image_union]

end OWBridge
