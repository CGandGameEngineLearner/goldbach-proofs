import Conjectures.TriangleLogSaving.Pb03.P3Base
import Conjectures.TriangleLogSaving.Pb03.PCBase

/- Adapted for PB03 from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   The first 169 labels are the retained rows and the last 14 are the proposed completion. -/
namespace PCFixed
open Finset
private def old (i : ℕ) : ℕ :=
  if i < 30 then i else if i < 36 then i + 1 else if i < 45 then i + 2
  else if i < 100 then i + 3 else if i < 117 then i + 4
  else if i < 168 then i + 5 else i + 6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem retained : (range 169).image old = F.I \ F.L := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem codes_match : ∀ i ∈ range 169,
    F.code (old i) = PCFixed.code i := by
  decide +kernel

private theorem original_rows : F.B = (range 169).image PCFixed.row := by
  change (F.I \ F.L).image F.r = _
  rw [ ← retained, image_image]
  apply image_congr
  intro i hi
  rw [Function.comp_apply]
  change (F.D.filter fun x => (F.code (old i)).testBit x = true) = row i
  rw [codes_match i hi]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem added_rows :
    P3.H = (Ico 169 183).image row := by
  decide +kernel

theorem table_eq : F.B ∪ P3.H = I.image row := by
  have split : I = range 169 ∪ Ico 169 183 := by
    ext i
    simp only [I, mem_range, mem_union, mem_Ico]
    omega
  rw [original_rows, added_rows, split, image_union]

theorem full_rank (hg : F.fullRank (F.B ∪ P3.H)) {d : ℕ → ℝ} (h : ∀ i ∈ I, lin d i = 0) : ∀ x ∈ D, d x = 0 := by
  apply hg d
  rw [table_eq]
  intro C hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  exact h i hi

end PCFixed
