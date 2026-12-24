import Conjectures.TriangleLogSaving.Nx05.NxSlotA
import Conjectures.TriangleLogSaving.Nx05.NxSlotB
import Conjectures.TriangleLogSaving.Nx05.NxGrid
namespace NXF
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma tapeLaw {i : ℕ} (hi : i ∈ I) (x : Fin 171) : x.val ∈ L i ↔ slot i x.val := by
  have u : i < 175 := mem_range.mp hi
  by_cases a : i < 12
  · exact slota ⟨i,a⟩ x
  by_cases b0 : i < 40
  · have w := slot0 ⟨i-12,by omega⟩ x
    simpa only [Nat.sub_add_cancel (by omega : 12 ≤ i)] using w
  by_cases b1 : i < 68
  · have w := slot1 ⟨i-40,by omega⟩ x
    simpa only [Nat.sub_add_cancel (by omega : 40 ≤ i)] using w
  by_cases b2 : i < 96
  · have w := slot2 ⟨i-68,by omega⟩ x
    simpa only [Nat.sub_add_cancel (by omega : 68 ≤ i)] using w
  by_cases b3 : i < 124
  · have w := slot3 ⟨i-96,by omega⟩ x
    simpa only [Nat.sub_add_cancel (by omega : 96 ≤ i)] using w
  by_cases b4 : i < 152
  · have w := slot4 ⟨i-124,by omega⟩ x
    simpa only [Nat.sub_add_cancel (by omega : 124 ≤ i)] using w
  have w := slot5 ⟨i-152,by omega⟩ x
  simpa only [Nat.sub_add_cancel (by omega : 152 ≤ i)] using w
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma frozen {i : ℕ} (hi : i ∈ I) :
    (D.filter fun x => ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1) = R i := by
  ext x
  have sub : R i ⊆ D := fun y hy => mem_range.mpr (subtest ⟨i,mem_range.mp hi⟩ y hy)
  rw [mem_filter]
  constructor
  · intro h
    exact List.mem_toFinset.mpr ((tapeLaw hi ⟨x,mem_range.mp h.1⟩).mpr h.2)
  intro h
  exact ⟨sub h,(tapeLaw hi ⟨x,mem_range.mp (sub h)⟩).mp (List.mem_toFinset.mp h)⟩
end NXF
