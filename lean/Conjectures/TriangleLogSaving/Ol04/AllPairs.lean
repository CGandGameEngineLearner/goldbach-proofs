import Conjectures.TriangleLogSaving.Ol04.Chunk0
import Conjectures.TriangleLogSaving.Ol04.Chunk1
import Conjectures.TriangleLogSaving.Ol04.Chunk2
import Conjectures.TriangleLogSaving.Ol04.Chunk3
import Conjectures.TriangleLogSaving.Ol04.Chunk4
import Conjectures.TriangleLogSaving.Ol04.Chunk5
import Conjectures.TriangleLogSaving.Ol04.Chunk6
import Conjectures.TriangleLogSaving.Ol04.Chunk7
import Conjectures.TriangleLogSaving.Ol04.Chunk8
import Conjectures.TriangleLogSaving.Ol04.Chunk9
import Conjectures.TriangleLogSaving.Ol04.Chunk10
import Conjectures.TriangleLogSaving.Ol04.Chunk11
import Conjectures.TriangleLogSaving.Ol04.Chunk12
import Conjectures.TriangleLogSaving.Ol04.Chunk13
import Conjectures.TriangleLogSaving.Ol04.Chunk14
import Conjectures.TriangleLogSaving.Ol04.Chunk15
namespace OL.Verify
def catalogue : List (ℕ × ℕ) := dataChunk0 ++ dataChunk1 ++ dataChunk2 ++ dataChunk3 ++ dataChunk4 ++ dataChunk5 ++ dataChunk6 ++ dataChunk7 ++ dataChunk8 ++ dataChunk9 ++ dataChunk10 ++ dataChunk11 ++ dataChunk12 ++ dataChunk13 ++ dataChunk14 ++ dataChunk15
set_option maxRecDepth 8192 in
theorem catalogue_checked : catalogue.all (fun p => checkRow p.1 p.2) = true := by
  simp only [catalogue, List.all_append, checkedChunk0, checkedChunk1, checkedChunk2, checkedChunk3, checkedChunk4, checkedChunk5, checkedChunk6, checkedChunk7, checkedChunk8, checkedChunk9, checkedChunk10, checkedChunk11, checkedChunk12, checkedChunk13, checkedChunk14, checkedChunk15, Bool.and_self]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem coverage : ∀ x ∈ D, ∃ w, checkRow x w = true := by
  have hr : catalogue.map Prod.fst = List.range 171 := by decide +kernel
  intro x hx
  have hx' : x ∈ catalogue.map Prod.fst := by rw [hr]; exact List.mem_range.mpr (Finset.mem_range.mp hx)
  obtain ⟨⟨a,w⟩,hw,he⟩ := List.mem_map.mp hx'
  change a = x at he
  subst a
  exact ⟨w,List.all_eq_true.mp catalogue_checked _ hw⟩
end OL.Verify
