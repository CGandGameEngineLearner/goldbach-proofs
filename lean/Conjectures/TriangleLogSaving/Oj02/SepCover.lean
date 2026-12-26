import Conjectures.TriangleLogSaving.Oj02.SepBlock0
import Conjectures.TriangleLogSaving.Oj02.SepBlock1
import Conjectures.TriangleLogSaving.Oj02.SepBlock2
import Conjectures.TriangleLogSaving.Oj02.SepBlock3
namespace OJ.Verify
def catalogue : List (ℕ × List ℕ) := dataSepBlock0 ++ dataSepBlock1 ++ dataSepBlock2 ++ dataSepBlock3
set_option maxRecDepth 8192 in
theorem catalogue_checked : catalogue.all (fun p => checkRow p.1 p.2) = true := by
  simp only [catalogue, List.all_append, checkedSepBlock0, checkedSepBlock1, checkedSepBlock2, checkedSepBlock3, Bool.and_self]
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
end OJ.Verify
