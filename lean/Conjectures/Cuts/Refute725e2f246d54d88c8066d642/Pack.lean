import Conjectures.Cuts.Refute725e2f246d54d88c8066d642.Test
import Conjectures.TriangleLogSaving.Oi02.Blocks

namespace EightTests
open Finset Orchard Orchard.Seeds

def clean (u : ℕ) := decide (((List.range 8).filter (sees u)).length ≤ 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem certified : (localCodes ++ candidates).all clean = true := by decide +kernel

theorem uniqueHit {U : Finset ℕ} (hu : U ∈ normal ∪ family)
    {k l : ℕ} (hk : k ∈ range 8) (hl : l ∈ range 8) (a : hit U k) (b : hit U l) :
    k = l := by
  have rep : ∃ u ∈ localCodes ++ candidates, cells u = U := by
    rcases mem_union.mp hu with h|h
    · obtain ⟨u,hn,rfl⟩ := mem_bundle.mp h
      exact ⟨u,List.mem_append_left _ hn,rfl⟩
    · obtain ⟨u,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ⟨u,List.mem_append_right _ hn,rfl⟩
  obtain ⟨u,hn,rfl⟩ := rep
  have h := of_decide_eq_true (List.all_eq_true.mp certified u hn)
  have sub : ({k,l} : Finset ℕ) ⊆ ((List.range 8).filter (sees u)).toFinset := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (mem_range.mp hk),(decode _ hk).mp a⟩)
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (mem_range.mp hl),(decode _ hl).mp b⟩)
  by_contra ne
  have c := ((card_le_card sub).trans (List.toFinset_card_le _)).trans h
  rw [card_pair ne] at c
  omega

end EightTests
