import Conjectures.TriangleLogSaving.Ot02.Last

namespace OT02
open Finset
open scoped Classical

/- Discard one redundant reading separately within each of the nine
   disjoint blocks. The directions in Rank give a three-dimensional
   space, whereas at most two readings now remain. -/
theorem cannot {H : Family} (v : valid H) (n : H.card ≤ 11) (s : both H)
    (r : ∀ C ∈ H, regular C) : ¬full ((B ∪ H).erase (OT02.r 27)) := by
  have all : ∀ j ∈ range 9, redundant H j := by
    intro j hj
    have hj' := mem_range.mp hj
    by_cases e : j < 6
    · exact first_six v s.2 r e
    by_cases e' : j = 8
    · exact e' ▸ last_group v s r
    exact middle v s.2 r (by omega)
  unfold redundant at all
  choose! f hf hb hz using all
  let R := (range 9).image f
  have sub : R ⊆ H := image_subset_iff.mpr hf
  have sz : R.card = 9 := by
    unfold R
    rw [card_image_of_injOn,card_range]
    intro i hi j hj e
    rw [← hb i hi,e,hb j hj]
  have left : (H \ R).card ≤ 2 := by
    rw [card_sdiff_of_subset sub,sz]
    omega
  apply low_rank left
  intro u hu C hc
  by_cases h : C ∈ R
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    apply hz i hi u
    intro F hF key ne
    apply hu
    refine mem_sdiff.mpr ⟨hF,?_⟩
    intro gone
    obtain ⟨j,hj,rfl⟩ := mem_image.mp gone
    exact ne (congrArg f ((hb j hj).symm.trans key))
  · exact hu _ (mem_sdiff.mpr ⟨hc,h⟩)

end OT02
