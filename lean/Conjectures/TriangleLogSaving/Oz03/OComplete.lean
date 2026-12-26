import Conjectures.TriangleLogSaving.Oz03.ZReady
import Conjectures.TriangleLogSaving.Oz03.ZLoss
import Conjectures.TriangleLogSaving.Oz03.ZLower
import Conjectures.TriangleLogSaving.Oz03.Zp0Force
import Conjectures.TriangleLogSaving.Oz03.Zp1Force
import Conjectures.TriangleLogSaving.Oz03.Zp2Force
import Conjectures.TriangleLogSaving.Oz03.OResults
import Conjectures.TriangleLogSaving.Oz03.OPositive
import Conjectures.TriangleLogSaving.Oz03.OQuad

namespace Z3
open Finset OV03 PairErasure OW02 OZ01
open scoped Classical

theorem survivors : survive = cleared := by
  have data := OZ03Ext.loss OZ03Ext.ready_eq OZ03Ext.lower (by
    intro b hb
    interval_cases b
    · exact OZ03Rows0.upper
    · exact OZ03Rows1.upper
    · exact OZ03Rows2.upper)
  ext H
  constructor
  · intro h
    have hr := ready_survivor h
    rw [OZ03Ext.ready_eq] at hr
    obtain ⟨b,hb,inImage⟩ := mem_biUnion.mp hr
    obtain ⟨k,hk,rfl⟩ := mem_image.mp inImage
    have z := (mem_filter.mp h).2
    rw [data _ (mem_range.mp hb) _ hk] at z
    exact mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨k,mem_filter.mpr
      ⟨hk,(zero_iff b hb k hk).mp z⟩,rfl⟩⟩
  · intro h
    obtain ⟨b,hb,hr⟩ := mem_biUnion.mp h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hr
    obtain ⟨m,z⟩ := mem_filter.mp hk
    have rd : OZ03Ext.pack b k ∈ OZ03Ext.ready3 := by
      rw [OZ03Ext.ready_eq]
      exact mem_biUnion.mpr ⟨b,hb,mem_image_of_mem _ m⟩
    refine mem_filter.mpr ⟨(mem_filter.mp rd).1,?_⟩
    rw [data _ (mem_range.mp hb) _ m]
    exact (zero_iff b hb k m).mpr z

private theorem exact_four {H : Rows} (h : H ∈ cleared) :
    OU02.quads (M ∪ H) = all4 H := by
  have hr := ready_survivor (show H ∈ survive by rwa [survivors])
  have hc : H ∈ OZ03Ext.combos := OZ03Ext.ready_eq ▸ hr
  exact Subset.antisymm (upper hr hc) (union_subset (old_blocks H) (extra_lower hr hc))

theorem result : verdict := by
  have eq (j : ℕ) : (survive.filter fun H => (OU02.quads (M ∪ H)).card = j) =
      (cleared.filter fun H => (all4 H).card = j) := by
    rw [survivors]
    apply filter_congr
    intro H h
    rw [exact_four h]
  obtain ⟨total,six,nine,cases23,star⟩ := census
  refine ⟨survivors ▸ total,?_,?_,(eq 23).trans cases23,?_⟩
  · exact (congrArg Finset.card (eq 6)).trans six
  · exact (congrArg Finset.card (eq 9)).trans nine
  · exact five_count (exact_four star).subset five_lower

end Z3
