import Conjectures.TriangleLogSaving.Ov03.DetA
import Conjectures.TriangleLogSaving.Ov03.DetB
import Conjectures.TriangleLogSaving.Ov03.DetC
import Conjectures.TriangleLogSaving.Ov03.DetD
import Conjectures.TriangleLogSaving.Ov03.Shared

namespace OV03
open PairErasure Finset OV01

private theorem all_clear (b : ℕ) (hb : b ∈ range 42) : clears b := by
  rw [mem_range] at hb
  interval_cases b
  · exact initial
  · exact nonzero1
  · exact nonzero2
  · exact nonzero3
  · exact nonzero4
  · exact nonzero5
  · exact nonzero6
  · exact nonzero7
  · exact nonzero8
  · exact nonzero9
  · exact nonzero10
  · exact nonzero11
  · exact nonzero12
  · exact nonzero13
  · exact nonzero14
  · exact nonzero15
  · exact nonzero16
  · exact nonzero17
  · exact nonzero18
  · exact nonzero19
  · exact nonzero20
  · exact nonzero21
  · exact nonzero22
  · exact nonzero23
  · exact nonzero24
  · exact nonzero25
  · exact nonzero26
  · exact nonzero27
  · exact nonzero28
  · exact nonzero29
  · exact nonzero30
  · exact nonzero31
  · exact nonzero32
  · exact nonzero33
  · exact nonzero34
  · exact nonzero35
  · exact nonzero36
  · exact nonzero37
  · exact nonzero38
  · exact nonzero39
  · exact nonzero40
  · exact nonzero41

theorem detected : ∀ C ∈ OU02.fixes, ∀ t ∈ rest, minor C t.1 t.2.1 t.2.2 ≠ 0 := by
  intro C hc t ht
  rw [fix_eq] at hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  have hm := mem_t.mp (List.mem_filter.mp ht).1
  have hi := mem3.mp (show (t.1,t.2.1,t.2.2) ∈ triplets from hm)
  have h := all_clear b hb t ht
  unfold det at h
  rw [response_eq b hi.1, response_eq b hi.2.1, response_eq b hi.2.2.1] at h
  exact h

end OV03
