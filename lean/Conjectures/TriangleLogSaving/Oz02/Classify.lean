import Conjectures.TriangleLogSaving.Oz02.Good21
import Conjectures.TriangleLogSaving.Oz02.Good47
import Conjectures.TriangleLogSaving.Oz02.Good59
import Conjectures.TriangleLogSaving.Oz02.Good62
import Conjectures.TriangleLogSaving.Oz02.Good35
import Conjectures.TriangleLogSaving.Oz02.Good41
import Conjectures.TriangleLogSaving.Oz02.Good14
import Conjectures.TriangleLogSaving.Oz02.Good26
import Conjectures.TriangleLogSaving.Oz02.Good42
import Conjectures.TriangleLogSaving.Oz02.Good50
import Conjectures.TriangleLogSaving.Oz02.Good44
import Conjectures.TriangleLogSaving.Oz02.Bad0
import Conjectures.TriangleLogSaving.Oz02.Bad1
import Conjectures.TriangleLogSaving.Oz02.Bad2
import Conjectures.TriangleLogSaving.Oz02.Patterns

namespace OZFinite
open Finset

theorem good5 (h : Full) : Valid false 5 :=
  erase_one 5 185 (good21 h) (by decide +kernel)

theorem good17 (h : Full) : Valid false 17 :=
  erase_one 17 183 (good21 h) (by decide +kernel)

theorem good20 (h : Full) : Valid false 20 :=
  erase_one 20 181 (good21 h) (by decide +kernel)

theorem loI_proof (h : Full) : ∀ m ∈ loI, Valid false m := by
  intro m hm
  simp only [loI,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good5 h
  · exact good17 h
  · exact good20 h
  · exact good35 h
  · exact good41 h
  · exact good14 h
  · exact good26 h
  · exact good42 h
  · exact good50 h
  · exact good44 h

theorem loS_proof (h : Full) : ∀ m ∈ loS, Valid true m := by
  intro m hm
  simp only [loS,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact good21 h
  · exact good47 h
  · exact good59 h
  · exact good62 h

theorem hiI_proof : ∀ m ∈ hiI, ¬ Valid false m := by
  intro m hm
  simp only [hiI,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bad33
  · exact bad18
  · exact bad12
  · exact bad11
  · exact bad38
  · exact bad56

theorem hiS_proof : ∀ m ∈ hiS, ¬ Valid true m := by
  intro m hm
  simp only [hiS,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bad15
  · exact bad39
  · exact bad27
  · exact bad43
  · exact bad51
  · exact bad45
  · exact bad57
  · exact bad30
  · exact bad46
  · exact bad54
  · exact bad58
  · exact bad60

theorem classified (h : Full) (m : ℕ) (hm : m < 64) :
    (Valid false m ↔ ShapeI (additions m)) ∧ (Valid true m ↔ ShapeS (additions m)) := by
  have hc := coverage ⟨m,hm⟩
  exact ⟨final_step hc.1 (loI_proof h) hiI_proof, final_step hc.2 (loS_proof h) hiS_proof⟩

end OZFinite
