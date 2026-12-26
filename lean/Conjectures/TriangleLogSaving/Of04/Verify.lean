import Conjectures.TriangleLogSaving.Of04.Checks
namespace OF04
open OF05

private lemma matchIndex {ps : List Pattern} {bs : List Book}
    (hl : bs.length = ps.length) {p : Pattern} (hp : p ∈ ps) :
    ∃ b, (p,b) ∈ ps.zip bs := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have h : i < ps.length := (List.getElem?_eq_some_iff.mp hi).choose
  have hm : i < bs.length := by rw [hl]; exact h
  exact ⟨bs[i],List.mem_iff_getElem?.mpr ⟨i,
    List.getElem?_zip_eq_some.mpr ⟨hi,List.getElem?_eq_getElem hm⟩⟩⟩

lemma getBook (t : Bool) {p : Pattern} (hp : p ∈ patterns) :
    ∃ b, soundBook t p b = true ∧ covers t p b = true := by
  have hl : ∀ u : Bool, (books u).length = patterns.length := by decide +kernel
  obtain ⟨b,hb⟩ := matchIndex (hl t) hp
  refine ⟨b,?_,?_⟩
  · exact List.all_eq_true.mp (checkSound t) (p,b) hb
  · exact List.all_eq_true.mp (checkCovers t) (p,b) hb
end OF04
