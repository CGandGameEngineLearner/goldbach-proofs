import Conjectures.TriangleLogSaving.Oo02.Numbers
import Conjectures.TriangleLogSaving.Oo02.Examples
import Conjectures.TriangleLogSaving.Oo02.Cover

namespace OO02
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

set_option maxRecDepth 8192 in
theorem result (t : Bool) :
    (maximal t).card = (if t then 49 else 54) ∧
    (∀ H ∈ maximal t, H.card ≤ 1072) ∧
    ((maximal t).filter fun H => H.card = 1072).card = (if t then 1 else 3) := by
  obtain ⟨hb,ha,hm⟩ := numbers t
  have hinj : Set.InjOn (block t) (↑(range (size t)) : Set ℕ) := by
    intro i hi j hj he
    by_contra h
    exact ha i (mem_range.mp hi) j (mem_range.mp hj) h (le_of_eq he)
  rw [maximal_eq t (block t) (size t) (fun i hi => (hb i hi).1)
    (fun i _ => block_sub t i) (bad_all t) ha (cover t)]
  refine ⟨?_,?_,?_⟩
  · rw [card_image_iff.mpr hinj,card_range]
    rfl
  · intro H h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hb i (mem_range.mp hi)).2
  · rw [filter_image,card_image_iff.mpr (hinj.mono (filter_subset _ _))]
    exact hm

end
end OO02
