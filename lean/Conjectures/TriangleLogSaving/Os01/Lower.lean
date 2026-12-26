import Conjectures.TriangleLogSaving.Os01.Sheet0
import Conjectures.TriangleLogSaving.Os01.CasesA
import Conjectures.TriangleLogSaving.Os01.CasesB

namespace OS01
open Finset

theorem lower_low {H : Finset (Finset ℕ)} (v : basic H) (f : both H) :
    6 ≤ H.card := by
  apply Scale.case0 v f
  intro C _
  change OL.Law.dot (mark C) 0 = false
  rw [OL.Law.dot,Nat.and_zero]
  decide +kernel

theorem lower_case {H : Finset (Finset ℕ)} (v : basic H) (f : both H) {i : ℕ}
    (hi : i ∈ ({1,3,5,7,9,11,13,15} : Finset ℕ))
    (law : ∀ C ∈ H, OL.Law.dot (mark C) (stripe i) = false) :
    (if i ∈ ({1,5,11,15} : Finset ℕ) then 10 else 9) ≤ H.card := by
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Scale.case1 v f law
  · exact Scale.case3 v f law
  · exact Scale.case5 v f law
  · exact Scale.case7 v f law
  · exact Scale.case9 v f law
  · exact Scale.case11 v f law
  · exact Scale.case13 v f law
  · exact Scale.case15 v f law

end OS01
