import Conjectures.TriangleLogSaving.Ol02.Outer

namespace Four
structure Tests (p : Fan) : Prop where
  first : checkFan p = true
  further : Enough trios p
  spoke : spokeTest fan1 p = true

def Tested (l : List Fan) := ∀ p ∈ l, Tests p
def Spokes (l : List Fan) := ∀ p ∈ l, spokeTest fan1 p = true

lemma cases_ok {l : List Fan} (a : l.all checkFan = true)
    (b : noFourth trios (foldedList l) = true) (c : Spokes l) : Tested l := by
  intro p hp
  exact ⟨List.all_eq_true.mp a p hp,blockEnough b p hp,c _ hp⟩

lemma advance {x : Fan} {l : List Fan} (h : spokeTest fan1 x = true)
    (w : Spokes l) : Spokes (x::l) := by
  intro p hp
  rcases List.mem_cons.mp hp with a | b
  · rw [a];exact h
  exact w _ b
lemma doneTests : Spokes [] := by simp [Spokes]
lemma connect {l m : List Fan} (a : Tested l) (b : Tested m) : Tested (l++m) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (a p) (b p)
end Four
