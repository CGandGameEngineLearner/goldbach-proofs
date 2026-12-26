import Conjectures.TriangleLogSaving.Of03.Total

namespace OM01
open Finset OA07Frame OF02Frame OF05 OF04 OF03

def a : Edge := (88,92)
def b : Edge := (139,141)
def c : Edge := (141,142)
def d : Edge := (141,151)

def dropped (x y : Edge) := x != y && test true (apart x y) x y &&
  (x == a || y == a || !(test false (apart x y) x y))

def partnersLost (x : Edge) := (candidates true).filter (dropped x)

def pass (s : Bool) (u v : (ℕ × ℕ) × (ℕ × ℕ)) :=
  if s then compatible u.1 v.1 else compatible u.2 v.2

def fastList (x : Edge) : List Edge :=
  let f := fun t z => preProfBoth (rb 105) t z (patterns.map prePat)
  let pos := f true x
  let nn := f false x
  (candidates true).filter fun y =>
    x != y && pass (apart x y) pos (f true y) &&
      (x == a || y == a || !(pass (apart x y) nn (f false y)))

lemma fastList_eq (x : Edge) : fastList x = partnersLost x := by
  unfold fastList partnersLost
  apply List.filter_congr
  intro y _
  simp only [preProfBoth_eq, dropped, test, pass, profile]
  cases apart x y <;> rfl

end OM01
