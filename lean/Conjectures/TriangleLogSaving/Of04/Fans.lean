import Conjectures.TriangleLogSaving.Of04.Masks

namespace OF04

def edge (x y : ℕ) : Edge := (min x y,max x y)

def neighbours (t : Bool) (x : ℕ) : List ℕ :=
  (List.range 171).filter fun y => allow t (edge x y)

def partners (t : Bool) (x y : ℕ) : List ℕ :=
  (neighbours t x).filter fun z =>
    decide (y < z) && test t false (edge x y) (edge x z)

def fan (t : Bool) (x : ℕ) : List Edge :=
  (neighbours t x).flatMap fun y => (partners t x y).map fun z => (y,z)

def sizes : List ℕ := (List.range 171).map fun x => (fan false x).length

end OF04
