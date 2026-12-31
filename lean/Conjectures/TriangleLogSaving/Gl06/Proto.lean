import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology


abbrev V := Fin 12 → ℤ
abbrev K := Fin 10 × Fin 11

def H (v : V) := v 0
def S (v : V) := v 1
def D (v : V) (i : Fin 4) := v ⟨i.val+2, by omega⟩
def X (v : V) (j : Fin 6) := v ⟨j.val+6, by omega⟩
def diff (v : V) (i : Fin 4) :=
  ![D v 0+D v 1, D v 0+D v 2, D v 1+D v 2, 2*D v 3] i
def groupOf (j : Fin 10) : Fin 6 := ![0,1,2,2,3,3,4,4,5,5] j
def extra (v : V) (j : Fin 10) : ℤ :=
  ![0,0,0,diff v 0,0,diff v 1,0,diff v 2,0,diff v 3] j
def row (v : V) (j : Fin 10) : ℤ := X v (groupOf j) + extra v j
def tag (v : V) (j : Fin 11) : ℤ :=
  ![S v,-S v,0,D v 0,D v 1,D v 2,D v 3,-D v 0,-D v 1,-D v 2,-D v 3] j
def test (k : K) (v : V) := if k.2 = 2 then H v - row v k.1 else row v k.1 + tag v k.2
def sharp (k : K) : Prop := k.2.val < 3 ∨ (k.1 = 0 ∧ k.2.val < 10)
def chosen := univ.filter sharp

end SpanG
