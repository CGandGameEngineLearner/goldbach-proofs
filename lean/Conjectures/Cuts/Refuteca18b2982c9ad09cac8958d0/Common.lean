import Mathlib

namespace TS

def w (i j : Fin 2) : ℤ := if i = j then 1 else 0

def d : Fin 2 → ℤ := ![1,-1]

def D : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) := {(d,d),(-d,-d)}

def h : Fin 2 → ℤ := ![1,0]

abbrev M (R : Type) := Matrix (Fin 2) (Fin 2) R

end TS
