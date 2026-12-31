import Mathlib

namespace Mark783
open Equiv
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {m k : ℕ}

abbrev A (c : ι → Fin (m+1)) (j : Fin (m+1)) := {x : ι // c x = j}

def N (c : ι → Fin (m+1)) := Fintype.card (A c (Fin.last m))

def BLen (c : ι → Fin (m+1)) (i : Fin m) := Fintype.card (A c i.castSucc)

abbrev BOrd (c : ι → Fin (m+1)) :=
  ∀ i : Fin m, Fin (BLen c i) ≃ A c i.castSucc

abbrev BData (ι : Type) [Fintype ι] (m : ℕ) :=
  Σ c : ι → Fin (m+1), Perm (Fin m) × BOrd c × Perm (Fin (N c))

def tailEq (c : ι → Fin (m+1)) : Fin (N c) ≃ A c (Fin.last m) :=
  (Fintype.equivFin _).symm

abbrev U (start : Fin m → Fin k) := {x : Fin k // x ∉ Set.range start}

end
end Mark783
