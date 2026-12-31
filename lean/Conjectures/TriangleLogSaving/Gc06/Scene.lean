import Conjectures.TriangleLogSaving.Gc06.Local

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

abbrev Job (k : ℕ) := Fin k ⊕ Fin 3

structure V (k : ℕ) where
  s : Ix k → ℤ
  S : ℤ
  H : ℤ
  U : Finset ℤ
  A : Finset ℤ
  a : ℤ
  t : Job k → ℤ

variable {k : ℕ}

def offs (s : Ix k → ℤ) : Job k → Finset ℤ := Sum.elim (nbs s) (clasp s)
def extra (s : Ix k → ℤ) := insert 0 (univ.biUnion (offs s))
def ports (s : Ix k → ℤ) (S : ℤ) :=
  ((seed s).image fun b => b+S) ∪ ((seed s).image fun b => b-S)
def rest (s : Ix k → ℤ) (S : ℤ) := allF s ∪ ports s S
def keys (s : Ix k → ℤ) (S : ℤ) :=
  (extra s).biUnion fun j => (insert 0 (seed s ∪ rest s S)).image fun d => j+d

def V.plain (v : V k) := v.U ∪ v.A
def V.origins (v : V k) := insert v.a (v.plain ∪ univ.image v.t)
def V.aux (v : V k) :=
  univ.biUnion fun i => (offs v.s i).image fun j => v.t i + j
def V.C (v : V k) := v.plain ∪ v.aux
def V.L (v : V k) := insert v.a v.C
def V.R (v : V k) := univ.image fun j => v.t (Sum.inl j)
def V.Z (v : V k) := v.L ∪ v.R
def V.X (v : V k) := ((v.Z.biUnion fun x => (seed v.s).image (x+·)).filter
    fun y => mark (seed v.s) v.L v.R y = 1)
def V.col (v : V k) (i : Fin 4) := hot v.s i v.L v.R
def V.n (v : V k) := (v.H + v.S).toNat

structure Dry (v : V k) : Prop where
  hs : UnitS v.s
  big : 0 < v.S
  tiny : ∀ z ∈ extra v.s ∪ (seed v.s ∪ allF v.s), 10*|z| ≤ v.S
  inj : Function.Injective v.t
  no : v.a ∉ v.plain
  far : v.a ∉ univ.image v.t
  out : Disjoint v.plain (univ.image v.t)
  sep : ∀ x ∈ v.origins, ∀ d ∈ keys v.s v.S, ∀ y ∈ v.origins, ∀ b ∈ keys v.s v.S,
    x+d = y+b → x=y

end TileC
