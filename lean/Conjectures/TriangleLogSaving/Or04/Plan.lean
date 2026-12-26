import Conjectures.TriangleLogSaving.Or04.Test
import Conjectures.TriangleLogSaving.Or04.Row

namespace OR04.Cert
open Finset
open scoped Classical

def heavy (t : Bool) : Finset ℕ := (I \ L) ∪ (ix t).image (fun i => 175+i)
def r' (i : ℕ) := if i < 175 then r i else cand (i-175)
def edge (x y z u i : ℕ) : Prop := (x ∈ r' i ↔ y ∉ r' i) ∧ (z ∈ r' i ↔ u ∈ r' i)

def allowed (t : Bool) (x y z u : ℕ) : Prop :=
  if t then (x,y,min z u,max z u) ∈ holes else z = x ∨ z = y ∨ u = x ∨ u = y

def Covers : Prop := ∀ t : Bool, ∀ x ∈ D, ∀ y ∈ D, x < y → ∀ z ∈ D, ∀ u ∈ D,
  ({x,y} : Finset ℕ) ≠ {z,u} → ¬allowed t x y z u →
  2 ≤ ((heavy t).filter (edge x y z u)).card

end OR04.Cert
