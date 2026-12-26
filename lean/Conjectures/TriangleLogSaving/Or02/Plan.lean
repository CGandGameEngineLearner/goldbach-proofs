import Conjectures.TriangleLogSaving.Or02.Test
import Conjectures.TriangleLogSaving.Or02.Row

namespace OR02.Cert
open Finset
open scoped Classical

def heavy : Finset ℕ := (I \ L) ∪ {175,176,177,178,179,181,182,185}
def light : Finset ℕ := {180,183,184}
def r' (i : ℕ) := if i < 175 then r i else cand (i-175)
def edge (x y z u i : ℕ) : Prop := (x ∈ r' i ↔ y ∉ r' i) ∧ (z ∈ r' i ↔ u ∈ r' i)

def Covers : Prop := ∀ x ∈ D, ∀ y ∈ D, x < y → ∀ z ∈ D, ∀ u ∈ D,
  ({x,y} : Finset ℕ) ≠ {z,u} →
    2 ≤ (heavy.filter (edge x y z u)).card ∨
    (1 ≤ (heavy.filter (edge x y z u)).card ∧ 2 ≤ (light.filter (edge x y z u)).card)

end OR02.Cert
