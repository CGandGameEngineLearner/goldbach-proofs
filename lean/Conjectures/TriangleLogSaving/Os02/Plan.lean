import Conjectures.TriangleLogSaving.Os02.Test

namespace OS02.Cert
open Finset
open scoped Classical

def heavy (n : ℕ) : Finset ℕ := (I \ L) ∪ (ix n).image (fun i => 175+i)
def r' (i : ℕ) := if i < 175 then r i else cand (i-175)
def edge (x y z u i : ℕ) : Prop :=
  (x ∈ r' i ↔ y ∉ r' i) ∧ (z ∈ r' i ↔ u ∈ r' i)

def Covers : Prop := ∀ n ∈ budgets, ∀ x ∈ D, ∀ y ∈ D, x < y → ∀ z ∈ D, ∀ u ∈ D,
  ({x,y} : Finset ℕ) ≠ {z,u} → 2 ≤ ((heavy n).filter (edge x y z u)).card

end OS02.Cert
