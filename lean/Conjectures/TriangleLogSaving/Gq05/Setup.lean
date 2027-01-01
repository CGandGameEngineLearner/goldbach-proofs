import Conjectures.TriangleLogSaving.Gq05.Proto
import Conjectures.TriangleLogSaving.Gq05.BCut

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace VertexQ

open scoped Topology

open Crown
def okRow (N : ℕ) (v : V) (x : ℤ) (i : Fin 7) : Prop :=
  (∀ a ∈ gs v i, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+a) ∧
  (∀ a ∈ fs v i, (x+a).natAbs.Prime ∧ N ≤ (x+a).natAbs)
def okT (N : ℕ) (v : V) (x : ℤ) (i : Fin 7) : Prop :=
  (∀ a ∈ gs v i, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+a) ∧
  (∀ a ∈ fs v i, (x+a).natAbs.Prime)

end VertexQ
