import Conjectures.TriangleLogSaving.Nx06.Positive
import Conjectures.TriangleLogSaving.Nx06.Graph

namespace XFour
open Finset
open scoped Classical

noncomputable def delta (a b : ℕ → ℝ) := I.filter fun i => sc a (r i) ≠ sc b (r i)
def duo (a b : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 < a x) ∧ (∀ x ∈ D, 0 < b x) ∧
  (∀ i ∈ I, sc a (r i)^2 = sc b (r i)^2) ∧ ¬ ∀ x ∈ D, a x = b x
def triple (a b c : ℕ → ℝ) := duo a b ∧ duo a c ∧ duo b c
end XFour
