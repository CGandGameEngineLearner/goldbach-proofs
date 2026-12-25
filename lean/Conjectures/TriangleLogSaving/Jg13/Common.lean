import Conjectures.TriangleLogSaving.Jg13.Data
import Conjectures.TriangleLogSaving.Jg13.Incidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset
def parents : Finset ℕ := Finset.range nP
def clash (e : ℕ) (S A : Finset ℕ) : Prop :=
  ∃ i ∈ I, i ≠ e ∧ ∃ j ∈ I, j ≠ e ∧ (r i ∩ A).card = 1 ∧ (r j ∩ A).card = 1 ∧
    Disjoint (r i ∩ S) (r j ∩ S)
def fits (x : ℕ) (U V : Finset ℕ) : Prop :=
  (Disjoint U V → x ∈ U ∪ V) ∧ (U ⊆ V → x ∉ V ∨ x ∈ U)
def pairOK : Prop := ∀ e : ℕ, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ T : Finset ℕ, T ⊆ D →
  (∀ z ∈ T, ∀ i ∈ I, i ≠ e → (r i ∩ {x,y}).card = 1 → ∀ j ∈ I, j ≠ e → (r j ∩ {x,y}).card = 1 →
    fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)) → T ⊆ ({x,y} : Finset ℕ)
def sweepOK : Prop := ∀ p ∈ parents, ∀ q ∈ parents, ∀ A : Finset ℕ,
  A ⊆ r p ∪ r q → 1 < A.card → ∀ e : ℕ,
  (∀ x ∈ A, ∀ i ∈ I, i ≠ e → r i ∩ (r p ∪ r q) ≠ {x}) → clash e (r p ∪ r q) A
def Good (w : ℕ → ℝ) := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
end JG13K
