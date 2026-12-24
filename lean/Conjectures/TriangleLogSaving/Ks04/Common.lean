import Conjectures.TriangleLogSaving.Ks04.Data
import Conjectures.TriangleLogSaving.Ks04.Incidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace KAO
open Finset
def J := range 175
def parents : Finset ℕ := Finset.range 28 ∪ L
def clash (e : ℕ) (S A : Finset ℕ) : Prop :=
  ∃ i ∈ J, i ≠ e ∧ ∃ j ∈ J, j ≠ e ∧ (r i ∩ A).card = 1 ∧ (r j ∩ A).card = 1 ∧
    Disjoint (r i ∩ S) (r j ∩ S)
def fits (x : ℕ) (U V : Finset ℕ) : Prop :=
  (Disjoint U V → x ∈ U ∪ V) ∧ (U ⊆ V → x ∉ V ∨ x ∈ U)
def pairOK : Prop := ∀ e : ℕ, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ T : Finset ℕ, T ⊆ D →
  (∀ z ∈ T, ∀ i ∈ J, i ≠ e → (r i ∩ {x,y}).card = 1 → ∀ j ∈ J, j ≠ e → (r j ∩ {x,y}).card = 1 →
    fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)) → T ⊆ ({x,y} : Finset ℕ)
def sweepOK : Prop := ∀ p ∈ parents, ∀ q ∈ parents, ∀ A : Finset ℕ,
  A ⊆ r p ∪ r q → 1 < A.card → ∀ e : ℕ,
  (∀ x ∈ A, ∀ i ∈ J, i ≠ e → r i ∩ (r p ∪ r q) ≠ {x}) → clash e (r p ∪ r q) A
def Good (w : ℕ → ℝ) := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
end KAO
