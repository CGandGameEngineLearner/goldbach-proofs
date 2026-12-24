import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KAO
open Finset
def D := Finset.range 171
def I := Finset.range 175
def L : Finset ℕ := {28,29,30,31,33,35,52,75,78}
noncomputable def sc (w : ℕ → ℝ) (u : Finset ℕ) : ℝ :=
  ∑ x ∈ D, if x ∈ u then -w x else w x
def box (c : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ i ∈ D, 0 < w i) ∧ ∀ i ∈ D, ∀ j ∈ D, w i ≤ c * w j
def ok (a : ℕ → Finset ℕ) (c : ℝ) : Prop :=
  ∀ w v : ℕ → ℝ, box c w → box c v → (∀ i ∈ I, sc w (a i) ^ 2 = sc v (a i) ^ 2) →
    ∀ i ∈ D, w i = v i
end KAO

namespace KAO
open Finset
variable (r : ℕ → Finset ℕ)
def fits (x : ℕ) (U V : Finset ℕ) : Prop :=
  (Disjoint U V → x ∈ U ∪ V) ∧ (U ⊆ V → x ∉ V ∨ x ∈ U)
def pairOK : Prop := ∀ e : ℕ, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ T : Finset ℕ, T ⊆ D →
  (∀ z ∈ T, ∀ i ∈ I, i ≠ e → (r i ∩ {x,y}).card = 1 → ∀ j ∈ I, j ≠ e → (r j ∩ {x,y}).card = 1 →
    fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)) → T ⊆ ({x,y} : Finset ℕ)
end KAO
