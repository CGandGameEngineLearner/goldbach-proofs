import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LP01
open Finset

def N : ℕ := 82990547640
def k : ℕ := 3^20
def D : ℕ := 9218586
def entry (j i : ℕ) : ℕ := N/4 + 1 + 2*(j+k*i)
def col (j : ℕ) := (Finset.range 3).image (entry j)
def admissible (x : ℕ) : Prop :=
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x

open scoped Classical in
noncomputable def A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
def rows (S : Finset ℕ) := S.biUnion col
def same (S T : Finset ℕ) : Prop := ∀ d ∈ Finset.Icc 1 D,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
def G (S : Finset ℕ) := ((rows S).filter Nat.Prime).card

def C (S : Finset ℕ) (h : ℕ) := (S.filter fun j => (j+h) % k ∈ S).card
def I := Finset.Icc 1 (k/2)
noncomputable def b (S : Finset ℕ) (h : ℕ) := (C S h + C (A \ S) h) % 2
def p (S U : Finset ℕ) := (S ∩ U).card % 2
def ok (F : Finset (Finset ℕ)) (U : Finset ℕ) :=
  ∀ S ∈ F, ∀ T ∈ F, same S T → (∀ h ∈ U, b S h = b T h) → G S = G T

lemma in_range {j : ℕ} (hj : j ∈ A) : j < k :=
  mem_range.mp (mem_filter.mp hj).1

lemma col_pair (S : Finset ℕ) (hs : S ⊆ A) : (↑S : Set ℕ).PairwiseDisjoint col := by
  intro i hi j hj hn
  apply disjoint_left.mpr
  intro x hix hjx
  obtain ⟨a, -, ha⟩ := mem_image.mp hix
  obtain ⟨b, -, hb⟩ := mem_image.mp hjx
  have h : i+k*a = j+k*b := by unfold entry at ha hb; omega
  apply hn
  simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (in_range (hs hi)),
    Nat.mod_eq_of_lt (in_range (hs hj))] using congrArg (· % k) h

end LP01
