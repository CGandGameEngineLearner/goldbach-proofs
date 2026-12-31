import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace GV01
open Finset

def n : ℕ := 32000000
def I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def B := I.filter fun x => (n-x).Prime
def R (S : Finset ℕ) (d : ℕ) := (S.filter fun x => x+d ∈ S).card
def cong (S T : Finset ℕ) := ∃ a : ℤ, ∃ s : ℤ,
   (s=1 ∨ s= -1) ∧ (∀ x : ℤ, (∃ y ∈ S, x = a+s*(y:ℤ)) ↔ ∃ z ∈ T, x = (z:ℤ))
def rigid (d : ℕ) := ∀ C : Finset ℕ, C ⊆ I → C.card = B.card →
  (∀ j ∈ Finset.Icc d n, R C j = R B j) → cong B C

theorem mem_I {x : ℕ} : x ∈ I ↔ 8000000 ≤ x ∧ x < 16000000 := by
  rw [I,mem_filter,mem_Icc]
  unfold n
  omega

theorem mem_B {x : ℕ} :
    x ∈ B ↔ (8000000 ≤ x ∧ x < 16000000) ∧ (32000000-x).Prime := by
  rw [B,mem_filter,mem_I]
  rfl

end GV01
