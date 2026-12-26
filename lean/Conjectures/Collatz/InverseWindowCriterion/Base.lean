import Mathlib

namespace InvWin
open Finset
open scoped Classical

def T (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2
def R (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
def B (n x : ℕ) := ((range n).filter (fun i => R i x % 2 = 1))
def K (n x : ℕ) := (B n x).card
def I (n : ℕ) := Ico (2^n) (2^(n+1) : ℕ)
def P (n y : ℕ) := 0 < y ∧ ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ R p y = y
noncomputable def W (n a : ℕ) :=
  ((I n).filter (fun x => a ≤ x ∧ x < a+n ∧ P n (R n x))).card
def Bounded := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → R p x = x → x ≤ M

lemma step (n x : ℕ) : R (n+1) x = T (R n x) := rfl

lemma join (n h x : ℕ) : R (n+h) x = R h (R n x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [← Nat.add_assoc, step, ih, step]

end InvWin
