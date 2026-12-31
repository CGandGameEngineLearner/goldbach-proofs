import Mathlib

open Finset
namespace PathB

def route (s : ℕ) (E : Finset ℕ) (i a b : ℕ → ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ j < s, g j ∈ E ∧ i (g j) = j) ∧
  ∀ j : ℕ, j+1 < s → b (g j) = a (g (j+1))

def score (E : Finset ℕ) (i : ℕ → ℕ) : ℝ := ((E.filter fun e => i e = 0).card : ℝ)

def diff (E : Finset ℕ) (i a b : ℕ → ℕ) (j v : ℕ) : ℝ :=
  ((E.filter fun e => i e = j ∧ a e = v).card : ℝ) -
  ((E.filter fun e => i e+1 = j ∧ b e = v).card : ℝ)

def loss (s : ℕ) (E V : Finset ℕ) (i a b : ℕ → ℕ) : ℝ :=
  ∑ j ∈ Ico 1 s, ∑ v ∈ V, |diff E i a b j v|

end PathB
