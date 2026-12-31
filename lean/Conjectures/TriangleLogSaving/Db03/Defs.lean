import Mathlib

open Finset
namespace Dble

def fee (p : ℕ) [NeZero p] (x : ZMod p) := min x.val (p-x.val)
def total (p : ℕ) [NeZero p] (C : Finset ℕ) (l r : ℕ → ℕ) (c : ℕ → ZMod p) :=
  ∑ x ∈ C, fee p (c (l x) + c (r x))
def conserv (C : Finset ℕ) (l r : ℕ → ℕ) (w : ℕ → ℝ) :=
  ∀ h : ℕ → ℝ, ∑ x ∈ C, w x * (h (l x) + h (r x)) = (∑ x ∈ C, w x) * (2 * h 0)
def reads (D : ℕ) (R : Finset ℕ) (w : ℕ → ℝ) :=
  ∀ d ∈ Icc 1 D, ∑ x ∈ R.filter (fun x => d ∣ x), w x = 0

def okHalf (x : ℝ) := x ∈ ({0,1/2,1} : Set ℝ)

end Dble
