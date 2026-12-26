import Mathlib

noncomputable section
open Finset
namespace DWB

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1) / 2

def X (n x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n

def W (n x : ℕ) : Finset ℕ := (range n).filter (fun i => X i x % 2 = 1)

def boundary (S : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x)

def shell (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter (fun x => x % 2 = 1 ∧ 2^j ≤ x ∧ x < 2^(j+1))

def exception (j : ℕ) : Finset ℕ :=
  (range (2^(j+1))).filter (fun x => 2^j ≤ X (j+1) x)

theorem boundary_nonneg (S : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ boundary S f :=
  sum_nonneg (fun _ _ => le_max_left _ _)

end DWB
end
