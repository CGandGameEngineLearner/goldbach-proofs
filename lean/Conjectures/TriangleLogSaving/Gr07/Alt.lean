import Mathlib

-- Adapted from our GB04 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

-- Finite alternating translates of a two-point factor.
def shift (s b : ℤ) (a j : ℕ) := s + 2*b*((j:ℤ)-a)
def sumInd (P : Finset ℤ) (z : ℤ) : ℝ := if z ∈ P then 1 else 0

private lemma alt (n : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range (n+1), (-1:ℝ)^j * (g j + g (j+1))) =
    g 0 + (-1:ℝ)^n * g (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

theorem openArm (P : Finset ℤ) (f : ℤ → ℝ) (s b : ℤ)
    (h : ∀ x, sumInd P x = f (x+s+b) + f (x+s-b)) (a : ℕ) (z : ℤ) :
    f (z+(2*(a:ℤ)+1)*b)+f (z-(2*(a:ℤ)+1)*b) =
    ∑ j ∈ range (2*a+1), (-1:ℝ)^j*sumInd P (z-shift s b a j) := by
  let g (j : ℕ) := f (z-shift s b a j+s+b)
  have e (j : ℕ) : sumInd P (z-shift s b a j) = g j + g (j+1) := by
    rw [h]
    unfold g shift
    push_cast
    ring_nf
  simp_rw [e]
  rw [alt, pow_mul]
  norm_num
  unfold g shift
  push_cast
  ring_nf

end OrbitH
