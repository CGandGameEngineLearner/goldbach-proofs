import Conjectures.Collatz.DriftWeightedBoundary.Phase
import Conjectures.Collatz.DriftWeightedBoundary.Entropy

noncomputable section
open Finset CollatzDriftPairs DWB MeasureTheory
namespace DAC

def Good (S : Finset ℕ) : Prop := (∀ x ∈ S, 0 < x) ∧ S.image T = S

def arc (l w a : ℝ) : ℝ := if Int.fract (a-l) < w then 1 else 0

def light (x : ℕ) (a : ℝ) : ℝ := arc (phase (3*x)) (slope x) a

def read (O : Finset ℕ) (a : ℝ) : ℝ := ∑ x ∈ O, light x a

def odds (S : Finset ℕ) : Finset ℕ := S.filter (fun x => x % 2 = 1)

def low (S : Finset ℕ) (m : ℕ) : Finset ℕ := (odds S).filter (fun x => x < 2^m)

def high (S : Finset ℕ) (m : ℕ) : Finset ℕ := (odds S).filter (fun x => 2^m ≤ x)

theorem arc_nonneg (l w a : ℝ) : 0 ≤ arc l w a := by unfold arc; split <;> simp

theorem read_nonneg (O : Finset ℕ) (a : ℝ) : 0 ≤ read O a :=
  sum_nonneg (fun _ _ => arc_nonneg _ _ _)

theorem read_bound (O : Finset ℕ) (a : ℝ) : read O a ≤ (O.card:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ O, (1:ℝ) := by
      refine sum_le_sum fun _ _ => ?_
      unfold light arc
      split <;> simp
    _ = _ := by simp

end DAC
end
