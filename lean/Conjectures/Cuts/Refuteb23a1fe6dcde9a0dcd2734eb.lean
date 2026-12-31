import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.PairConclusion

/- Sources for the bipartite argument
Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
See the individual files for adaptations under Apache-2.0.
Basic uses the same plane isometry as P89.Geometry and takes the minimum over
disjoint pairs. Counts of lengths use only edges between the two sets.
-/

theorem Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let m (n : ℕ) := sInf {k : ℕ | ∃ A B : Finset Plane, A.card = n ∧ B.card = n ∧ Disjoint A B ∧
  ((A.product B).image (fun p => dist p.1 p.2)).card = k};
(fun n : ℕ => (m n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log n))
)) := by
  exact Erdos89.refute_661
