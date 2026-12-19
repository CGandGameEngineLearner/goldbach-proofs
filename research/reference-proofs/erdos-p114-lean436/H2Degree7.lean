import EHP.SevenDegreeComparison
import H2Degree6

/- Private strict adapter. Teng Zhang f40d41fa. Degree 7 and the literal Movan frozen statement, no unresolved degree. -/
open Polynomial

theorem frozenP114_degree7 : frozenP114At 7 := by
  intro _ p hp hd
  exact (EHP.septic_comparison_and_equality p hp hd).1

theorem frozenP114_complete : frozenP114 := by
  apply P114Bridge.remainingAfter6
  intro q hq hd _ _
  exact (EHP.septic_comparison_and_equality q hq hd).1

theorem movan_p114_exact :
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1) :=
  frozenP114_complete

#print axioms EHP.septic_comparison_and_equality
#print axioms frozenP114_degree7
#print axioms frozenP114_complete
#print axioms movan_p114_exact
