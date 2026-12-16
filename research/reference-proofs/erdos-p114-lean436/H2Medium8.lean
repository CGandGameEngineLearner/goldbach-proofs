import EHP.EightDegreeComparison
import H2LargeAudit

/- Local exact interface for Teng Zhang, upstream f40d41fa0a73b47d19f36574ed06c0fab387b5f1.
   The unrestricted comparison in this file requires only degree >= 8.
   All middle cases 4 through 7 in the noncollision class are still obligations. -/

theorem frozenP114_ge_8 (n : ℕ) (hn : 8 ≤ n) : frozenP114At n := by
  intro _ p hp hd
  exact (EHP.comparison_and_equality_of_degree_ge_8 n hn p hp hd).1

open Polynomial
namespace P114Bridge

def NonCollisionBelow8 : Prop :=
  ∀ (n : ℕ) (_hlo : 4 ≤ n) (_hhi : n ≤ 7) (q : ℂ[X]), q.Monic → q.natDegree = n →
    CircleCritical q → ¬ CommonCritical q → length q ≤ length ((X : ℂ[X]) ^ n - 1)

theorem remainingBelow8 (h : NonCollisionBelow8) : frozenP114 := by
  apply remainingMiddle
  intro n hn _ q hq hd circle distinct
  by_cases hi : 8 ≤ n
  · exact (EHP.comparison_and_equality_of_degree_ge_8 n hi q hq hd).1
  · exact h n hn (by omega) q hq hd circle distinct

end P114Bridge

theorem frozenP114_iff_below_8 : frozenP114 ↔ P114Bridge.NonCollisionBelow8 := by
  refine ⟨?_, P114Bridge.remainingBelow8⟩
  intro h n hn _ q hq hd _ _
  exact h n (by omega) q hq hd

#print axioms EHP.comparison_and_equality_of_degree_ge_8
#print axioms frozenP114_ge_8
#print axioms P114Bridge.remainingBelow8
#print axioms frozenP114_iff_below_8
