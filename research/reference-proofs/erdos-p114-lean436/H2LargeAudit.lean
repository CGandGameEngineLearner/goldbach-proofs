import EHP.LargeDegreeComparison
import H2CubicAudit

/- Local interface only. Upstream length theorem: Teng Zhang, f40d41fa,
   EHP.LargeDegreeComparison:31. Credit and task-specific permission are retained.
   The middle degrees still require proof for the full #114 statement. -/

theorem frozenP114_large (n : ℕ) (hn : 256 ≤ n) : frozenP114At n := by
  intro _ p hp hd
  exact EHP.large_degree_length_comparison n hn p hp hd

open Polynomial
namespace P114Bridge

def NonCollisionMiddle : Prop :=
  ∀ (n : ℕ) (_hlo : 4 ≤ n) (_hhi : n ≤ 255) (q : ℂ[X]), q.Monic → q.natDegree = n →
    CircleCritical q → ¬ CommonCritical q → length q ≤ length ((X : ℂ[X]) ^ n - 1)

theorem remainingMiddle (h : NonCollisionMiddle) : frozenP114 := by
  apply remainingFromFour
  intro n hn q hq hd circle distinct
  by_cases hi : 256 ≤ n
  · exact EHP.large_degree_length_comparison n hi q hq hd
  · exact h n hn (by omega) q hq hd circle distinct

end P114Bridge

theorem frozenP114_iff_middle : frozenP114 ↔ P114Bridge.NonCollisionMiddle := by
  refine ⟨?_, P114Bridge.remainingMiddle⟩
  intro h n hn _ q hq hd _ _
  exact h n (by omega) q hq hd

#print axioms EHP.large_degree_length_comparison
#print axioms frozenP114_large
#print axioms P114Bridge.remainingMiddle
#print axioms frozenP114_iff_middle
