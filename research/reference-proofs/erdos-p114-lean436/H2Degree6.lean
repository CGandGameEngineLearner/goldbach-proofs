import EHP.SixDegreeComparison
import H2Degree5

/- Private strict adapter. Teng Zhang f40d41fa. Degree 6 unconditional; exact frozen residual degree 7 noncollision. -/
open Polynomial

theorem frozenP114_degree6 : frozenP114At 6 := by
  intro _ p hp hd
  exact (EHP.sextic_comparison_and_equality p hp hd).1

namespace P114Bridge

def NonCollisionAfter6 : Prop :=
  ∀ (q : ℂ[X]), q.Monic → q.natDegree = 7 → CircleCritical q → ¬ CommonCritical q →
    length q ≤ length ((X : ℂ[X]) ^ 7 - 1)

theorem remainingAfter6 (h : NonCollisionAfter6) : frozenP114 := by
  apply remainingAfter5
  intro n hn hle q hq hd hc hdif
  by_cases he : n = 6
  · rw [he]
    exact (EHP.sextic_comparison_and_equality q hq (hd.trans he)).1
  · have he' : n = 7 := by omega
    rw [he']
    exact h q hq (hd.trans he') hc hdif

end P114Bridge

theorem frozenP114_iff_after6 : frozenP114 ↔ P114Bridge.NonCollisionAfter6 := by
  refine ⟨?_, P114Bridge.remainingAfter6⟩
  intro h q hq hd _ _
  exact h 7 (by omega) q hq hd

#print axioms EHP.sextic_comparison_and_equality
#print axioms frozenP114_degree6
#print axioms P114Bridge.remainingAfter6
#print axioms frozenP114_iff_after6
