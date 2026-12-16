import EHP.FiveDegreeComparison
import H2Degree4

/- Private strict adapter. Teng Zhang f40d41fa. Degree 5 unconditional; exact frozen residual 6..7 noncollision. -/

open Polynomial

theorem frozenP114_degree5 : frozenP114At 5 := by
  intro _ p hp hd
  exact (EHP.quintic_comparison_and_equality p hp hd).1

namespace P114Bridge

def NonCollisionAfter5 : Prop :=
  ∀ (n : ℕ) (_hlo : 6 ≤ n) (_hhi : n ≤ 7) (q : ℂ[X]), q.Monic → q.natDegree = n →
    CircleCritical q → ¬ CommonCritical q → length q ≤ length ((X : ℂ[X]) ^ n - 1)

theorem remainingAfter5 (h : NonCollisionAfter5) : frozenP114 := by
  apply remainingAfter4
  intro n hn hn' q hq hd hc hdif
  by_cases he : n = 5
  · rw [he]
    exact (EHP.quintic_comparison_and_equality q hq (hd.trans he)).1
  · exact h n (by omega) hn' q hq hd hc hdif

end P114Bridge

theorem frozenP114_iff_after5 : frozenP114 ↔ P114Bridge.NonCollisionAfter5 := by
  refine ⟨?_, P114Bridge.remainingAfter5⟩
  intro h n hn _ q hq hd _ _
  exact h n (by omega) q hq hd

#print axioms EHP.quintic_comparison_and_equality
#print axioms frozenP114_degree5
#print axioms P114Bridge.remainingAfter5
#print axioms frozenP114_iff_after5
