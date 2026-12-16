import EHP.QuarticComparison
import H2Medium8

/- Private strict adapter. Teng Zhang f40d41fa. Degree 4 unconditional; exact frozen residual 5..7 noncollision. -/

open Polynomial

theorem frozenP114_degree4 : frozenP114At 4 := by
  intro _ p hp hd
  exact EHP.quartic_length_comparison p hp hd

namespace P114Bridge

def NonCollisionAfter4 : Prop :=
  ∀ (n : ℕ) (_hlo : 5 ≤ n) (_hhi : n ≤ 7) (q : ℂ[X]), q.Monic → q.natDegree = n →
    CircleCritical q → ¬ CommonCritical q → length q ≤ length ((X : ℂ[X]) ^ n - 1)

theorem remainingAfter4 (h : NonCollisionAfter4) : frozenP114 := by
  apply remainingBelow8
  intro n hn hn' q hq hd hc hdif
  by_cases he : n = 4
  · rw [he]
    exact EHP.quartic_length_comparison q hq (hd.trans he)
  · exact h n (by omega) hn' q hq hd hc hdif

end P114Bridge

theorem frozenP114_iff_after4 : frozenP114 ↔ P114Bridge.NonCollisionAfter4 := by
  refine ⟨?_, P114Bridge.remainingAfter4⟩
  intro h n hn _ q hq hd _ _
  exact h n (by omega) q hq hd

#print axioms EHP.quartic_length_comparison
#print axioms frozenP114_degree4
#print axioms P114Bridge.remainingAfter4
#print axioms frozenP114_iff_after4
