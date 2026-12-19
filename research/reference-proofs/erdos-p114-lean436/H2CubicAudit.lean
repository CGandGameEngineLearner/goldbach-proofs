import EHP.CubicComparison
import H1Audit

/- Local interface only. Upstream length theorem: Teng Zhang, f40d41fa,
   EHP.CubicComparison:61. Credit and task-specific permission are retained.
   A proof at n=3 and a conditional reduction are NOT a proof of all n. -/

def frozenP114At (n : ℕ) : Prop :=
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1)

theorem frozenP114_decomposition : frozenP114 ↔ ∀ n : ℕ, frozenP114At n := Iff.rfl

theorem frozenP114_cubic : frozenP114At 3 := by
  intro _ p hp hd
  exact EHP.cubic_length_comparison p hp hd

open Polynomial
namespace P114Bridge

def NonCollisionFromFour : Prop :=
  ∀ (n : ℕ) (_hn : 4 ≤ n) (q : ℂ[X]), q.Monic → q.natDegree = n →
    CircleCritical q → ¬ CommonCritical q → length q ≤ length ((X : ℂ[X]) ^ n - 1)

theorem remainingFromFour (h : NonCollisionFromFour) : frozenP114 := by
  apply remainingExact
  intro n hn q hq hd circle distinct
  by_cases e : n = 3
  · rw [e]
    exact EHP.cubic_length_comparison q hq (hd.trans e)
  · exact h n (by omega) q hq hd circle distinct

end P114Bridge

#print axioms EHP.cubic_length_comparison
#print axioms frozenP114_decomposition
#print axioms frozenP114_cubic
#print axioms P114Bridge.remainingFromFour
