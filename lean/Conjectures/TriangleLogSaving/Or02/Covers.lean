import Conjectures.TriangleLogSaving.Or02.Apply
import Conjectures.TriangleLogSaving.Or02.SweepA
import Conjectures.TriangleLogSaving.Or02.SweepB
import Conjectures.TriangleLogSaving.Or02.SweepC
import Conjectures.TriangleLogSaving.Or02.Coverage

namespace OR02
open Finset Cert
open scoped Classical

private lemma allPairs : Covers := by
  apply covers_of_check
  intro y hy
  have b : y < 171 := mem_range.mp hy
  by_cases a : y < 99
  · exact sweepA (Nat.zero_le _) a
  by_cases c : y < 140
  · exact sweepB (by omega) c
  exact sweepC (by omega) b

theorem covers : ∀ t : Trial, t ∈ tests →
    2 * (2 - count B t) ≤ (supplements.filter fun i => decide (hit (cand i) t)).length :=
  cover_of allPairs

end OR02
