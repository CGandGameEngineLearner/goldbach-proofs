import Conjectures.TriangleLogSaving.Ot01.Apply
import Conjectures.TriangleLogSaving.Ot01.SweepA
import Conjectures.TriangleLogSaving.Ot01.SweepB
import Conjectures.TriangleLogSaving.Ot01.SweepC
import Conjectures.TriangleLogSaving.Ot01.Coverage

namespace OT01
open Finset Cert

private lemma allPairs : Covers := by
  apply covers_of_check
  intro y hy
  have b : y < 171 := mem_range.mp hy
  by_cases a : y < 99
  · exact sweepA (Nat.zero_le _) a
  by_cases c : y < 140
  · exact sweepB (by omega) c
  exact sweepC (by omega) b

theorem separated {n : ℕ} (h : n ∈ budgets) : sep (B ∪ H n) :=
  separate_of allPairs h

end OT01
