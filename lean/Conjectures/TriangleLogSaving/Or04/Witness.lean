import Conjectures.TriangleLogSaving.Or04.Apply
import Conjectures.TriangleLogSaving.Or04.SweepA
import Conjectures.TriangleLogSaving.Or04.SweepB
import Conjectures.TriangleLogSaving.Or04.SweepC
import Conjectures.TriangleLogSaving.Or04.SweepD
import Conjectures.TriangleLogSaving.Or04.SweepE
import Conjectures.TriangleLogSaving.Or04.SweepF
import Conjectures.TriangleLogSaving.Or04.Exclusion
import Conjectures.TriangleLogSaving.Or04.Coverage

namespace OR04
open Finset Cert
open scoped Classical

private lemma allPairs : Covers := by
  apply covers_of_check exclusion
  intro t y hy
  have b : y < 171 := mem_range.mp hy
  by_cases a : y < 99
  · cases t with
    | false => exact sweepD (Nat.zero_le _) a
    | true => exact sweepA (Nat.zero_le _) a
  by_cases c : y < 140
  · cases t with
    | false => exact sweepE (by omega) c
    | true => exact sweepB (by omega) c
  cases t with
  | false => exact sweepF (by omega) b
  | true => exact sweepC (by omega) b

theorem witness3 : three (B ∪ H true) ∧ gaps4 (H true) ≤ 2 :=
  cover3 allPairs

theorem witness4 : four (B ∪ H false) :=
  cover4 allPairs

end OR04
