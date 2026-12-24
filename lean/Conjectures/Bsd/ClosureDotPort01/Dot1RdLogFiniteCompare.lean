import Conjectures.Goldbach.BsdClosurePlaceCofiniteUnram
import Conjectures.Goldbach.BsdClosurePlaceRdLogSum
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Hartley
/- SPDX-License-Identifier: Apache-2.0
Adaptation of OAI/NumberTheory/ShaFiniteness/Pad/Global.lean
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (blob bf33273434b2ca949699b6165541fa2bedbf1d0c).
The input comparison is directly on normalized finite-prime log differents. -/
namespace DOT1.RdLogFiniteCompare
open NumberField Module Filter
open OAI.NumberTheory.RankCircuits
open scoped BigOperators
theorem rd_compare {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L]
    (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, diffLog L p ≤ diffLog K p + c p)
    (hout : ∀ p ∉ S, diffLog L p ≤ diffLog K p) :
    rdLog L ≤ rdLog K + ∑ p ∈ S, c p := by
  classical
  have hco : ∀ᶠ p in cofinite, Unram K p ∧ Unram L p :=
    (Conjectures.Goldbach.BsdClosurePlaceCofiniteUnram K).and
      (Conjectures.Goldbach.BsdClosurePlaceCofiniteUnram L)
  have hfin := Filter.eventually_cofinite.mp hco
  let R := hfin.toFinset
  have hR (p : Nat.Primes) (hp : p ∉ R ∪ S) : Unram K p ∧ Unram L p := by
    by_contra hn
    have hs : p ∈ R := by simpa [R] using hn
    exact hp (Finset.mem_union_left S hs)
  have hKsum : rdLog K = ∑ p ∈ R ∪ S, diffLog K p :=
    Conjectures.Goldbach.BsdClosurePlaceRdLogSum K _ (fun p hp => (hR p hp).1)
  have hLsum : rdLog L = ∑ p ∈ R ∪ S, diffLog L p :=
    Conjectures.Goldbach.BsdClosurePlaceRdLogSum L _ (fun p hp => (hR p hp).2)
  have herr : ∑ p ∈ R ∪ S, (if p ∈ S then c p else 0) = ∑ p ∈ S, c p := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
  rw [hLsum, hKsum, ← herr, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _ => ?_)
  by_cases hpS : p ∈ S
  · simpa [hpS] using hin p hpS
  · simpa [hpS] using hout p hpS
end DOT1.RdLogFiniteCompare
