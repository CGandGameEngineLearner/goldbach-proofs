import Conjectures.EdgePublic.TothMarkedLongGaps.Encoded
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorEstimate

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

lemma card_shift {α : Type} {s t : Fintype α} {n : ℕ}
    (h : @Fintype.card α s = n) : @Fintype.card α t = n := by
  rw [Subsingleton.elim t s]
  exact h

def manyAvg {ι : Type} [Fintype ι] {m : ℕ}
    (F : ∀ c : ι → Fin (m+1), BOrd c → Perm (Fin (N c)) → ℝ) :=
  (1 / ((m+Fintype.card ι).factorial:ℝ)) *
    (∑ c : ι → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Perm (Fin (N c)), F c o ρ)

lemma sum_shift {α : Type} {s t : Fintype α} {f g : α → ℝ}
    (h : ∀ x, f x = g x) :
    (∑ x ∈ @Finset.univ α s, f x) = ∑ x ∈ @Finset.univ α t, g x := by
  rw [Subsingleton.elim t s]
  exact sum_congr rfl fun x _ => h x

lemma many_special {start : Fin m → Fin k}
    (F : ∀ c : U start → Fin (m+1), BOrd c → Perm (Fin (N c)) → ℝ) :
    (1 / ((m+Fintype.card (U start)).factorial:ℝ)) *
      (∑ c : U start → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Perm (Fin (N c)), F c o ρ) =
    manyAvg F := by
  unfold manyAvg
  apply congrArg ((1 / ((m+Fintype.card (U start)).factorial:ℝ)) * ·)
  apply sum_shift
  intro c
  apply sum_shift
  intro o
  rfl

end
end Mark783
