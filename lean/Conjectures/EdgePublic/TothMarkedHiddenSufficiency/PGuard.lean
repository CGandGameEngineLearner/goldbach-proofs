import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.HistExtract
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepRoots

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}



open History726 Hide801
def PGuard {d l h r k : ℕ} (root : Fin r → X d l) (e : Fin h → E d l)
    (a s : ℕ) (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :=
  (∀ i x, owned σ T hT e x → root i ∉ inArc σ T hT x) ∧
  (∀ i u n, n ≤ a → d0 σ (sepRoot e u) n ≠ root i) ∧
  (∀ i u n, n ≤ s → d0 σ (root i) n ≠ sepRoot e u)

end
end Mask847
