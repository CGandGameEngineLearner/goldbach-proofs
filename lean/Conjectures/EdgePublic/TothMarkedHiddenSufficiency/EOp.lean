import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.KStep
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.EFold

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

open Hide801

lemma foldE_op (a : ℕ) {D : E d l → ℝ} (hD : Prob D) (σ : Perm (X d l)) (n : ℕ)
    (F : KTest k) (π : Perm (Fin k)) :
    ∑ e, wt (fun _ : Fin n => D) e * ((K_op k)^[countEff a e σ] F π) =
      ((move (effProb a D σ))^[n] F π) := by
  change foldE a D σ n (fun i => ((K_op k)^[i] F π)) = _
  induction n generalizing F with
  | zero => rw [foldE_zero]; rfl
  | succ n ih =>
    have hc : Function.Commute (K_op k) (move (effProb a D σ)) :=
      fun _ => moveK _ _
    rw [foldE_succ _ hD, ih, Function.iterate_succ_apply']
    have ht : (fun j => ((K_op k)^[j+1] F π)) = fun j => ((K_op k)^[j] (K_op k F) π) := by
      simp only [Function.iterate_succ_apply]
    rw [ht,ih,← hc.iterate_right n F]
    unfold move
    ring

end
end Mask847
