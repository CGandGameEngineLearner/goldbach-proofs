import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup5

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


def rnorm (d l p : ℕ) (β : ℝ) (F : Perm (X d l) → ℝ) :=
  let k := k_param d l
  boxCutAvg d l (r_param d l) k (fun z t => avg d l β (fun σ =>
    unifK k (fun π => (H_m k p
      (fun q => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) q)) π)^2)))

def REst (m : ℕ) (η : ℝ) (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
    ∀ {d l r k : ℕ} {root : Fin r → X d l}, Function.Injective root →
    ∀ {a b : Fin m → Fin r}, Function.Injective a → Function.Injective b →
    ∀ {s : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l} (hT : Function.Injective T),
      Safe root s σ T → event root s a b σ → ∀ τ : Perm (Fin m),
      |unifK k (fun π => err root s a b τ f I (σ * liftPerm T hT π))| ≤
        loss m ε L η σ T hT

end
end Mask847
