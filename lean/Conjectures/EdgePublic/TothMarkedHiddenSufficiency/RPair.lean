import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RFar
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.ECount
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepFinite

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
variable {h a R K n : ℕ}

variable {i j : ℕ} {β M P c : ℝ}

def rProd (F : Perm (X d l) → ℝ) (hij : i+j=h) (e : Fin h → E d l) (σ : Perm (X d l)) :=
  F (σ * leftNet d l hij e) * F (σ * rightNet d l hij e)

def rJ (β : ℝ) (F : Perm (X d l) → ℝ) (hij : i+j=h) (e : Fin h → E d l) :=
  avg d l β (rProd F hij e)

def rCut (F : Perm (X d l) → ℝ) (z : X d l) (t : BoxInj d l p k) (σ : Perm (X d l))
    (N : ℕ) :=
  let G := fun π => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π)
  unifK k (fun π => G π * ((K_op k)^[N] G π))

def rH (β : ℝ) (F : Perm (X d l) → ℝ) (a : ℕ) (e : Fin h → E d l) :=
  boxCutAvg d l (r_param d l) (k_param d l) (fun z t => avg d l β (fun σ =>
    rCut F z t σ (countEff a e σ)))

def RPoint (root : Fin r → X d l) (F : Perm (X d l) → ℝ) (hij : i+j=h)
    (a R : ℕ) (ε C : ℝ) : Prop :=
  ∀ {k p n : ℕ} {z : X d l} {t : BoxInj d l p k} {e : Fin h → E d l} {w : Fin n → E d l},
    1 ≤ k → 8 ≤ R → PairSep d l R h e → GoodH d l p k R a h z t e n w →
    PGuard root e a a (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) →
    Safe root a (net d l n w) (shiftedCut t z) →
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    |unifK k (fun π => rProd F hij e (σ * liftPerm T hT π)) -
      rCut F z t σ (ballEffCount d l R a h e n w)| ≤
      ε + C*(size σ T hT + (a:ℝ)/V d l + 1/k)

end
end Mask847
