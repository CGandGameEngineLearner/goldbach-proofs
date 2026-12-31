import Conjectures.EdgePublic.TothLocalClockIndependence
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section

variable {d l : ℕ} {W : Type}

def num (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ) (w : W)
    (u : E d l) (A : Set ℝ) :=
  ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card

def endp (N : W → ℕ) (e : W → ℕ → E d l) (w : W) :=
  ((List.range (N w)).map (fun j => step d l (e w j))).reverse.prod

def Sorted (β : ℝ) (N : W → ℕ) (t : W → ℕ → ℝ) :=
  ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k

lemma sampled {β : ℝ} {N : W → ℕ} (e : W → ℕ → E d l) {t : W → ℕ → ℝ}
    (ht : Sorted β N t) : Usha409.sampled β (num N e t) :=
  fun w => ⟨N w,e w,t w,fun i hi => ⟨(ht w i hi).1,(ht w i hi).2.1⟩,fun u A => by unfold num; congr!⟩

end
end Hide801
