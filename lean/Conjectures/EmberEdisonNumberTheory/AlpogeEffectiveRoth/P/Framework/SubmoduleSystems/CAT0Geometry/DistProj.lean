module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.IccDistCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

theorem tEqPolynomial (K : Set X) (x : X) : ∃ p : X, IsClosedConvexNonempty K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := MetricSpaceConvexTheory.tEqPolynomial K x
def proj (K : Set X) (x : X) : X := (tEqPolynomial K x).choose
theorem distBound_50 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := MetricSpaceConvexTheory.distBound_50 s w x
def distBoundInter {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (distBound_50 s w x).choose
structure CommuteMvPolynomialCondition {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, IsClosedConvexNonempty (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  projMembership : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end IsCompleteCAT0

end ArithmeticProofFramework
