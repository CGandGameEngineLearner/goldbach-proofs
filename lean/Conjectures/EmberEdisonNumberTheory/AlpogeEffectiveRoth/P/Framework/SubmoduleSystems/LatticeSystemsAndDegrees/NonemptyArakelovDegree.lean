module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.FinsuppLinearCombinationsInCompletion

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ArithmeticGaussianGeometry WordSumSumSumCommTheory

theorem nonempty_arakelovDegree (A : ArithmeticGaussianGeometry) : Nonempty (ArakelovDegree A) := by
  classical
  obtain ⟨f, hG, φ, hφ, mulLeAdd⟩ := aevalIdentity_30 A
  refine ⟨{
    deg := fun S => if h : A.IsStepGenerated S then f (idealInclusion S h) else 0
    summable := fun t S h => summableFinrankNe t h
    nonpos := fun S h => ?_
    directSum := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    rationalImage := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := mulLeAdd _ _ (.neg (idealInclusion S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := mulLeAdd _ _ (.add (idealInclusion S h) (idealInclusion S' h'))
    have h₂ := mulLeAdd _ _ (.sub (idealInclusion S h) (idealInclusion S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (submoduleSystemDirectSumSubmodules h h'), idealInclusionIdentity_13 h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (subInProof_16 _ h), idealInclusionIdentity_11 e h]
  · rw [dite_eq_left h, dite_eq_left (actApp g h), ← idealInclusionIdentity_10 g h, hG]
  · rw [dite_eq_left (submoduleSystemGen hU), ← hφ]
    exact mulLeAdd _ _ (.step hU)
  · have := mulLeAdd _ _ (.evalDistinct hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (subInProof_16 _ h)]
    linarith
  · have := mulLeAdd _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (subInProof_16 _ h), dite_eq_left (comapSubmoduleSub _ h)]
    linarith

end ArithmeticProofFramework
