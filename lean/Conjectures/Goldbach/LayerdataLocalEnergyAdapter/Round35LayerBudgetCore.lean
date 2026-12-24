import Conjectures.Goldbach.LayerdataLocalEnergyAdapter.MobiusGlobalQuadraticReduction
import Conjectures.Goldbach.LayerdataLocalEnergyAdapter.Round34LayerdataBridge

namespace MobiusRound35LayerBudgetCore20261220

open scoped BigOperators
open MobiusFrozenLayer20261215
open MobiusArbitraryLayerPositivePart
open MobiusWeightedFiberReduction
open MobiusStrictSupport
open MobiusGlobalQuadraticReduction
open MobiusRound34LayerDataBridge20261220

/-- The migrated layer universe is definitionally the official strip `stripF`. -/
theorem layers_eq_stripF (N : ℕ) :
    MobiusWeightedFiberReduction.layers N = MobiusFrozenLayer20261215.stripF N := by
  rfl

/-- The migrated central-prime set is definitionally the official `centralI`. -/
theorem centralPrimes_eq_centralI (N : ℕ) :
    MobiusWeightedFiberReduction.centralPrimes N = MobiusFrozenLayer20261215.centralI N := by
  rfl

/-- The migrated fiber is the official layer after unfolding the two names. -/
theorem fiber_eq_layer (N s : ℕ) :
    MobiusWeightedFiberReduction.fiber N s = MobiusFrozenLayer20261215.layer N s := by
  rfl

/-- Every strict fiber point belongs to the corresponding official layer. -/
theorem strictFiber_subset_layer (N s : ℕ) :
    MobiusStrictSupport.strictFiber N s ⊆ MobiusFrozenLayer20261215.layer N s := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1

/-- The migrated signed layer and the official signed layer sum are the same finite sum. -/
theorem signedLayer_eq_layerSignedSum (N s : ℕ) :
    MobiusWeightedFiberReduction.signedLayer N s =
      MobiusFrozenLayer20261215.layerSignedSum N s := by
  rfl

/-- The migrated rough mass is the official `actualM`. -/
theorem roughMass_eq_actualM (N : ℕ) :
    MobiusWeightedFiberReduction.roughMass N = MobiusFrozenLayer20261215.actualM N := by
  rfl

/-- A strict-weight average estimate already yields the official LayerData positive-part budget. -/
theorem layerData_budget_of_strict_weight_average (N : ℕ)
    (haverage : ∀ E : Finset ℕ, E ⊆ MobiusWeightedFiberReduction.layers N →
      (∑ s ∈ E, MobiusStrictSupport.strictWeightLayer N s) ≤
        (MobiusWeightedFiberReduction.roughMass N : ℝ) / 6) :
    (∑ s ∈ MobiusFrozenLayer20261215.stripF N,
      MobiusArbitraryLayerPositivePart.posPart
        (MobiusArbitraryLayerPositivePart.contribution
          (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) ≤
      (MobiusFrozenLayer20261215.actualM N : ℝ) / 6 := by
  have hloss := MobiusStrictSupport.frozen_loss_le_of_strict_weight_average N haverage
  have hsum :
      (∑ s ∈ MobiusWeightedFiberReduction.layers N,
        max 0 (MobiusWeightedFiberReduction.signedLayer N s)) =
      (∑ s ∈ MobiusFrozenLayer20261215.stripF N,
        MobiusArbitraryLayerPositivePart.posPart
          (MobiusArbitraryLayerPositivePart.contribution
            (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) := by
    rw [layers_eq_stripF N]
    apply Finset.sum_congr rfl
    intro s hs
    rw [signedLayer_eq_layerSignedSum N s]
    rw [MobiusRound34LayerDataBridge20261220.positive_part_layerDataOf_eq_official_layer_loss N s hs]
    rfl
  rw [← hsum]
  simpa [roughMass_eq_actualM N] using hloss

/-- The corrected quadratic average, with its explicit global error, yields the same budget. -/
theorem layerData_budget_of_corrected_average (N : ℕ)
    (haverage : ∀ E : Finset ℕ, E ⊆ MobiusWeightedFiberReduction.layers N →
      (∑ s ∈ E, MobiusGlobalQuadraticReduction.correctedWeightLayer N s) ≤
        (MobiusWeightedFiberReduction.roughMass N : ℝ) / 6 -
          MobiusGlobalQuadraticReduction.globalError N) :
    (∑ s ∈ MobiusFrozenLayer20261215.stripF N,
      MobiusArbitraryLayerPositivePart.posPart
        (MobiusArbitraryLayerPositivePart.contribution
          (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) ≤
      (MobiusFrozenLayer20261215.actualM N : ℝ) / 6 := by
  apply layerData_budget_of_strict_weight_average N
  intro E hE
  have hcorr := haverage E hE
  have herr := MobiusGlobalQuadraticReduction.strict_total_quadratic_error N E hE
  have hupper := (abs_le.mp herr).2
  linarith

/-- A fixed-margin corrected-weight estimate also closes the official budget. -/
theorem layerData_budget_of_fixed_margin (N : ℕ) (c δ : ℝ)
    (hlog : 0 < Real.log (N : ℝ)) (hδ : 0 ≤ δ)
    (hmass : c * (N : ℝ) / Real.log (N : ℝ)^2 ≤
      (MobiusWeightedFiberReduction.roughMass N : ℝ))
    (hthreshold : MobiusGlobalQuadraticReduction.denominatorConstant ≤
      δ * c * Real.log (N : ℝ))
    (haverage : ∀ E : Finset ℕ, E ⊆ MobiusWeightedFiberReduction.layers N →
      (∑ s ∈ E, MobiusGlobalQuadraticReduction.correctedWeightLayer N s) ≤
        (1 / 6 - δ) * (MobiusWeightedFiberReduction.roughMass N : ℝ)) :
    (∑ s ∈ MobiusFrozenLayer20261215.stripF N,
      MobiusArbitraryLayerPositivePart.posPart
        (MobiusArbitraryLayerPositivePart.contribution
          (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) ≤
      (MobiusFrozenLayer20261215.actualM N : ℝ) / 6 := by
  have hloss := MobiusGlobalQuadraticReduction.frozen_loss_of_fixed_margin
    N c δ hlog hδ hmass hthreshold haverage
  have hsum :
      (∑ s ∈ MobiusWeightedFiberReduction.layers N,
        max 0 (MobiusWeightedFiberReduction.signedLayer N s)) =
      (∑ s ∈ MobiusFrozenLayer20261215.stripF N,
        MobiusArbitraryLayerPositivePart.posPart
          (MobiusArbitraryLayerPositivePart.contribution
            (MobiusRound34LayerDataBridge20261220.layerDataOf N s))) := by
    rw [layers_eq_stripF N]
    apply Finset.sum_congr rfl
    intro s hs
    rw [signedLayer_eq_layerSignedSum N s]
    rw [MobiusRound34LayerDataBridge20261220.positive_part_layerDataOf_eq_official_layer_loss N s hs]
    rfl
  rw [← hsum]
  simpa [roughMass_eq_actualM N] using hloss


end MobiusRound35LayerBudgetCore20261220

