import Conjectures.Goldbach.LayerdataLocalEnergyAdapter.MobiusFrozenLayerDecomposition
import Conjectures.Goldbach.LayerdataLocalEnergyAdapter.MobiusArbitraryLayerPositivePart

/-!
Round 34: identify the abstract four-component layer datum with the official
finite quotient classes.  The normalization is exact:

* `A1` is the one-factor quotient count;
* `C2` is the two-factor quotient count;
* `L3` is the three-factor count divided by `27`;
* `L4` is the four-factor count multiplied by `2/625`.

Consequently the migrated `contribution` is exactly the official signed layer
sum.  This file only closes the finite interface.  It does not supply any
analytic bound for the positive-part budget.
-/
namespace MobiusRound34LayerDataBridge20261220

open scoped BigOperators
open MobiusFrozenLayer20261215
open MobiusArbitraryLayerPositivePart

noncomputable def layerDataOf (N s : ℕ) : LayerData :=
  { A1 := ((quotientClass N s 1).card : ℝ)
    C2 := ((quotientClass N s 2).card : ℝ)
    L3 := ((quotientClass N s 3).card : ℝ) / 27
    L4 := ((quotientClass N s 4).card : ℝ) * (2 / 625) }

theorem contribution_layerDataOf_eq_layerSignedSum
    (N s : ℕ) (hs : s ∈ stripF N) :
    contribution (layerDataOf N s) = layerSignedSum N s := by
  rw [layerSignedSum, actual_layer_signed_sum N s hs]
  simp [layerDataOf, contribution]
  ring

theorem positive_part_layerDataOf_eq_official_layer_loss
    (N s : ℕ) (hs : s ∈ stripF N) :
    MobiusArbitraryLayerPositivePart.posPart (contribution (layerDataOf N s)) =
      max 0 (-(∑ p ∈ layer N s,
        (ArithmeticFunction.moebius (N - p) : ℝ))) := by
  rw [contribution_layerDataOf_eq_layerSignedSum N s hs]
  rfl

theorem layerData_positive_part_sum_eq_official_loss (N : ℕ) :
    (∑ s ∈ stripF N,
      MobiusArbitraryLayerPositivePart.posPart (contribution (layerDataOf N s))) =
      ∑ s ∈ stripF N, max 0 (-(∑ p ∈ layer N s,
        (ArithmeticFunction.moebius (N - p) : ℝ))) := by
  apply Finset.sum_congr rfl
  intro s hs
  exact positive_part_layerDataOf_eq_official_layer_loss N s hs

theorem official_finite_goal_iff_layerData_positive_part (N : ℕ) :
    ((∑ s ∈ stripF N, max 0 (-(∑ p ∈ layer N s,
      (ArithmeticFunction.moebius (N - p) : ℝ)))) ≤
        (actualM N : ℝ) / 6) ↔
      (∑ s ∈ stripF N,
        MobiusArbitraryLayerPositivePart.posPart (contribution (layerDataOf N s))) ≤
        (actualM N : ℝ) / 6 := by
  rw [layerData_positive_part_sum_eq_official_loss N]

theorem layerData_positive_part_budget_iff_all_subsets
    (N : ℕ) (B : ℝ) :
    ((∑ s ∈ stripF N,
      MobiusArbitraryLayerPositivePart.posPart (contribution (layerDataOf N s))) ≤ B) ↔
      (∀ E : Finset ℕ, E ⊆ stripF N →
        (∑ s ∈ E, contribution (layerDataOf N s)) ≤ B) := by
  simpa using
    (arbitrary_layer_set_closure_iff
      (stripF N) (fun s => layerDataOf N s) B).symm

theorem officialTarget_of_layerData_positive_part_budget
    (hbudget : ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N →
        (∑ s ∈ stripF N,
          MobiusArbitraryLayerPositivePart.posPart (contribution (layerDataOf N s))) ≤
          (actualM N : ℝ) / 6) :
    OfficialTarget := by
  rcases hbudget with ⟨N₀, h4, hN⟩
  refine ⟨N₀, h4, ?_⟩
  intro N hge heven
  have hfinite := (official_finite_goal_iff_layerData_positive_part N).mpr
    (hN N hge heven)
  simpa [centralI, layer, stripF, actualM] using hfinite

theorem layerData_positive_part_budget_of_officialTarget
    (hofficial : OfficialTarget) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N →
        (∑ s ∈ stripF N,
          MobiusArbitraryLayerPositivePart.posPart (contribution (layerDataOf N s))) ≤
          (actualM N : ℝ) / 6 := by
  rcases hofficial with ⟨N₀, h4, hN⟩
  refine ⟨N₀, h4, ?_⟩
  intro N hge heven
  have hfinite :
      (∑ s ∈ stripF N, max 0 (-(∑ p ∈ layer N s,
        (ArithmeticFunction.moebius (N - p) : ℝ)))) ≤
        (actualM N : ℝ) / 6 := by
    simpa [centralI, layer, stripF, actualM] using (hN N hge heven)
  exact (official_finite_goal_iff_layerData_positive_part N).mp hfinite

theorem officialTarget_iff_layerData_positive_part_budget :
    OfficialTarget ↔
      (∃ N₀ : ℕ, 4 ≤ N₀ ∧
        ∀ N ≥ N₀, Even N →
          (∑ s ∈ stripF N,
            MobiusArbitraryLayerPositivePart.posPart (contribution (layerDataOf N s))) ≤
            (actualM N : ℝ) / 6) := by
  constructor
  · exact layerData_positive_part_budget_of_officialTarget
  · exact officialTarget_of_layerData_positive_part_budget


end MobiusRound34LayerDataBridge20261220
