module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.DoubleModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.ExistsUltrafilterFilter

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem RepresentedGaussianModel.nonempty_powerInvariantGaussianModel (P : RepresentedGaussianModel) : Nonempty PowerInvariantGaussianModel := by
  obtain ⟨W, hW, pow⟩ := existsUltrafilterFilter
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.existsMatrixModel W (hyperfilter ℕ)
  have h := hl.uniformMordellCountSharpIffRoot h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.idealBound_2 aevalIffImpMap
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.inlMemInr h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.distIdentity_24 h𝒰 hW r⟩,
    hl.subEqSubmoduleSystem h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end ArithmeticProofFramework
