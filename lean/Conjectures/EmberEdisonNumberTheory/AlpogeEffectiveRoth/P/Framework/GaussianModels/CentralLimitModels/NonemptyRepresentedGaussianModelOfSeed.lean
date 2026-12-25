module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.InlMemInr

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem GaussianSeedModel.nonempty_representedGaussianModel_of_seed (m : GaussianSeedModel MixedAlphabetIndex) : Nonempty RepresentedGaussianModel :=
  let ⟨J, Δ, hJImpl, h⟩ := m.existsAtTopTendsto
  let ⟨M, F, r, gen⟩ := h.idealBound_2 aevalIffImpMap
  ⟨⟨J, Δ, M, F, h, r, gen, hJImpl.inlMemInr h r, hJImpl.add h r, hJImpl.lift h r, hJImpl.distIdentity_24 h r⟩⟩

end ArithmeticProofFramework
