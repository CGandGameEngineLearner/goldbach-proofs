module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PadicValIntBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Range

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem atTopInProof_19 : ∀ᶠ C in atTop, d.PrimesLogCondition_3 C := by
  obtain ⟨C₀, hC₀⟩ := d.atTopInProof_5.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨PadicValIntPureTheory.rangeInProof_2 E, PadicValIntPureTheory.rangeNonneg_2 E, PadicValIntPureTheory.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicValIntPureTheory.padicValIntBound_2 d E ℓ h₀ hu hoff fin hz⟩

end ArakelovDegree
end ArithmeticProofFramework
