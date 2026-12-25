module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ErrBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem atTopInProof_15 : ∀ᶠ C in atTop, d.IsCoprimeMassCondition C := by
  obtain ⟨C₀, h₀, gam⟩ := ((eventually_ge_atTop 0).and d.atTopInProof_5).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨ArithmeticGaussianGeometry.massInProof E.toData E.fin (ResTrivTheory.zModNeZero_3 ℚ hp), ResTrivTheory.errBound d E h₀ gam hC hp⟩

end ArakelovDegree
end ArithmeticProofFramework
