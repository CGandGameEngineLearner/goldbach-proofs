module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.ProdIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.PowEqMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
def mixedMoment (x y : L2Filtration L) : ℝ := ∫ p, p.1 * p.2 ∂jointRankMeasure x y
theorem powEqMeasure (x y : L2Filtration L) : l2Dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointRankMeasure x y := IntegrableSqMeasureTheory.powEqMeasure x y
theorem integrableGtRel (x y : L2Filtration L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => RealValuedLattice.rel (x.step a) (y.step (a - r)) := IntegrableSqMeasureTheory.integrableGtRel x y r
theorem maxIdentity_2 (x y : L2Filtration L) (r : ℝ) (hr : 0 ≤ r) : integratedRelativeRank x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointRankMeasure x y :=
  IntegrableSqMeasureTheory.maxIdentity_2 x y r
theorem integrableOnIoi (x y : L2Filtration L) : IntegrableOn (integratedRelativeRank x y) (Set.Ioi 0) := IntegrableSqMeasureTheory.integrableOnIoi x y
theorem stepMemS {S : Sublattice L} {x y : L2Filtration L} (hx : (Set.range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (convolution x y).step c ∈ S := IsUpperSetMeasurableSndTheory.stepMemS hx hxS hyS c
theorem convolution_comm (x y : L2Filtration L) : convolution x y = convolution y x := IsUpperSetMeasurableSndTheory.convolution_comm x y
theorem degBoundInProof_2 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : L2Filtration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (convolution x y) :=
  IsUpperSetMeasurableSndTheory.degBoundInProof_2 deg S h0 sup hx hy hxS hyS
theorem measureIdentity_10 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x y : L2Filtration L) :
    jointRankMeasure (comp φ hφ x) (comp ψ hψ y) = (jointRankMeasure x y).map fun p => (φ p.1, ψ p.2) := IsUpperSetMeasurableSndTheory.measureIdentity_10 φ ψ hφ hψ x y
theorem measureIdentity_12 (x : L2Filtration L) : jointRankMeasure x x = x.rankMeasure.map fun a => (a, a) := IsUpperSetMeasurableSndTheory.measureIdentity_12 x
theorem measureIdentity_13 (s t : ℝ≥0) (x y : L2Filtration L) :
    jointRankMeasure (dilate s x) (dilate t y) = (jointRankMeasure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  IsUpperSetMeasurableSndTheory.measureIdentity_13 s t x y
theorem evalIffEqMeasure (x y : L2Filtration L) : jointRankMeasure x (convolution x y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2) := IsUpperSetMeasurableSndTheory.evalIffEqMeasure x y
theorem addIdentity_60 (x y : L2Filtration L) : (convolution x y).rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := IsUpperSetMeasurableSndTheory.addIdentity_60 x y
theorem measureIntegrableBound (z : L2Filtration L) {x y : L2Filtration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    mixedMoment z x + mixedMoment z y ≤ mixedMoment z (convolution x y) := IsUpperSetMeasurableSndTheory.prodIdentityBound z hx hy
end L2Filtration

end ArithmeticProofFramework
