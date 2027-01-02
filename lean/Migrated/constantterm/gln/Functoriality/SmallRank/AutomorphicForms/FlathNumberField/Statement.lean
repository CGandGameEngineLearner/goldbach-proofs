-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
open MeasureTheory
namespace LocalHarmonicAnalysis
def ReductionTheoryStatement (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop := ∀ (μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) D,
  μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D μ → μ D < ⊤ ∧ Smoother (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (AutomorphicRepresentationsGL.𝒩 K (Fin n)) μ D
end LocalHarmonicAnalysis
