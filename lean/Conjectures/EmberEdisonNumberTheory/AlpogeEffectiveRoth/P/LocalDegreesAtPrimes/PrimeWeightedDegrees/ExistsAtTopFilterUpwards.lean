module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.MassAdditivity.EEqMass
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.LamTendstoAtTopMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop4
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop2

@[expose] public section

open Filter
namespace ArithmeticProofFramework.ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem existsAtTopFilterUpwards : ∃ C, d.NumberFieldAlgebraMapCondition C := by
  have h : ∀ᶠ C in atTop, d.NumberFieldAlgebraMapCondition C := by
    filter_upwards [eventually_ge_atTop 0, d.atTopInProof_17, d.measureInProof_4, d.atTopInProof_11, d.atTopInProof_9, d.atTopInProof_14, d.atTopInProof_10, d.atTopInProof_15,
      d.atTopInProof_19, d.atTopInProof_7] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end ArithmeticProofFramework.ArakelovDegree
