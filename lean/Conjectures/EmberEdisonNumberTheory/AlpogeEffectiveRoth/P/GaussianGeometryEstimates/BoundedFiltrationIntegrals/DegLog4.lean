import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.ArithmeticBox2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.ArithmeticFinRange2

section

noncomputable section
namespace ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds
open ArithmeticProofFramework

theorem degLog_4 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C : ℝ} (hP : (3 + 4 * √gaussianRealInProof) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.NumberFieldAlgebraMapCondition C :=
  ⟨by linarith, finInlBound d hP, degLog_3 d (by linarith), arithmeticBox d (by linarith),
    arithmeticLowGam d (by linarith), arithmeticDataShare d (by linarith), hpSumLeSum d
                              (by linarith),
    arithmeticMassFin d hC, arithmeticFin d (by linarith), arithmeticFinRange d (by linarith)⟩

end ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds
