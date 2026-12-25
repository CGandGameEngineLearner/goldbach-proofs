import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaAnnihilatorCorrect
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaAnnihilatorEnumeration

/-! The two λ-local Selmer rows for the integral Eisenstein inputs. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

/-- The λ-local cubic on the total and first coefficient classes has a point
exactly when the corresponding two rows over the four class coordinates vanish. -/
theorem lambdaAnnihilatorTest_correct {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ω : K} (hω : IsPrimitiveRoot ω 3)
    (m b : ℤ × ℤ) (hm : m ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    let v := eisensteinPrime hω
    let R := v.adicCompletionIntegers K
    let C := v.adicCompletion K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let f := algebraMap R C
    ∃ d e : LambdaClass, lambdaClassOf m = some d ∧ lambdaClassOf b = some e ∧
      (lambdaAnnihilatorTest d e = true ↔
        lambdaCubicHasPoint (f (eisensteinPairEval w b))
          (f (eisensteinPairEval w m) / f (eisensteinPairEval w b))) :=
  lambdaAnnihilatorTest_integral_correct hω lambdaClassCubicSolubleByKeys_eq_annihilatorTest m b hm hb

end OEIS.A060748

#print axioms OEIS.A060748.lambdaAnnihilatorTest_correct
