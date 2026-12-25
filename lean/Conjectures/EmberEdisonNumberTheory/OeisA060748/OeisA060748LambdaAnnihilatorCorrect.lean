import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaClassNormalization
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748FastCubicTest
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicSearchKeys
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaAnnihilatorData

/-! Linking the coordinate decision and the checked λ-local matrix rows. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- The search with congruence keys also decides the local cubic of two
nonzero integral input pairs. -/
theorem lambdaClassCubicSolubleByKeys_integral_correct {ω : K} (hω : IsPrimitiveRoot ω 3)
    (m b : ℤ × ℤ) (hm : m ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    let v := eisensteinPrime hω
    let R := v.adicCompletionIntegers K
    let C := v.adicCompletion K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let f := algebraMap R C
    ∃ d e : LambdaClass, lambdaClassOf m = some d ∧ lambdaClassOf b = some e ∧
      (lambdaClassCubicSolubleByKeys d e = true ↔
        lambdaCubicHasPoint (f (eisensteinPairEval w b))
          (f (eisensteinPairEval w m) / f (eisensteinPairEval w b))) := by
  obtain ⟨d, e, hd, he, hpoint⟩ := lambdaClassCubicSoluble_integral_correct hω m b hm hb
  refine ⟨d, e, hd, he, ?_⟩
  rw [lambdaClassCubicSolubleByKeys_eq, lambdaClassCubicSolubleFast_eq hω]
  exact hpoint

/-- A checked table identifies the two vanishing matrix rows with the local
point condition on nonzero integral input pairs. -/
theorem lambdaAnnihilatorTest_integral_correct {ω : K} (hω : IsPrimitiveRoot ω 3)
    (hchecked : ∀ d e, lambdaClassCubicSolubleByKeys d e = lambdaAnnihilatorTest d e)
    (m b : ℤ × ℤ) (hm : m ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    let v := eisensteinPrime hω
    let R := v.adicCompletionIntegers K
    let C := v.adicCompletion K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let f := algebraMap R C
    ∃ d e : LambdaClass, lambdaClassOf m = some d ∧ lambdaClassOf b = some e ∧
      (lambdaAnnihilatorTest d e = true ↔
        lambdaCubicHasPoint (f (eisensteinPairEval w b))
          (f (eisensteinPairEval w m) / f (eisensteinPairEval w b))) := by
  obtain ⟨d, e, hd, he, hpoint⟩ := lambdaClassCubicSolubleByKeys_integral_correct hω m b hm hb
  exact ⟨d, e, hd, he, hchecked d e ▸ hpoint⟩

end OEIS.A060748

#print axioms OEIS.A060748.lambdaClassCubicSolubleByKeys_integral_correct
#print axioms OEIS.A060748.lambdaAnnihilatorTest_integral_correct
