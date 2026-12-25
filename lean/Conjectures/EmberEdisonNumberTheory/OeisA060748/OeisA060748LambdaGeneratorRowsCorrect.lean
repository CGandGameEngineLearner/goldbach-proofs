import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaGeneratorRows
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaAnnihilatorEnumeration

/-! The two verified λ-local rows on the global generator exponents. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- The two verified λ rows on the generator exponents characterize local
solubility for coefficients represented by those generator classes. -/
theorem lambda_cubic_completion_iff_verified_generator_rows {I : Type*} [DecidableEq I]
    {ω : K} (hω : IsPrimitiveRoot ω 3)
    (S : Finset I) (m : LambdaClass) (d : I → LambdaClass) (x : I → Fin 3) :
    let v := eisensteinPrime hω
    let R := v.adicCompletionIntegers K
    let C := v.adicCompletion K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let f := algebraMap R C
    ∀ (G : I → R) (M u : C), u ≠ 0 → M = f (lambdaClassRepEval w m) * u ^ 3 →
      (∀ j ∈ S, ∃ t : R, t ≠ 0 ∧ G j = lambdaClassRepEval w (d j) * t ^ 3) →
      let b := f (∏ j ∈ S, G j ^ (x j).val)
      let (r₁, r₂) := lambdaAnnihilator m
      lambdaCubicHasPoint b (M / b) ↔
        (∑ j ∈ S, lambdaClassDot r₁ (d j) * x j) = 0 ∧
          (∑ j ∈ S, lambdaClassDot r₂ (d j) * x j) = 0 :=
  lambda_cubic_completion_iff_generator_rows hω
    lambdaClassCubicSolubleByKeys_eq_annihilatorTest S m d x

end OEIS.A060748

#print axioms OEIS.A060748.lambda_cubic_completion_iff_verified_generator_rows
