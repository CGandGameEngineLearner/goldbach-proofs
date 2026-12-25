import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaProductClasses
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicSearchKeys
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748FastCubicTest

/-! The two λ-local rows on the finite vector of global generator exponents. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- The λ-local condition for a product of generators is the vanishing of
the two rows obtained by evaluating the annihilator on each generator class. -/
theorem lambda_cubic_completion_iff_generator_rows {I : Type*} [DecidableEq I]
    {ω : K} (hω : IsPrimitiveRoot ω 3)
    (hchecked : ∀ m b, lambdaClassCubicSolubleByKeys m b = lambdaAnnihilatorTest m b)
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
          (∑ j ∈ S, lambdaClassDot r₂ (d j) * x j) = 0 := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let C := v.adicCompletion K
  let w := algebraMap (𝓞 K) R hω.toInteger
  let f := algebraMap R C
  dsimp only
  intro G M u hu hM hG
  let e := ∑ j ∈ S, lambdaClassScale (x j) (d j)
  let b := f (∏ j ∈ S, G j ^ (x j).val)
  obtain ⟨t, ht, hb⟩ := lambdaClassRepEval_finite_product hω S d x G hG
  have hft : f t ≠ 0 := by
    simpa only [map_zero] using (FaithfulSMul.algebraMap_injective R C).ne ht
  have hb' : b = f (lambdaClassRepEval w e) * f t ^ 3 := by
    simpa only [b, e, map_mul, map_pow] using congrArg f hb
  have h := lambdaClassCubicSoluble_of_cube_representatives hω m e M b u (f t) hu hft hM hb'
  have h' : lambdaAnnihilatorTest m e = true ↔ lambdaCubicHasPoint b (M / b) := by
    rw [← hchecked, lambdaClassCubicSolubleByKeys_eq, lambdaClassCubicSolubleFast_eq hω]
    exact h
  change lambdaCubicHasPoint b (M / b) ↔ _
  rw [← h']
  cases hrow : lambdaAnnihilator m with
  | mk r₁ r₂ =>
    simp only [lambdaAnnihilatorTest, hrow, Bool.and_eq_true_iff, beq_iff_eq,
      e, lambdaClassDot_sum_scale]

end OEIS.A060748

#print axioms OEIS.A060748.lambda_cubic_completion_iff_generator_rows
