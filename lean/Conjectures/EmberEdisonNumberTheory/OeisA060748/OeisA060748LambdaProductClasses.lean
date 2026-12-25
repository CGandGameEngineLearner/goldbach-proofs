import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaGeneratorClasses

/-! The λ-class of a finite product and the corresponding row evaluation. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

private theorem lambdaClassAdd_eq_add (d e : LambdaClass) : lambdaClassAdd d e = d + e := rfl

private theorem lambdaClassScale_eq_nsmul (x : Fin 3) (d : LambdaClass) :
    lambdaClassScale x d = x.val • d := by
  revert x d
  decide

/-- Evaluating a row on the sum of the generator classes gives the sum of
its values on each generator weighted by its exponent. -/
theorem lambdaClassDot_sum_scale {I : Type*} [DecidableEq I]
    (S : Finset I) (u : LambdaClass) (d : I → LambdaClass) (x : I → Fin 3) :
    lambdaClassDot u (∑ j ∈ S, lambdaClassScale (x j) (d j)) =
      ∑ j ∈ S, lambdaClassDot u (d j) * x j := by
  induction S using Finset.induction_on with
  | empty => simp [lambdaClassDot]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← lambdaClassAdd_eq_add,
      lambdaClassDot_add, lambdaClassDot_scale, ih]

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private theorem lambdaClassRepEval_zero {R : Type*} [CommRing R] (w : R) :
    lambdaClassRepEval w (0 : LambdaClass) = 1 := by
  change (1 - w) ^ 0 * eisensteinPairEval w (1, 0) = 1
  simp [eisensteinPairEval]

private theorem lambdaClassRepEval_mul_add_completion {ω : K} (hω : IsPrimitiveRoot ω 3)
    (d e : LambdaClass) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    ∀ a b u t : R, u ≠ 0 → t ≠ 0 →
      a = lambdaClassRepEval w d * u ^ 3 → b = lambdaClassRepEval w e * t ^ 3 →
      ∃ z : R, z ≠ 0 ∧ a * b = lambdaClassRepEval w (d + e) * z ^ 3 := by
  dsimp only
  intro a b u t hu ht rfl rfl
  obtain ⟨s, hs, hs'⟩ := lambdaClassRepEval_mul_add hω d e
  refine ⟨s * u * t, mul_ne_zero (mul_ne_zero hs hu) ht, ?_⟩
  rw [← lambdaClassAdd_eq_add]
  calc
    _ = (lambdaClassRepEval _ d * lambdaClassRepEval _ e) * (u ^ 3 * t ^ 3) := by ring
    _ = _ := by rw [hs', mul_pow, mul_pow]; ac_rfl

private theorem lambdaClassRepEval_pow_completion {ω : K} (hω : IsPrimitiveRoot ω 3)
    (d : LambdaClass) (n : ℕ) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    ∀ a u : R, u ≠ 0 → a = lambdaClassRepEval w d * u ^ 3 →
      ∃ z : R, z ≠ 0 ∧ a ^ n = lambdaClassRepEval w (n • d) * z ^ 3 := by
  dsimp only
  intro a u hu ha
  induction n with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [pow_zero, zero_nsmul, lambdaClassRepEval_zero, one_pow, mul_one]
  | succ n ih =>
    obtain ⟨t, ht, ht'⟩ := ih
    rw [pow_succ, succ_nsmul', add_comm d (n • d)]
    exact lambdaClassRepEval_mul_add_completion hω (n • d) d _ _ _ _ ht hu ht' ha

/-- The class of a product of powers is the weighted sum of the generator
classes, with a nonzero cube factor in the completed valuation ring. -/
theorem lambdaClassRepEval_finite_product {I : Type*} [DecidableEq I]
    {ω : K} (hω : IsPrimitiveRoot ω 3) (S : Finset I) (d : I → LambdaClass) (x : I → Fin 3) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    ∀ G : I → R, (∀ j ∈ S, ∃ t : R, t ≠ 0 ∧ G j = lambdaClassRepEval w (d j) * t ^ 3) →
      ∃ z : R, z ≠ 0 ∧ (∏ j ∈ S, G j ^ (x j).val) =
        lambdaClassRepEval w (∑ j ∈ S, lambdaClassScale (x j) (d j)) * z ^ 3 := by
  dsimp only
  intro G hG
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty, lambdaClassRepEval_zero, one_pow, mul_one]
  | insert j S hj ih =>
    obtain ⟨u, hu, heq⟩ := hG j (Finset.mem_insert_self _ _)
    obtain ⟨t, ht, ht'⟩ := ih fun i hi => hG i (Finset.mem_insert_of_mem hi)
    obtain ⟨v, hv, hv'⟩ := lambdaClassRepEval_pow_completion hω (d j) (x j).val _ _ hu heq
    rw [Finset.prod_insert hj, Finset.sum_insert hj, lambdaClassScale_eq_nsmul]
    exact lambdaClassRepEval_mul_add_completion hω _ _ _ _ _ _ hv ht hv' ht'

end OEIS.A060748

#print axioms OEIS.A060748.lambdaClassDot_sum_scale
#print axioms OEIS.A060748.lambdaClassRepEval_finite_product
