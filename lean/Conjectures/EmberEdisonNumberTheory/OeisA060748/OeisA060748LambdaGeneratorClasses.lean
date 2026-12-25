import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaClassNormalization
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaAnnihilatorData

/-! Passing products of global generators to the four λ-class coordinates. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

/-- Add the four exponents modulo three. -/
def lambdaClassAdd (d e : LambdaClass) : LambdaClass :=
  (d.1 + e.1, lambdaUnitClassAdd d.2 e.2)

/-- Multiply the four coordinates by an exponent modulo three. -/
def lambdaClassScale (x : Fin 3) (d : LambdaClass) : LambdaClass :=
  (x * d.1, x * d.2.1, x * d.2.2.1, x * d.2.2.2)

private theorem lambdaClassSub_add_cancel (d e : LambdaClass) :
    lambdaClassSub (lambdaClassAdd d e) d = e := by
  rcases d with ⟨a, b, c, d⟩
  rcases e with ⟨i, j, k, l⟩
  simp [lambdaClassAdd, lambdaClassSub, lambdaUnitClassAdd, lambdaUnitClassSub]

theorem lambdaClassDot_add (u d e : LambdaClass) :
    lambdaClassDot u (lambdaClassAdd d e) = lambdaClassDot u d + lambdaClassDot u e := by
  simp only [lambdaClassDot, lambdaClassAdd, lambdaUnitClassAdd, mul_add]
  ac_rfl

theorem lambdaClassDot_scale (u d : LambdaClass) (x : Fin 3) :
    lambdaClassDot u (lambdaClassScale x d) = lambdaClassDot u d * x := by
  simp only [lambdaClassDot, lambdaClassScale, add_mul]
  ac_rfl

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Multiplying representatives adds exponents and produces a nonzero cube
factor in the completion. -/
theorem lambdaClassRepEval_mul_add {ω : K} (hω : IsPrimitiveRoot ω 3) (d e : LambdaClass) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    ∃ u : R, u ≠ 0 ∧ lambdaClassRepEval w d * lambdaClassRepEval w e =
      lambdaClassRepEval w (lambdaClassAdd d e) * u ^ 3 := by
  have h := lambdaClassRepEval_mul_sub hω (lambdaClassAdd d e) d
  dsimp only at h ⊢
  simpa only [lambdaClassSub_add_cancel] using h

/-- A point condition can be tested from any representatives together with
nonzero cube factors for the total and first coefficients. -/
theorem lambdaClassCubicSoluble_of_cube_representatives {ω : K} (hω : IsPrimitiveRoot ω 3)
    (d e : LambdaClass) :
    let v := eisensteinPrime hω
    let R := v.adicCompletionIntegers K
    let C := v.adicCompletion K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let f := algebraMap R C
    ∀ m b u t : C, u ≠ 0 → t ≠ 0 →
      m = f (lambdaClassRepEval w d) * u ^ 3 →
      b = f (lambdaClassRepEval w e) * t ^ 3 →
      (lambdaClassCubicSoluble d e = true ↔ lambdaCubicHasPoint b (m / b)) := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let C := v.adicCompletion K
  let w := algebraMap (𝓞 K) R hω.toInteger
  let f := algebraMap R C
  dsimp only
  intro m b u t hu ht hm hb
  obtain ⟨s, hs, hprod⟩ := lambdaClassRepEval_mul_sub hω d e
  let A := f (lambdaClassRepEval w e)
  let B := f (lambdaClassRepEval w (lambdaClassSub d e))
  let M := f (lambdaClassRepEval w d)
  let z := f s
  have hf := FaithfulSMul.algebraMap_injective R C
  have hz : z ≠ 0 := by simpa only [z, map_zero] using hf.ne hs
  have hA : A ≠ 0 := by
    change f (lambdaClassRepEval w e) ≠ 0
    rw [← f.map_zero]
    apply hf.ne
    apply mul_ne_zero (pow_ne_zero _ (eisenstein_completion_uniformizer_ne_zero hω))
    exact ((eisenstein_pair_isUnit_iff_divideLambda_eq_none hω _).mpr
      (lambdaUnitRep_divideLambda e.2)).ne_zero
  have hAB : A * B = M * z ^ 3 := by
    simpa only [A, B, M, z, map_mul, map_pow] using congrArg f hprod
  have hratio : m / b = B * (u / (z * t)) ^ 3 := by
    change m = M * u ^ 3 at hm
    change b = A * t ^ 3 at hb
    rw [hm, hb]
    apply (div_eq_iff (mul_ne_zero hA (pow_ne_zero _ ht))).mpr
    apply (mul_right_cancel₀ (pow_ne_zero _ hz))
    have hcancel : (u / (z * t)) ^ 3 * (z * t) ^ 3 = u ^ 3 := by
      rw [← mul_pow, div_mul_cancel₀ _ (mul_ne_zero hz ht)]
    calc
      (M * u ^ 3) * z ^ 3 = (M * z ^ 3) * u ^ 3 := by ring
      _ = (A * B) * u ^ 3 := by rw [hAB]
      _ = (B * (u / (z * t)) ^ 3 * (A * t ^ 3)) * z ^ 3 := by
        rw [← hcancel, mul_pow]
        ring
  refine (lambdaClassCubicSoluble_correct hω d e).trans ?_
  rw [hratio, hb]
  exact (lambdaCubicHasPoint_cube_rescale A B t (u / (z * t))
    ht (div_ne_zero hu (mul_ne_zero hz ht))).symm

end OEIS.A060748

#print axioms OEIS.A060748.lambdaClassRepEval_mul_add
#print axioms OEIS.A060748.lambdaClassCubicSoluble_of_cube_representatives
