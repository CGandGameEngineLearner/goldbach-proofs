import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CompletionHenselian
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748EisensteinCompletion
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaFractionField

/-! The local search criterion at the Eisenstein prime, with explicit representatives. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- The normalized cubic over the completion at the Eisenstein prime is
soluble exactly when one of the three tests on the 81 coordinate pairs passes. -/
theorem eisenstein_completion_cubic_iff_mod_nine {ω : K} (hω : IsPrimitiveRoot ω 3)
    (b c : ((eisensteinPrime hω).adicCompletionIntegers K)ˣ)
    {r s : ℕ} (hr : r < 3) (hs : s < 3) :
    let v := eisensteinPrime hω
    let C := v.adicCompletion K
    let R := v.adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let rep := fun p : Fin 9 × Fin 9 => algebraMap (𝓞 K) R (eisensteinModNineRep hω p)
    let I := Ideal.span ({(9 : R)} : Set R)
    (∃ x y z : C, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      x ^ 3 + (algebraMap R C (1 - w)) ^ r * algebraMap R C (b : R) * y ^ 3 +
        (algebraMap R C (1 - w)) ^ s * algebraMap R C (c : R) * z ^ 3 = 0) ↔
      cubicChartTest I (1 - w) rep ((1 - w) ^ r * (b : R)) ((1 - w) ^ s * (c : R)) 1 0 ∨
      cubicChartTest I (1 - w) rep 1 ((1 - w) ^ s * (c : R)) b r ∨
      cubicChartTest I (1 - w) rep 1 ((1 - w) ^ r * (b : R)) c s := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let C := v.adicCompletion K
  let _ : HenselianLocalRing R := adicCompletionIntegers_henselianLocalRing (K := K) v
  exact eisenstein_fraction_field_cubic_iff_mod_nine (R := R) (K := C)
    (eisensteinCompletionRoot_relation hω) (eisensteinCompletionRoot_sub_one_mem_maximalIdeal hω)
    (fun p => algebraMap (𝓞 K) R (eisensteinModNineRep hω p))
    (eisensteinCompletionModNineRep_surjective hω) b c hr hs

end OEIS.A060748

#print axioms OEIS.A060748.eisenstein_completion_cubic_iff_mod_nine
