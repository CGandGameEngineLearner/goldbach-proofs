import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicRescaling
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748FiniteCubicTest
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748UnitClassCoordinates

/-! The A060748 local cubic decision indexed by the 81 class coordinates. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

theorem eisensteinUnitNine_reduce_iff (p : ℤ × ℤ) :
    eisensteinUnitNine (eisensteinReduceNine p) = true ↔ divideLambda p = none := by
  have h : ((p.1 % 9).toNat + (p.2 % 9).toNat) % 3 = 0 ↔ (p.1 + p.2) % 3 = 0 := by
    omega
  simp [eisensteinUnitNine, eisensteinReduceNine, divideLambda, h]

theorem eisensteinReduceNine_lift (p : EisensteinModNine) :
    eisensteinReduceNine (eisensteinLiftNine p) = p := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [eisensteinReduceNine, eisensteinLiftNine] <;> omega

theorem lambdaUnitRep_divideLambda (d : LambdaUnitClass) :
    divideLambda (eisensteinLiftNine (lambdaUnitRep d)) = none := by
  apply (eisensteinUnitNine_reduce_iff _).mp
  rw [eisensteinReduceNine_lift]
  exact lambdaUnitRep_isUnit d

/-- The valuation modulo three and the three unit exponents of an integral
Eisenstein coordinate. The zero coordinate has no class. -/
def lambdaClassOf (p : ℤ × ℤ) : Option LambdaClass := do
  let (e, u) ← factorLambda p
  let d ← lambdaUnitClassOf (eisensteinReduceNine u)
  pure (Fin.ofNat 3 e, d)

/-- The normalized coefficient for a valuation and three unit exponents. -/
def lambdaClassRepEval {R : Type*} [CommRing R] (w : R) (d : LambdaClass) : R :=
  let p := eisensteinLiftNine (lambdaUnitRep d.2)
  (1 - w) ^ d.1.val * ((p.1 : R) + p.2 * w)

/-- Test the local cubic for a total class `m` and a first coefficient
class `b`, taking the other coefficient from `m - b`. -/
def lambdaClassCubicSoluble (m b : LambdaClass) : Bool :=
  let c := lambdaClassSub m b
  lambdaCubicSoluble b.1 c.1
    (eisensteinLiftNine (lambdaUnitRep b.2)) (eisensteinLiftNine (lambdaUnitRep c.2))

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Each entry in the finite decision tests the cubic on the corresponding
class representatives in the completion. -/
theorem lambdaClassCubicSoluble_correct {ω : K} (hω : IsPrimitiveRoot ω 3) (m b : LambdaClass) :
    let v := eisensteinPrime hω
    let R := v.adicCompletionIntegers K
    let C := v.adicCompletion K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let f := algebraMap R C
    lambdaClassCubicSoluble m b = true ↔
      lambdaCubicHasPoint (f (lambdaClassRepEval w b))
        (f (lambdaClassRepEval w (lambdaClassSub m b))) := by
  let c := lambdaClassSub m b
  simpa only [c, lambdaClassCubicSoluble, lambdaCubicHasPoint, lambdaClassRepEval,
    map_pow, map_mul, map_add, map_intCast] using
    lambdaCubicSoluble_correct hω b.1 c.1 _ _
      (lambdaUnitRep_divideLambda b.2) (lambdaUnitRep_divideLambda c.2)

end OEIS.A060748

#print axioms OEIS.A060748.lambdaUnitRep_divideLambda
#print axioms OEIS.A060748.lambdaClassCubicSoluble_correct
