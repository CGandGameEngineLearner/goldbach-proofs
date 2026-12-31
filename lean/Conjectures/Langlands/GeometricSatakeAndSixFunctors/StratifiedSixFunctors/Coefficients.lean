import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic


noncomputable section
namespace LFInfra.StratifiedSixFunctors

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Only the residue characteristic and a comparison of coefficient fields
are used. Geometric objects and Frobenius data are independent parameters. -/
structure Coeff where
  l : ℕ
  [prime : Fact l.Prime]
  K : Type
  [field : Field K]
  ι : K ≃+* ℂ
scoped instance instCoeffField (C : Coeff) : Field C.K := C.field
scoped instance instCoeffPrime (C : Coeff) : Fact (Nat.Prime C.l) := C.prime

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev CoeffField (C : Coeff) := C.K

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- An explicit comparison for numerical regressions. -/
def Coeff.complex (p : ℕ) [Fact p.Prime] : Coeff where
  l := p
  K := ℂ
  ι := RingEquiv.refl _

end LFInfra.StratifiedSixFunctors
