import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/Transcendence/Arith/RingOfIntegers.lean
   Original module: OAI.NumberTheory.Transcendence.Arith.RingOfIntegers -/
section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField

instance {K L : Type*} [Field K] [Field L] [Algebra K L] :
    SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm g a x := by
    simp only [Algebra.smul_def]
    apply RingOfIntegers.coe_injective
    change g (algebraMap K L (a : K) * (x : L)) =
      algebraMap K L (a : K) * g (x : L)
    rw [map_mul, AlgEquiv.commutes]

end OAI.NumberTheory.Transcendence.Arith
