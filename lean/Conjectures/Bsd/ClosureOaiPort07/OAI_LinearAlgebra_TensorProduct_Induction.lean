import Mathlib.LinearAlgebra.TensorProduct.Defs

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/LinearAlgebra/TensorProduct/Induction.lean
   Original module: OAI.LinearAlgebra.TensorProduct.Induction -/
section

open scoped TensorProduct

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

 

theorem inductionWithZero {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (zero : motive 0) (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  classical
  by_cases hz : z = 0
  · exact hz.symm ▸ zero
  · exact TensorProduct.inductionOn z tmul add

end TensorProduct
