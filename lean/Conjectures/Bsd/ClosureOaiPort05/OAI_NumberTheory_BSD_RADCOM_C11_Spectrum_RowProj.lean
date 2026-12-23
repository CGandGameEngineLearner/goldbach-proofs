import Mathlib.LinearAlgebra.Matrix.DotProduct

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C11/Spectrum/RowProj.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.RowProj -/
section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Matrix

variable {I : Type*}

def rowProj (ε : I → ℤ) : Matrix (I × Fin 2) (Fin 2) ℤ :=
  of fun p j => if p.2 = j then ε p.1 else 0

theorem rowProj_apply (ε : I → ℤ) (p) (j) :
    rowProj ε p j = if p.2 = j then ε p.1 else 0 := rfl

theorem rowProj_mulVec (ε : I → ℤ) (z : Fin 2 → ℤ) (p) :
    (rowProj ε *ᵥ z) p = ε p.1 * z p.2 := by
  simp [rowProj_apply, mulVec, dotProduct, ite_mul]

end OAI.NumberTheory.BSD.RADCOM.C11
