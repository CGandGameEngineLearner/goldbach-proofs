-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib

noncomputable section
namespace Maass.Adic

variable (ℓ : ℕ) [Fact ℓ.Prime]

def quadratic : IntermediateField ℚ_[ℓ] ℂ_[ℓ] := .adjoin _ {x | ∃ q : ℚ, x ^ 2 = q}

instance : NontriviallyNormedField (quadratic ℓ) where
  __ := (inferInstance : NormedField (quadratic ℓ))
  non_trivial := let ⟨x, h⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
    ⟨algebraMap _ _ x, h.trans_eq (norm_algebraMap' ℂ_[ℓ] x).symm⟩

instance : IsUltrametricDist (quadratic ℓ) := ⟨fun x y z => IsUltrametricDist.dist_triangle_max x.1 y.1 z.1⟩

instance : NormedAlgebra ℚ_[ℓ] (quadratic ℓ) := ⟨fun c x => norm_smul_le c x.1⟩

instance : NormedAlgebra (quadratic ℓ) ℂ_[ℓ] := ⟨fun c x => norm_mul_le c.1 x⟩

variable {ℓ}

end Maass.Adic
