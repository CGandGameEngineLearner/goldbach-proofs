-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Descent.Basic
import GaussianModel.MaassForms.RichFields.SubfieldConstants
import GaussianModel.MaassForms.RichFields.PointCalculus
import GaussianModel.Foundations.Galois.GeneralPosition.Main

noncomputable section
namespace Maass.Descent.GeneralPosition.General
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places

section
variable {L L' : Lin} {Θ : L.Sub (Unit ⊕ Unit)} {Φ : L.Sub ((Unit ⊕ Unit) ⊕ Unit)} {X C : L.Sub Unit} {P : Class L}

theorem isPacking_map {ι : Type} [Finite ι] {Φ : L.Sub (ι ⊕ Unit)} (φ : PHom P L') (m : P Φ) (p : IsPacking Φ) : IsPacking (φ Φ) where
  source := ⟨φ (packBase Φ), by rw [← φ.map_map _ m, p.packs.map_fst, φ.map_pow (P.packBase m)]⟩
  target := by rw [← φ.map_map _ m, p.target, φ.map_top]
  functional := by simpa (disch := in_class) only [ker, φ.map_inf, φ.map_comap, φ.map_bot] using congr(φ $p.functional)
  injective := by simpa (disch := in_class) only [ker, φ.map_inf, φ.map_comap, φ.map_bot] using congr(φ $p.injective)

variable [Tensor L]

end

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {k : SubField Ω} {X C : Ω.Sub Unit} {ε : ℝ} {U : Set Site}

variable (h : k.Rich) (n : k.toClass ≤ Neutral)
include h n

end Maass.Descent.GeneralPosition.General
