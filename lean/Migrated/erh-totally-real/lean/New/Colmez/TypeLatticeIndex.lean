import New.Colmez.CMTypeLattice
import Lib.CM.Colmez.FractionalIdealIndex

/-!
# The index of one type lattice in another

For a bottom CM type `Φ` and fractional ideals `I' ⊆ J ≠ 0` of `P.F`, the index of the period
lattice `Φ(I')` in `Φ(J)` is the absolute norm of `I' J⁻¹` (`relIndex_typeIdealLattice`). With
`I' = α I` this is the number of points in the kernel of "multiplication by `α`" from the complex
torus of `(Φ, I)` to that of `(Φ, J)` — the degree `D` in `IsFaltingsHeight.eq_of_cm_transport`
and in `exists_primeToP_elements`.
-/

noncomputable section
open New NumberField FractionalIdeal
open scoped Classical nonZeroDivisors

namespace ERH.Colmez

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
variable (P : Parameters k) (Φ : P.BottomCMType)

/-- **The index of the type lattice of a smaller ideal.** -/
theorem relIndex_typeIdealLattice (I' J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (hle : I' ≤ J) :
    (((typeIdealLattice P Φ I').toAddSubgroup.relIndex
      (typeIdealLattice P Φ J).toAddSubgroup : ℕ) : ℚ) = absNorm (I' * J⁻¹) := by
  rw [← New.Arakelov.relIndex_eq_absNorm I' J hJ hle]
  have hmap (I : FractionalIdeal (𝓞 P.F)⁰ P.F) : (typeIdealLattice P Φ I).toAddSubgroup =
      (I : Submodule (𝓞 P.F) P.F).toAddSubgroup.map (typeEmbedding P Φ).toAddMonoidHom := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hmap, hmap, AddSubgroup.relIndex_map_map_of_injective _ _ (typeEmbedding_injective P Φ)]

end ERH.Colmez
