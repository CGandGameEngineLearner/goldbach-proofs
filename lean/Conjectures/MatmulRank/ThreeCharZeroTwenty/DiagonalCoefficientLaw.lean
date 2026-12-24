import Conjectures.MatmulRank.ThreeCharZeroTwenty.BasisDiagonalFamily

/- Adapted from Andrey Ivanov, AIV5/mmrank21 bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777.
   Copyright 2026 Andrey Ivanov. Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
   Imports relocated for the task bundle. Proof-search options removed where present. -/

/-! # Полный носитель параметров и нулевое правило диагонального семейства -/
namespace MMRank
open Module
variable {K U S W Z J I : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- Значение на базисном параметре есть один координатный оператор. -/
theorem diagonalFamily_basis_eq_smulRight
    (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] W) (b : Basis J K U) (c : Basis J K S)
    (h : ∀ j, (b.coord j).smulRight (c j) ∈ jointSymmetrizer B) (z : Z) (j : J) :
    B z (b j) = (c.coord j).smulRight (basisDiagonalFactor B b c j z) := by
  classical
  apply c.ext
  intro k
  by_cases he : j = k
  · subst k
    simp [apply_basis_eq_smul_diagonalFactor B b c h, Basis.coord_apply]
  · simp [apply_basis_eq_smul_diagonalFactor B b c h, Basis.coord_apply,
      he, Ne.symm he]

end MMRank
