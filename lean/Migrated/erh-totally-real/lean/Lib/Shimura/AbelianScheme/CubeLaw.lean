import Lib.Shimura.AbelianScheme.Pairings

/-!
# The theorem of the cube on points, and the parallelogram law

For a class `c` in the Picard group of a commutative group scheme `A` over `S`, the theorem of the
cube says that the alternating sum of the pull-backs of `c` along the eight partial sums of three
points vanishes. This file states it on `T`-points (`New.Pic.CubeLaw`) and proves that, for a
symmetric class (`New.Pic.IsSymmetric`: `(-x)^* c = x^* c`), it gives the parallelogram law
`New.Pic.ParallelogramLaw`. Conversely the parallelogram law gives the symmetry, so a class that
is not symmetric never satisfies it.

## Main definitions and results

* `New.Pic.CubeLaw`: `(x+y+z)^*c + x^*c + y^*c + z^*c = (x+y)^*c + (x+z)^*c + (y+z)^*c + 0^*c`
  in `Pic T` for all `T`-points `x`, `y`, `z` of `A`.
* `New.Pic.IsSymmetric`, `New.Pic.isSymmetric_of_pull_neg`: symmetry on points, and its form
  `[-1]^* c = c` on `A`.
* `New.Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric`: the cube law and the symmetry give the
  parallelogram law (put `z = -y`).
* `New.Pic.ParallelogramLaw.isSymmetric`: the parallelogram law gives the symmetry (put `x = 0`).
* `New.TheoremOfTheCube.parallelogramLaw_of_isIsomorphic_pull_neg`: under the theorem of the cube,
  a line bundle on an abelian scheme isomorphic to its pull-back by `[-1]` satisfies the
  parallelogram law.
* `New.TheoremOfTheCube S`: the statement that every class on every abelian scheme over `S`
  satisfies the cube law. It is a theorem for every base `S` (Breen, *Fonctions thêta et théorème
  du cube*, Lecture Notes in Math. 980, Proposition 2.4; Moret-Bailly, *Pinceaux de variétés
  abéliennes*, Astérisque 129, Chapitre I, Théorème 2.6; over a normal noetherian base also
  Raynaud, *Faisceaux amples sur les schémas en groupes et les espaces homogènes*, Lecture Notes in
  Math. 119, Chapitre IV, Théorème 3.3, and Mumford, *Geometric Invariant Theory*, Proposition
  6.4). It is not proved in this library; where it is used it is a named hypothesis.
-/

namespace New

open CategoryTheory Over AlgebraicGeometry

variable {S : Scheme} {A T : Over S} [AddObj A]

namespace Pic

/-- The theorem of the cube for a class `c` in `Pic A`, on points: for all `T`-points `x`, `y`,
`z` of `A` and all `S`-schemes `T`,
`(x+y+z)^*c + x^*c + y^*c + z^*c = (x+y)^*c + (x+z)^*c + (y+z)^*c + 0^*c` in `Pic T`. -/
def CubeLaw (c : Pic A.left) : Prop :=
  ∀ ⦃T : Over S⦄ (x y z : T ⟶ A),
    c.atPoint (x + y + z) + c.atPoint x + c.atPoint y + c.atPoint z =
      c.atPoint (x + y) + c.atPoint (x + z) + c.atPoint (y + z) + c.atPoint 0

/-- A class `c` in `Pic A` is symmetric on points: `(-x)^* c = x^* c` in `Pic T` for all
`T`-points `x` of `A`. -/
def IsSymmetric (c : Pic A.left) : Prop :=
  ∀ ⦃T : Over S⦄ (x : T ⟶ A), c.atPoint (-x) = c.atPoint x

variable {c : Pic A.left}

/-- **The cube law and the symmetry give the parallelogram law.** In the cube law at the points
`x`, `y`, `-y` the terms are `x^*c` twice, `y^*c`, `(-y)^*c`, `(x+y)^*c`, `(x-y)^*c` and `0^*c`
twice. -/
theorem ParallelogramLaw.of_cubeLaw_of_isSymmetric (h_cube : c.CubeLaw) (h_sym : c.IsSymmetric) :
    c.ParallelogramLaw := by
  intro T x y
  have h := h_cube x y (-y)
  rw [add_neg_cancel_right, add_neg_cancel, ← sub_eq_add_neg, h_sym y] at h
  linear_combination (norm := module) -h

/-- The parallelogram law gives the symmetry: put `x = 0`. -/
theorem ParallelogramLaw.isSymmetric (h_par : c.ParallelogramLaw) : c.IsSymmetric := by
  intro T y
  have h := h_par (0 : T ⟶ A) y
  rw [zero_add, zero_sub] at h
  linear_combination (norm := module) h

/-- A class with `[-1]^* c = c` on `A` is symmetric on points. -/
theorem isSymmetric_of_pull_neg (h : c.pull (-𝟙 A).left = c) : c.IsSymmetric := by
  intro T x
  have hx : -x = x ≫ (-𝟙 A) := by simp [AddGrpObj.comp_neg]
  rw [hx, atPoint, Over.comp_left, Pic.pull_comp]
  change (c.pull (-𝟙 A).left).pull x.left = c.pull x.left
  rw [h]

end Pic

/-- **The theorem of the cube over the base `S`**: every class in the Picard group of every
abelian scheme over `S` satisfies the cube law `New.Pic.CubeLaw` on points. A theorem for every
base (Breen, Lecture Notes in Math. 980, Proposition 2.4; Moret-Bailly, Astérisque 129, I.2.6); not
proved in this library. -/
def TheoremOfTheCube (S : Scheme.{0}) : Prop :=
  ∀ (A : Over S) [IsAbelianScheme A] (c : Pic A.left), c.CubeLaw

/-- Under the theorem of the cube over `S`, a symmetric class on an abelian scheme over `S`
satisfies the parallelogram law. -/
theorem TheoremOfTheCube.parallelogramLaw {S : Scheme.{0}} (h : TheoremOfTheCube S) {A : Over S}
    [IsAbelianScheme A] {c : Pic A.left} (h_sym : c.IsSymmetric) : c.ParallelogramLaw :=
  Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric (h A c) h_sym

/-- Under the theorem of the cube over `S`, a line bundle `L` on an abelian scheme `A` over `S`
that is isomorphic to its pull-back `[-1]^* L` along the inverse of `A` has a class satisfying the
parallelogram law. -/
theorem TheoremOfTheCube.parallelogramLaw_of_isIsomorphic_pull_neg {S : Scheme.{0}}
    (h : TheoremOfTheCube S) {A : Over S} [IsAbelianScheme A] {I : Type}
    (L : LineBundle A.left I) (h_sym : (L.pull (-𝟙 A).left).IsIsomorphic L) :
    L.picClass.ParallelogramLaw :=
  h.parallelogramLaw (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.2 h_sym))

end New
