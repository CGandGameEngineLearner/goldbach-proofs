import Lib.Shimura.AbelianScheme.Basic

/-!
# Sections of a base change along an isomorphism

For a base change `p : A' → A` of group objects along an ISOMORPHISM `b : S' ⟶ S` (for instance
`Spec σ` for an automorphism `σ` of `ℂ`: `A'` is the conjugate of `A`), every section of `A'` is
the pull-back of a section of `A` (`New.IsGroupBaseChange.pullSection_surjective`): the points of
the conjugate variety are the conjugates of the points. Used for step 4 of the chain for duality
at every embedding (`erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §21).
-/

namespace New.IsGroupBaseChange

open CategoryTheory MonoidalCategory Over CartesianMonoidalCategory

variable {S S' : AlgebraicGeometry.Scheme} {b : S' ⟶ S} {O : Type} [Ring O] {A' : Over S'}
  {A : Over S} [AddObj (S := S') A'] [AddObj (S := S) A] [ModuleObj O A'] [ModuleObj O A]
  {p : (Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange (A := A) (B := A') b p)

/-- **Along an isomorphism of the bases every section is a pulled-back section.** -/
theorem pullSection_surjective [IsIso b] : Function.Surjective h.pullSection := by
  intro z'
  have hw : (inv b ≫ z'.left ≫ p.left) ≫ A.hom = 𝟙 S := by
    have h1 : p.left ≫ A.hom = A'.hom ≫ b := Over.w p
    have h2 : z'.left ≫ A'.hom = 𝟙 S' := Over.w z'
    rw [Category.assoc, Category.assoc, h1, ← Category.assoc z'.left, h2]
    simp
  let z : 𝟙_ (Over S) ⟶ A := Over.homMk (inv b ≫ z'.left ≫ p.left) hw
  refine ⟨z, ?_⟩
  apply Over.OverMorphism.ext
  refine h.isPullback.hom_ext ?_ ?_
  · rw [h.pullSection_comp]
    change b ≫ inv b ≫ z'.left ≫ p.left = z'.left ≫ p.left
    rw [IsIso.hom_inv_id_assoc]
  · exact (Over.w (h.pullSection z)).trans (Over.w z').symm

end New.IsGroupBaseChange
