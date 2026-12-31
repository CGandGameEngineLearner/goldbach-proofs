import Mathlib

open scoped TensorProduct

namespace V1Assembly

/-- Extending an affine smooth algebra to a new base retains the same points
over that base. Its original elements generate the new algebra. -/
theorem baseCoordinates (R O A : Type) [CommRing R] [CommRing O] [CommRing A]
    [Algebra R O] [Algebra R A] [Algebra.FormallySmooth R A] :
    ∃ (i : A →ₐ[R] O ⊗[R] A) (u : (A →ₐ[R] O) ≃ (O ⊗[R] A →ₐ[O] O)),
      Algebra.FormallySmooth O (O ⊗[R] A) ∧ Algebra.adjoin O (Set.range i) = ⊤ ∧
      ∀ p a, u p (i a) = p a := by
  let i : A →ₐ[R] O ⊗[R] A := Algebra.TensorProduct.includeRight
  let up : (A →ₐ[R] O) → (O ⊗[R] A →ₐ[O] O) :=
    fun f => Algebra.TensorProduct.lift (AlgHom.id O O) f (fun _ _ => Commute.all _ _)
  let down : (O ⊗[R] A →ₐ[O] O) → (A →ₐ[R] O) :=
    fun f => (f.restrictScalars R).comp i
  have eval : ∀ f a, up f (i a) = f a := by
    intro f a
    simp [up, i]
  have hl : Function.LeftInverse down up := fun f => AlgHom.ext (eval f)
  have hr : Function.RightInverse down up := by
    intro f
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · exact AlgHom.ext (eval (down f))
  refine ⟨i, ⟨up, down, hl, hr⟩, inferInstance, ?_, eval⟩
  let D := Algebra.adjoin O (Set.range i)
  apply top_unique
  intro x hx
  clear hx
  change x ∈ D
  induction x using TensorProduct.inductionOn with
  | tmul x a =>
    have h : 1 ⊗ₜ[R] a ∈ D := Algebra.subset_adjoin (show i a ∈ Set.range i from ⟨a, rfl⟩)
    simpa [TensorProduct.smul_tmul', smul_eq_mul] using D.smul_mem h x
  | add x y hx hy => exact D.add_mem hx hy

#print axioms baseCoordinates

end V1Assembly
