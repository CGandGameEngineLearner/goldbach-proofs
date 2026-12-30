import Independent181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open scoped TensorProduct
variable {k C : Type} [Field k] [Field C] [Algebra k C]
attribute [local instance high] HahnSeries.instAlgebra

theorem tensor_field [Algebra.IsAlgebraic k C] : IsField (C ⊗[k] HahnSeries ℤ k) := by
  let _ : IsDomain (C ⊗[k] HahnSeries ℤ k) :=
    Function.Injective.isDomain combine independent
  exact Algebra.TensorProduct.isField_of_isAlgebraic k C _ (Or.inl inferInstance)

theorem extend_common {L R E K : Type} [Field L] [CommRing R] [Field E] [Field K]
    [IsAlgClosed K] (h : IsField R) (e : L →+* E)
    (ha : let _ := e.toAlgebra; Algebra.IsAlgebraic L E)
    (i : L →+* R) (f : R →+* E) (g : R →+* K) (hf : ∀ x, f (i x) = e x) :
    ∃ G : E →+* K, ∀ y, G (f y) = g y := by
  let _ := h.toField
  let _ := e.toAlgebra
  let _ := i.toAlgebra
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ : IsScalarTower L R E := IsScalarTower.of_algebraMap_eq fun x => (hf x).symm
  let _ : Algebra.IsAlgebraic L E := ha
  let _ : Algebra.IsAlgebraic R E := Algebra.IsAlgebraic.tower_top (K := L) R
  let G : E →ₐ[R] K := IsAlgClosed.lift
  exact ⟨G.toRingHom,fun y => G.commutes y⟩
#print axioms tensor_field
#print axioms extend_common
