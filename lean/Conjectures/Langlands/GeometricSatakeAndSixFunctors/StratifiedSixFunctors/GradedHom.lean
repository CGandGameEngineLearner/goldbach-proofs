import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedTensor


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open CategoryTheory.Triangulated
open scoped MonoidalCategory TensorProduct
open ModuleCat.MonoidalCategory
variable [AddCommGroup Λ]

omit [AddCommGroup Λ] in
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pure_iff {c : Colour Λ} {z : X.V} :
    X.Pure c z ↔ ∀ i, X.wt i ≠ c → X.b.repr z i = 0 := by
  refine ⟨fun h i => h.coord i,fun h => ?_⟩
  conv => arg 3; rw [← X.b.sum_repr z]
  refine pure_sum _ _ fun i _ => ?_
  by_cases e : X.wt i = c
  · subst c
    exact (X.pure_b i).smul _
  rw [h i e,zero_smul]
  exact pure_zero _ _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev hom (X Y : Space k Λ) : Space k Λ where
  V := ModuleCat.of k (X.V →ₗ[k] Y.V)
  I := Y.I × X.I
  b := X.b.linearMap Y.b
  wt p := Y.wt p.1 - X.wt p.2

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coefficient (f : X.V →ₗ[k] Y.V) (i : X.I) (j : Y.I) :
    (hom X Y).b.repr f (j,i) = Y.b.repr (f (X.b i)) j := by
  change (X.b.linearMap Y.b).repr f (j,i) = _
  rw [Basis.linearMap_repr_apply,← LinearMap.toMatrix_apply X.b Y.b]
  rfl

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem homogeneous_hom {c : Colour Λ} {f : X.V →ₗ[k] Z.V} :
    (hom X Z).Pure c f ↔ ∀ i, Z.Pure (X.wt i + c) (f (X.b i)) := by
  simp only [pure_iff]
  constructor
  · intro h i j ne
    rw [← coefficient]
    exact h _ fun e => ne ((sub_eq_iff_eq_add'.mp e))
  intro h
  rintro ⟨j,i⟩ ne
  rw [coefficient]
  exact h i j fun e => ne (sub_eq_iff_eq_add'.mpr e)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def curry (f : tensor X Y ⟶ Z) : Y ⟶ hom X Z := by
  refine ⟨ModuleCat.ofHom (TensorProduct.curry (arrow f).hom).flip,maps_basis _ fun i => ?_⟩
  apply homogeneous_hom.mpr
  intro j
  exact pure_map f ((X.pure_b j).tensor (Y.pure_b i))

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def uncurry (f : Y ⟶ hom X Z) : tensor X Y ⟶ Z := by
  refine ⟨ModuleCat.ofHom (TensorProduct.lift (arrow f).hom.flip),
    maps_basis _ fun ⟨i,j⟩ => ?_⟩
  rw [tensor_basis]
  exact (homogeneous_hom.mp (pure_map f (Y.pure_b j))) i

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def curried (X Y Z : Space k Λ) : (tensor X Y ⟶ Z) ≃ (Y ⟶ hom X Z) where
  toFun := curry
  invFun := uncurry
  left_inv _ := ext (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  right_inv _ := eval_ext fun _ => LinearMap.ext fun _ => rfl

end Graded

end LFInfra.StratifiedSixFunctors
end
