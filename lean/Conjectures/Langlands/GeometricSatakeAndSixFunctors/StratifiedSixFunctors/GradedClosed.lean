import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedMonoidal
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedHom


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
open scoped LFInfra.StratifiedSixFunctors.Graded
open MonoidalCategory

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def pairing (X Y Z : Space k Λ) : ((tensorLeft X).obj Y ⟶ Z) ≃ (Y ⟶ hom X Z) :=
  curried X Y Z

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem natural (X Y' Y Z : Space k Λ) (f : Y' ⟶ Y)
    (g : (tensorLeft X).obj Y ⟶ Z) :
    pairing X Y' Z ((tensorLeft X).map f ≫ g) = f ≫ pairing X Y Z g := by
  apply eval_ext
  intro y
  apply LinearMap.ext
  intro x
  change arrow g ((𝟙 X.V ⊗ₘ arrow f) (x ⊗ₜ[k] y)) = arrow g (x ⊗ₜ[k] arrow f y)
  rw [tensorHom_tmul]
  rfl

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance closed : MonoidalClosed (Space k Λ) where
  closed X := ⟨_,Adjunction.adjunctionOfEquivRight (F := tensorLeft X) (G_obj := hom X)
    (pairing X) (natural X)⟩

open scoped LFInfra.StratifiedSixFunctors.Graded

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def fibre (k Λ : Type) [Field k] [AddCommGroup Λ] : ClosedFibre (Space k Λ) := {}

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem readTensor (X Y : Space k Λ) :
    ((fibre k Λ).tensor.obj X).obj Y = tensor X Y := rfl
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem readHom (X Y : Space k Λ) :
    ((fibre k Λ).hom.obj (Opposite.op X)).obj Y = hom X Y := rfl

end Graded

end LFInfra.StratifiedSixFunctors
end
