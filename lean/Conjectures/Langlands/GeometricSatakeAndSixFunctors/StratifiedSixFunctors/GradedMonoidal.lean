import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedTensor
import Mathlib.CategoryTheory.Monoidal.Subcategory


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

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev structureData (k Λ : Type) [Field k] [AddCommGroup Λ] :
    MonoidalCategoryStruct (Space k Λ) where
  tensorObj := tensor
  tensorUnit := line k 0
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom := tensorMap
  associator := assoc
  leftUnitor := leftUnit
  rightUnitor := rightUnit

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def coherent (k Λ : Type) [Field k] [AddCommGroup Λ] :
    letI := structureData k Λ
    Monoidal.InducingFunctorData (plain k Λ) :=
  letI := structureData k Λ
  { μIso := fun _ _ => Iso.refl _
    εIso := Iso.refl _
    whiskerLeft_eq := by intros; simp; rfl
    whiskerRight_eq := by intros; simp; rfl
    tensorHom_eq := by intros; simp; rfl
    associator_eq := by
      intro X Y Z
      change (α_ X.V Y.V Z.V).hom = 𝟙 _ ≫ (𝟙 _ ▷ Z.V) ≫ (α_ X.V Y.V Z.V).hom ≫
        ((𝟙 X.V ⊗ₘ 𝟙 (Y.V ⊗ Z.V)) ≫ 𝟙 _)
      simp
    leftUnitor_eq := by
      intros
      simp
      erw [MonoidalCategory.id_whiskerRight,Category.id_comp,Category.id_comp]
      rfl
    rightUnitor_eq := by
      intros
      simp
      erw [MonoidalCategory.whiskerLeft_id,Category.id_comp,Category.id_comp]
      rfl }

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance monoidal : MonoidalCategory (Space k Λ) :=
  letI := structureData k Λ
  Monoidal.induced _ (coherent k Λ)
open scoped LFInfra.StratifiedSixFunctors.Graded

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance forgetTensor : (plain k Λ).Monoidal :=
  letI := structureData k Λ
  Monoidal.fromInducedMonoidal _ (coherent k Λ)

open scoped LFInfra.StratifiedSixFunctors.Graded
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance symmetric : SymmetricCategory (Space k Λ) where
  toBraidedCategory := BraidedCategory.ofFaithful (plain k Λ) braid (fun _ _ => rfl)
  symmetry X Y := ext (SymmetricCategory.symmetry X.V Y.V)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance heartTensor : (t k Λ).heart.IsMonoidal where
  prop_unit := (heart (line k 0) (fun _ => rfl)).property
  prop_tensor A B a b := by
    have x := concentrated (⟨A,a⟩ : Heart k Λ)
    have y := concentrated (⟨B,b⟩ : Heart k Λ)
    refine (heart (tensor A B) (fun ⟨i,j⟩ => ?_)).property
    change (A.wt i).1 + (B.wt j).1 = 0
    exact congrArg₂ (· + ·) (x i) (y j)
end Graded

end LFInfra.StratifiedSixFunctors
end
