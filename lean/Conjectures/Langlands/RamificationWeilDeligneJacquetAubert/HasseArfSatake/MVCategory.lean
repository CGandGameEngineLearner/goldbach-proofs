
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVRigid
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # A rigid symmetric category in Mathlib
The field and degree pairing tag the category. All structures are explicit
values. Their use for inference here is local to the section. -/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical


open CategoryTheory

variable (K : Type*) [Field K] {Λ : Type*} [AddCommGroup Λ] (d : Λ →+ ℤ)

/-- Based graded vector spaces over K, with cohomological degree pairing d. -/
def Graded (_K : Type*) {L : Type*} [AddCommGroup L] (_d : L →+ ℤ) := Obj L

scoped instance category : Category (Graded K d) where
  Hom X Y := Hom K X Y
  id X := ident K X
  comp f g := comp g f
  id_comp := comp_ident
  comp_id := ident_comp
  assoc f g h := (comp_assoc h g f).symm

open scoped MV

def reindexIso {X Y : Graded K d} (f : Reindex X Y) : X ≅ Y where
  hom := f.hom K
  inv := f.symm.hom K
  hom_inv_id := f.hom_inverse
  inv_hom_id := f.symm.hom_inverse

scoped instance monoidalData : MonoidalCategoryStruct (Graded K d) where
  tensorObj := star
  whiskerLeft X {_ _} f := tensor (ident K X) f
  whiskerRight f Y := tensor f (ident K Y)
  tensorHom := tensor
  tensorUnit := unitObj Λ
  associator X Y Z := reindexIso K d (assoc X Y Z)
  leftUnitor X := reindexIso K d (left X)
  rightUnitor X := reindexIso K d (right X)

open scoped MV

scoped instance monoidal : MonoidalCategory (Graded K d) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => tensor_ident)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f g h k => (tensor_comp f g h k).symm)
    (associator_naturality := fun f g h => assoc_natural f g h)
    (leftUnitor_naturality := fun f => left_natural f)
    (rightUnitor_naturality := fun f => right_natural f)
    (pentagon := fun _ _ _ _ => pentagon)
    (triangle := fun _ _ => triangle)

open scoped MV

open MonoidalCategory

def modifiedIso (X Y : Graded K d) : X ⊗ Y ≅ Y ⊗ X where
  hom := sigmaMV K X Y d
  inv := sigmaMV K Y X d
  hom_inv_id := sigmaMV_symmetry K X Y d
  inv_hom_id := sigmaMV_symmetry K Y X d

/-- Both hexagons use the signed formula, with the two degree signs
cancelling before the matrices are compared. -/
scoped instance symmetric : SymmetricCategory (Graded K d) where
  braiding := modifiedIso K d
  braiding_naturality_right X {_ _} f := sigmaMV_natural K X _ d (ident K X) f
  braiding_naturality_left f Y := sigmaMV_natural K _ Y d f (ident K Y)
  hexagon_forward X Y Z := sigmaMV_hexagon_forward K X Y d Z
  hexagon_reverse X Y Z := sigmaMV_hexagon_reverse K X Y d Z
  symmetry X Y := sigmaMV_symmetry K X Y d

open scoped MV

abbrev pairing (X : Graded K d) : ExactPairing X (dual X : Graded K d) where
  coevaluation' := coev K X
  evaluation' := ev K X
  coevaluation_evaluation' := snake_left K X
  evaluation_coevaluation' := snake_right K X

scoped instance rightRigid : RightRigidCategory (Graded K d) where
  rightDual X := { rightDual := dual X, exact := pairing K d X }

open scoped MV

scoped instance rigid : RigidCategory (Graded K d) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

end LanglandsGaloisGeo.HasseArfSatake.MV
