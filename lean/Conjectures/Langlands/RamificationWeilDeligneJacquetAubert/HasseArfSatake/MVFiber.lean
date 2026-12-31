
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVCategory
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannFiber
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-! # The symmetric monoidal total-cohomology functor
Here we package the matrix computations as genuine Mathlib functors.
The tensor product on the target is the usual algebraic tensor product.
At the end we specialize the Tannakian action to this particular functor. -/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical


open CategoryTheory

open scoped MV

variable (K : Type*) [Field K] {Λ : Type*} [AddCommGroup Λ] (d : Λ →+ ℤ)

def total : Graded K d ⥤ ModuleCat K where
  obj X := ModuleCat.of K (H K X)
  map f := ModuleCat.ofHom (Hmap f)
  map_id _ := ModuleCat.hom_ext Hmap_ident
  map_comp f g := ModuleCat.hom_ext (Hmap_comp g f)

def weight (μ : Λ) : Graded K d ⥤ ModuleCat K where
  obj X := ModuleCat.of K (F K X μ)
  map f := ModuleCat.ofHom (Fmap f μ)
  map_id _ := ModuleCat.hom_ext (Fmap_ident μ)
  map_comp f g := ModuleCat.hom_ext (Fmap_comp g f μ)

abbrev totalFaithful : (total K d).Faithful where
  map_injective h := faithful (congrArg ModuleCat.Hom.hom h)

theorem exactness {X Y Z : Graded K d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Function.Exact ((total K d).map f) ((total K d).map g) ↔
      ∀ μ, Function.Exact ((weight K d μ).map f) ((weight K d μ).map g) :=
  exact_iff f g

section Linear

variable {K} {X Y Z : Obj Λ}

theorem coherence_left (f : Hom K X Y) (v : H K X ⊗[K] H K Z) :
    Htensor K Y Z (TensorProduct.map (Hmap f) LinearMap.id v) =
      Hmap (tensor f (ident K Z)) (Htensor K X Z v) := by
  rw [Htensor_natural, Hmap_ident]

theorem coherence_right (f : Hom K X Y) (v : H K Z ⊗[K] H K X) :
    Htensor K Z Y (TensorProduct.map LinearMap.id (Hmap f) v) =
      Hmap (tensor (ident K Z) f) (Htensor K Z X v) := by
  rw [Htensor_natural, Hmap_ident]

theorem coherence_assoc (x : H K X) (y : H K Y) (z : H K Z) :
    Hmap ((assoc X Y Z).hom K)
        (Htensor K (star X Y) Z ((Htensor K X Y (x ⊗ₜ[K] y)) ⊗ₜ[K] z)) =
      Htensor K X (star Y Z) (x ⊗ₜ[K] Htensor K Y Z (y ⊗ₜ[K] z)) := by
  funext ⟨i,j,k⟩
  rw [Reindex.Hmap_hom]
  simp only [assoc, Equiv.prodAssoc_symm_apply]
  rw [Htensor_apply (X := star X Y) (Y := Z), Htensor_apply (X := X) (Y := star Y Z),
    Htensor_apply, Htensor_apply, mul_assoc]

theorem coherence_unit_left (r : K) (x : H K X) :
    r • x = Hmap ((left X).hom K)
      (Htensor K (unitObj Λ) X ((Hunit Λ K r) ⊗ₜ[K] x)) := by
  funext i
  rw [Reindex.Hmap_hom, Htensor_apply]
  rfl

theorem coherence_unit_right (x : H K X) (r : K) :
    r • x = Hmap ((right X).hom K)
      (Htensor K X (unitObj Λ) (x ⊗ₜ[K] (Hunit Λ K r))) := by
  funext i
  rw [Reindex.Hmap_hom, Htensor_apply]
  exact mul_comm ..

end Linear

/-- Associativity, unit and naturality, with invertible comparison maps. -/
def totalCore : (total K d).CoreMonoidal where
  εIso := (Hunit Λ K).toModuleIso
  μIso X Y := (Htensor K X Y).toModuleIso
  μIso_hom_natural_left := by
    intro X Y f Z
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact coherence_left (Z := Z) f
  μIso_hom_natural_right := by
    intro X Y Z f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact coherence_right (Z := Z) f
  associativity := by
    intro X Y Z
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    exact coherence_assoc (K := K) (X := X) (Y := Y) (Z := Z)
  left_unitality := by
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    exact coherence_unit_left (K := K) (X := X)
  right_unitality := by
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    exact coherence_unit_right (K := K) (X := X)

scoped instance totalMonoidal : (total K d).Monoidal :=
  (totalCore K d).toMonoidal

open scoped MV

abbrev totalBraided : (total K d).Braided where
  braided X Y := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    exact sigmaMV_pure K X Y d

def realization : Tannaka.Fiber K (Graded K d) :=
  Tannaka.Fiber.ofFunctor (total K d)

theorem aut_natural (a : (realization K d).Aut) {X Y : Graded K d} (f : X ⟶ Y) (x : H K X) :
    (realization K d).component Y a (Hmap f x) =
      Hmap f ((realization K d).component X a x) :=
  (realization K d).natural a (f := Hmap f) ⟨f,rfl⟩ x

theorem aut_tensor (a : (realization K d).Aut) (X Y : Graded K d) (x : H K X) (y : H K Y) :
    (realization K d).component (star X Y) a (Htensor K X Y (x ⊗ₜ[K] y)) =
      Htensor K X Y ((realization K d).component X a x ⊗ₜ[K] (realization K d).component Y a y) :=
  (realization K d).tensor_action a X Y x y

end LanglandsGaloisGeo.HasseArfSatake.MV
