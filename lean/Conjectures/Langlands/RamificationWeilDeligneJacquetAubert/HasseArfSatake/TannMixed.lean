
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannRigid
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannSymplectic

/-!
# The actual category of mixed tensor words

The objects are formal parenthesized words. Hom sets contain every linear
intertwiner between their realizations. The forgetful functor is faithful,
so the usual associators and unitors descend with their coherence laws.
The comparison with pointwise automorphisms identifies the groups computed
above with automorphisms in the monoidal functor category itself.
-/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.Tannaka

universe u v


open CategoryTheory CategoryTheory.Category MonoidalCategory
open Word

namespace Mixed

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
variable (P : (V ≃ₗ[K] V) → Prop)

/-- Same words, with the choice of intertwining equations in the type. -/
def Obj (_ : (V ≃ₗ[K] V) → Prop) := Word

abbrev S (X : Obj P) := space K V X

def A (g : V ≃ₗ[K] V) (X : Obj P) : S P X ⟶ S P X :=
  ModuleCat.ofHom (act g X).toLinearMap

/-- Pointwise composition closes the intertwining equations. -/
scoped instance cat : Category.{u} (Obj P) where
  Hom X Y := {f : S P X ⟶ S P Y // ∀ g, P g → A P g X ≫ f = f ≫ A P g Y}
  id X := ⟨𝟙 _, fun _ _ => by rw [comp_id, id_comp]⟩
  comp f j := ⟨f.val ≫ j.val, fun g hg => by
    rw [← assoc, f.property g hg, assoc, j.property g hg, assoc]⟩
  id_comp f := Subtype.ext (id_comp f.val)
  comp_id f := Subtype.ext (comp_id f.val)
  assoc f g h := Subtype.ext (assoc f.val g.val h.val)

open scoped Tannaka.Mixed

def ω : Obj P ⥤ ModuleCat.{u} K where
  obj := S P
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

scoped instance faithful : (ω P).Faithful where
  map_injective h := Subtype.ext h

open scoped Tannaka.Mixed

def pair (X Y : Obj P) : Obj P := tens X Y

def tensor {X Y U W : Obj P} (f : X ⟶ Y) (j : U ⟶ W) :
    pair P X U ⟶ pair P Y W :=
  ⟨f.val ⊗ₘ j.val, fun g hg => by
    change (A P g X ⊗ₘ A P g U) ≫ (f.val ⊗ₘ j.val) =
      (f.val ⊗ₘ j.val) ≫ (A P g Y ⊗ₘ A P g W)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.property g hg, j.property g hg]⟩

def liftIso {X Y : Obj P} (e : S P X ≅ S P Y)
    (h : ∀ g, P g → A P g X ≫ e.hom = e.hom ≫ A P g Y) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun g hg => by
    rw [← cancel_epi e.hom, ← assoc, ← h g hg, assoc, e.hom_inv_id, comp_id, e.hom_inv_id_assoc]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

scoped instance tensorStruct : MonoidalCategoryStruct (Obj P) where
  tensorObj := pair P
  whiskerLeft X _ _ f := tensor P (𝟙 X) f
  whiskerRight f Y := tensor P f (𝟙 Y)
  tensorHom := tensor P
  tensorUnit := unit
  associator X Y Z := liftIso P (α_ (S P X) (S P Y) (S P Z))
    (fun g _ => associator_naturality (A P g X) (A P g Y) (A P g Z))
  leftUnitor X := liftIso P (λ_ (S P X)) (fun g _ => leftUnitor_naturality (A P g X))
  rightUnitor X := liftIso P (ρ_ (S P X)) (fun g _ => rightUnitor_naturality (A P g X))

open scoped Tannaka.Mixed

def comparisons : Monoidal.InducingFunctorData (ω P) where
  μIso _ _ := .refl _
  εIso := .refl _
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext (TensorProduct.ext rfl))
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext rfl)

scoped instance monoidal : MonoidalCategory (Obj P) :=
  Monoidal.induced (ω P) (comparisons P)

open scoped Tannaka.Mixed

scoped instance strong : (ω P).Monoidal :=
  Monoidal.fromInducedMonoidal (ω P) (comparisons P)

open scoped Tannaka.Mixed

/-- Every intertwiner defines a morphism, and every morphism is one. -/
theorem maps_iff (X Y : Obj P) (f : S P X →ₗ[K] S P Y) :
    f ∈ (Fiber.ofFunctor (ω P)).maps X Y ↔ f ∈ (mixed P).maps X Y := by
  constructor
  · rintro ⟨b, rfl⟩ g hg x
    exact CategoryTheory.congr_fun (b.property g hg).symm x
  · intro h
    refine ⟨⟨ModuleCat.ofHom f, fun g hg => ?_⟩, rfl⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun x => (h g hg x).symm

def pointwise : (Fiber.ofFunctor (ω P)).Aut ≃* (mixed P).Aut where
  toFun a := ⟨a.val, fun X Y f h => a.property.1 X Y f ((maps_iff P X Y f).mpr h),
    a.property.2⟩
  invFun a := ⟨a.val, fun X Y f h => a.property.1 X Y f ((maps_iff P X Y f).mp h),
    a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Bundled monoidal versions of the mixed-word reconstruction theorem. -/
def comparison : Aut (LaxMonoidalFunctor.of (ω P)) ≃* (mixed P).Aut :=
  (categoricalAut (ω P)).trans (pointwise P)

variable (K) (n : ℕ)

def autGL : Aut (LaxMonoidalFunctor.of
    (ω (fun _ : (Fin n → K) ≃ₗ[K] (Fin n → K) => True))) ≃*
    Matrix.GeneralLinearGroup (Fin n) K :=
  (comparison _).trans (reconstructGL K n)

def autSL : Aut (LaxMonoidalFunctor.of (ω (volume K n))) ≃*
    Matrix.SpecialLinearGroup (Fin n) K :=
  (comparison _).trans (reconstructSL K n)

def autSp : Aut (LaxMonoidalFunctor.of (ω (symp K n))) ≃*
    Matrix.symplecticGroup (Fin n) K :=
  (comparison _).trans (reconstructSp K n)

end Mixed

end LanglandsGaloisGeo.HasseArfSatake.Tannaka
