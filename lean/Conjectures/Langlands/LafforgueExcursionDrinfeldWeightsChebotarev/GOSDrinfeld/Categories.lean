
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Descent
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-! # The two categories of finite-monodromy objects

Morphisms on the descent side have the induced category structure. The
generator test below identifies them intrinsically before using fullness.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open CategoryTheory
universe u v w
variable {ι : Type*} {W : ι → Type*} [∀ i, Group (W i)] [Fintype ι] [DecidableEq ι]
  (D : ∀ i, Weil (W i)) (C : Type u) [Category.{v} C]

def finiteImage (C : Type u) [Category.{v} C] (H : Type*) [Group H] :
    ObjectProperty (Action C H) := fun A => (Set.range A.ρ).Finite

abbrev Products := (finiteImage C (∀ i, W i)).FullSubcategory

structure PartialObject (D : ∀ i, Weil (W i)) (C : Type u) [Category.{v} C] where
  obj : C
  legs : Legs D (End obj)

def descend (A : PartialObject D C) : Products (W := W) C :=
  ⟨⟨A.obj, A.legs.action⟩, A.legs.finite_action⟩

abbrev Equivariant := InducedCategory (Products (W := W) C) (descend D C)

section Morphisms
variable {D C} (A B : PartialObject D C)

def respects (f : A.obj ⟶ B.obj) (x : ∀ i, W i) : Prop :=
  (A.legs.action x).asHom ≫ f = f ≫ (B.legs.action x).asHom

def compatible (f : A.obj ⟶ B.obj) : Prop :=
  (∀ i x, ((A.legs.data i).geom x).asHom ≫ f = f ≫ ((B.legs.data i).geom x).asHom) ∧
  (∀ i z, ((A.legs.data i).phase z).asHom ≫ f = f ≫ ((B.legs.data i).phase z).asHom)

omit [DecidableEq ι] in
theorem respects_mul (f : A.obj ⟶ B.obj) (x y : ∀ i, W i)
    (hx : respects A B f x) (hy : respects A B f y) : respects A B f (x * y) := by
  unfold respects at *
  rw [map_mul, map_mul, End.mul_asHom, End.mul_asHom, Category.assoc, hx,
    ← Category.assoc, hy, Category.assoc]

theorem generator_test (f : A.obj ⟶ B.obj) :
    (∀ x, respects A B f x) ↔ compatible A B f := by
  constructor
  · intro h
    constructor
    · intro i x
      simpa only [respects, Legs.single, Weil.Datum.on_geom] using h (Pi.mulSingle i x.val)
    · intro i z
      simpa only [respects, Legs.single, Weil.Datum.on_phase] using h (Pi.mulSingle i ((D i).lift z))
  · intro h w
    rw [← Finset.noncommProd_mulSingle w]
    refine Finset.noncommProd_induction _ _ _ (respects A B f) (respects_mul A B f)
      (by simp [respects]) ?_
    intro i _
    change respects A B f (MonoidHom.mulSingle W i (w i))
    rw [← (D i).normal_form (w i), map_mul]
    apply respects_mul
    · simpa only [respects, MonoidHom.mulSingle_apply, Legs.single, Weil.Datum.on_geom]
        using h.1 i ((D i).inertia (w i))
    · simpa only [respects, MonoidHom.mulSingle_apply, Legs.single, Weil.Datum.on_phase]
        using h.2 i ((D i).deg (w i))

def descendMap (f : A.obj ⟶ B.obj) (hf : compatible A B f) :
    descend D C A ⟶ descend D C B :=
  ObjectProperty.homMk ⟨f, (generator_test A B f).mpr hf⟩

def homEquivalence (X Y : Equivariant D C) :
    (X ⟶ Y) ≃ {f : (descend D C X).obj.V ⟶ (descend D C Y).obj.V // compatible X Y f} where
  toFun p := ⟨p.hom.hom.hom, (generator_test X Y _).mp p.hom.hom.comm⟩
  invFun f := InducedCategory.homMk (descendMap X Y f.val f.property)
  left_inv _ := rfl
  right_inv _ := rfl

end Morphisms

theorem descend_surjective : Function.Surjective (descend D C) := by
  rintro ⟨⟨X, r⟩, hr⟩
  refine ⟨⟨X, Legs.restrict D r hr⟩, ?_⟩
  unfold descend
  dsimp only
  congr 2
  exact Legs.action_restrict ..

def drinfeld : Equivariant D C ≌ Products (W := W) C := by
  let F := inducedFunctor (descend D C)
  have : F.EssSurj := Functor.essSurj_of_surj (descend_surjective D C)
  have : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact F.asEquivalence

def finiteSets :
    Equivariant D FintypeCat.{w} ≌ Products (W := W) FintypeCat.{w} :=
  drinfeld D _

def finiteDimensional (k : Type w) [Field k] :
    Equivariant D (FGModuleCat.{w} k) ≌ Products (W := W) (FGModuleCat.{w} k) :=
  drinfeld D _

end LanglandsGaloisGeo.GOSDrinfeld
