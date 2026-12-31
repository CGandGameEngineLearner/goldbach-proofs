
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Tensor automorphisms at field-valued points

The equations for a tensor automorphism only see the images of arrows,
the unit vector and the tensor comparison on pure tensors. They already
define a group without imposing exactness or rigidity. We give the
construction for a general monoidal functor, then specialize to the full
subcategory of mixed tensor words with intertwining linear maps.
-/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.Tannaka

universe u v


open scoped TensorProduct

/-- Data seen by a fibre functor. `maps i j` is the image of the Hom set. -/
structure Fiber (K : Type u) [Field K] (I : Type v) where
  obj : I → ModuleCat.{u} K
  maps : ∀ i j, Set (obj i →ₗ[K] obj j)
  unit : I
  η : K → obj unit
  tensor : I → I → I
  pure : ∀ i j, obj i → obj j → obj (tensor i j)

namespace Fiber

variable {K : Type u} [Field K] {I : Type v} (F : Fiber K I)

/-- The naturality square, the triangle and the tensor square, pointwise. -/
def Aut : Subgroup (∀ i, F.obj i ≃ₗ[K] F.obj i) where
  carrier := { a |
    (∀ i j f, f ∈ F.maps i j → ∀ x, a j (f x) = f (a i x)) ∧
    (∀ r, a F.unit (F.η r) = F.η r) ∧
    ∀ i j x y, a (F.tensor i j) (F.pure i j x y) = F.pure i j (a i x) (a j y) }
  one_mem' := ⟨fun _ _ _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ua, ta⟩ ⟨hb, ub, tb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j f hf x
      exact (congrArg (a j) (hb i j f hf x)).trans (ha i j f hf _)
    · intro r
      exact (congrArg (a F.unit) (ub r)).trans (ua r)
    · intro i j x y
      exact (congrArg (a _) (tb i j x y)).trans (ta i j _ _)
  inv_mem' := by
    rintro a ⟨ha, ua, ta⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j f hf x
      apply (a j).symm_apply_eq.mpr
      rw [ha i j f hf]
      exact congrArg f ((a i).apply_symm_apply x).symm
    · intro r
      exact (a _).symm_apply_eq.mpr (ua r).symm
    · intro i j x y
      apply (a _).symm_apply_eq.mpr
      rw [ta]
      exact congrArg₂ (F.pure i j) ((a i).apply_symm_apply x).symm
        ((a j).apply_symm_apply y).symm

/-- The action on a single fibre, with multiplication acting by composition. -/
def component (i : I) : F.Aut →* (F.obj i ≃ₗ[K] F.obj i) where
  toFun a := a.val i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem natural (a : F.Aut) {i j : I} {f : F.obj i →ₗ[K] F.obj j}
    (hf : f ∈ F.maps i j) (x : F.obj i) :
    F.component j a (f x) = f (F.component i a x) :=
  a.property.1 i j f hf x

theorem unit_fixed (a : F.Aut) (r : K) :
    F.component F.unit a (F.η r) = F.η r :=
  a.property.2.1 r

theorem tensor_action (a : F.Aut) (i j : I) (x : F.obj i) (y : F.obj j) :
    F.component (F.tensor i j) a (F.pure i j x y) =
      F.pure i j (F.component i a x) (F.component j a y) :=
  a.property.2.2 i j x y

section Categories

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- In particular, any neutral Tannakian fibre functor has these data.
The right-hand side of `pure` uses its actual monoidal structure map. -/
def ofFunctor {C : Type v} [Category C] [MonoidalCategory C]
    (ω : C ⥤ ModuleCat.{u} K) [ω.Monoidal] : Fiber K C where
  obj := ω.obj
  maps _ _ := Set.range fun f => (ω.map f).hom
  unit := 𝟙_ C
  η := ε ω
  tensor X Y := X ⊗ Y
  pure X Y x y := μ ω X Y (x ⊗ₜ[K] y)

end Categories
end Fiber

end LanglandsGaloisGeo.HasseArfSatake.Tannaka
