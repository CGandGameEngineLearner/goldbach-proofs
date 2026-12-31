
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannFiber
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Comparison with bundled monoidal natural isomorphisms

No choice of coordinates is involved. Passing from a family on fibres
to a monoidal automorphism uses the spanning property of pure tensors.
-/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.Tannaka

universe u v


open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

variable {K : Type u} [Field K] {C : Type v} [Category C] [MonoidalCategory C]
variable (ω : C ⥤ ModuleCat.{u} K) [ω.Monoidal]

/-- Reassemble a monoidal natural isomorphism from its action on vectors. -/
def bundle (a : (Fiber.ofFunctor ω).Aut) :
    Aut (LaxMonoidalFunctor.of ω) := by
  refine .of (LaxMonoidalFunctor.isoOfComponents (fun X => (a.val X).toModuleIso) ?_ ?_ ?_)
  · intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact a.property.1 X Y (ω.map f).hom ⟨f, rfl⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact a.property.2.1
  · intro X Y
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_tensorHom,
      LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
    exact a.property.2.2 X Y x y

/-- Evaluation of a bundled isomorphism on a fibre. -/
def linearComponent (a : Aut (LaxMonoidalFunctor.of ω)) (X : C) : ω.obj X ≅ ω.obj X where
  hom := a.asIso.hom.hom.app X
  inv := a.asIso.inv.hom.app X
  hom_inv_id := congrArg (fun f : LaxMonoidalFunctor.of ω ⟶ LaxMonoidalFunctor.of ω =>
    f.hom.app X) a.asIso.hom_inv_id
  inv_hom_id := congrArg (fun f : LaxMonoidalFunctor.of ω ⟶ LaxMonoidalFunctor.of ω =>
    f.hom.app X) a.asIso.inv_hom_id

/-- The canonical equivalence with Mathlib's group of tensor automorphisms. -/
def categoricalAut : Aut (LaxMonoidalFunctor.of ω) ≃* (Fiber.ofFunctor ω).Aut where
  toFun a := by
    refine ⟨fun X => (linearComponent ω a X).toLinearEquiv, ?_, ?_, ?_⟩
    · rintro X Y f ⟨b, rfl⟩ x
      exact CategoryTheory.congr_fun (a.asIso.hom.hom.naturality b) x
    · intro r
      exact CategoryTheory.congr_fun a.asIso.hom.isMonoidal.unit r
    · intro X Y x y
      have e := congrArg ModuleCat.Hom.hom (a.asIso.hom.isMonoidal.tensor X Y)
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_tensorHom] at e
      have h := LinearMap.congr_fun e (x ⊗ₜ[K] y)
      exact h
  invFun := bundle ω
  left_inv _ := by
    apply Aut.ext
    apply Iso.ext
    apply LaxMonoidalFunctor.hom_ext
    apply NatTrans.ext
    funext X
    rfl
  right_inv _ := by
    apply Subtype.ext
    funext X
    exact LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := by
    apply Subtype.ext
    funext X
    exact LinearEquiv.ext fun _ => rfl

end LanglandsGaloisGeo.HasseArfSatake.Tannaka
