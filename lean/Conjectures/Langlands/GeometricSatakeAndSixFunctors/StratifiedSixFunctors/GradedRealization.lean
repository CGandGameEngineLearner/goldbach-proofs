import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedAction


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

variable {H : Type} [Monoid H]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A family of scalar monoid representations, multiplicative in the weight. -/
structure Pairing (k Λ H : Type) [Field k] [AddCommGroup Λ] [Monoid H] where
  χ : Λ → H →* k
  unit : ∀ g, χ 0 g = 1
  mul : ∀ a b g, χ (a+b) g = χ a g * χ b g

namespace Pairing
open Eigen
variable (p : Pairing k Λ H)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev value (c : Colour Λ) := p.χ c.2
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev F := realize p.value

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def one : 𝟙_ (FDRep k H) ≅ p.F.obj (𝟙_ (Space k Λ)) :=
  Action.mkIso (Iso.refl _) fun g => by
    apply FGModuleCat.hom_ext
    apply (line k (0 : Colour Λ)).b.ext
    intro i
    change (line k (0 : Colour Λ)).b i =
      act p.value (line k (0 : Colour Λ)) g ((line k (0 : Colour Λ)).b i)
    rw [act_b,show p.value ((line k (0 : Colour Λ)).wt i) g = 1 from p.unit g,one_smul]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def product (X Y : Space k Λ) : p.F.obj X ⊗ p.F.obj Y ≅ p.F.obj (X ⊗ Y) :=
  Action.mkIso (Iso.refl _) fun g => by
    apply FGModuleCat.hom_ext
    apply (tensor X Y).b.ext
    rintro ⟨i,j⟩
    change TensorProduct.map (act p.value X g) (act p.value Y g) ((tensor X Y).b (i,j)) =
      act p.value (tensor X Y) g ((tensor X Y).b (i,j))
    rw [act_b,tensor_basis,TensorProduct.map_tmul,act_b,act_b,
      ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,← mul_smul]
    exact congrArg (· • (X.b i ⊗ₜ[k] Y.b j)) (p.mul _ _ g).symm

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def strong : p.F.CoreMonoidal where
  εIso := p.one
  μIso := p.product
  μIso_hom_natural_left := by intros; exact Action.Hom.ext rfl
  μIso_hom_natural_right := by intros; exact Action.Hom.ext rfl
  associativity X Y Z := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply ((tensor (tensor X Y) Z).b).ext
    rintro ⟨⟨i,j⟩,l⟩
    rw [tensor_basis,tensor_basis]
    rfl
  left_unitality X := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply ((tensor (line k (0 : Colour Λ)) X).b).ext
    rintro ⟨i,j⟩
    rw [tensor_basis]
    rfl
  right_unitality X := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply ((tensor X (line k (0 : Colour Λ))).b).ext
    rintro ⟨i,j⟩
    rw [tensor_basis]
    rfl

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev onHeart : Heart k Λ ⥤ FDRep k H := (t k Λ).heart.ι ⋙ p.F

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance heartMonoidal : p.onHeart.Monoidal :=
  letI := p.strong.toMonoidal
  inferInstanceAs ((t k Λ).heart.ι ⋙ p.F).Monoidal

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem heartFaithful : p.onHeart.Faithful :=
  letI : p.F.Faithful := injective p.value
  inferInstanceAs ((t k Λ).heart.ι ⋙ p.F).Faithful
end Pairing
end Graded

end LFInfra.StratifiedSixFunctors
end
