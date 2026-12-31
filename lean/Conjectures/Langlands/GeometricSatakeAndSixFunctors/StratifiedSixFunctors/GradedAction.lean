import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedClosed
import Mathlib.RepresentationTheory.Character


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
open MonoidalCategory
variable {H : Type} [Monoid H]

namespace Eigen
variable (χ : Colour Λ → H →* k) (X : Space k Λ)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def act (g : H) : Module.End k X.V :=
  X.b.constr k fun i => χ (X.wt i) g • X.b i

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem act_b (g : H) (i : X.I) : act χ X g (X.b i) = χ (X.wt i) g • X.b i := by
  rw [act,Basis.constr_basis]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem scalar (g : H) {c} {x : X.V} (h : X.Pure c x) :
    act χ X g x = χ c g • x := by
  rw [← X.b.sum_repr x,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases u : X.wt i = c
  · rw [map_smul,act_b,u,smul_comm]
  rw [h.coord i u,zero_smul,map_zero,smul_zero]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def rep : Representation k H X.V where
  toFun := act χ X
  map_one' := X.b.ext fun i => by rw [act_b,map_one,one_smul]; rfl
  map_mul' g h := X.b.ext fun i => by
    change act χ X (g*h) (X.b i) = act χ X g (act χ X h (X.b i))
    rw [act_b,act_b,map_smul,act_b,map_mul,mul_smul,smul_comm]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def obj : FDRep k H := letI := X.finite; FDRep.of (rep χ X)

variable {X}
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def morphism (f : X ⟶ Y) : obj χ X ⟶ obj χ Y where
  hom := InducedCategory.homMk (arrow f)
  comm g := by
    apply FGModuleCat.hom_ext
    apply X.b.ext
    intro i
    change arrow f (act χ X g (X.b i)) = act χ Y g (arrow f (X.b i))
    rw [act_b,map_smul,scalar χ Y g (pure_map f (X.pure_b i))]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def realize : Space k Λ ⥤ FDRep k H where
  obj := obj χ
  map := morphism χ
  map_id _ := Action.Hom.ext rfl
  map_comp _ _ := Action.Hom.ext rfl

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem injective : (realize χ).Faithful :=
  ⟨fun h => ext (congrArg (fun f => f.hom.hom) h)⟩
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem linear : (realize χ).Additive :=
  ⟨fun {_ _ _ _} => Action.Hom.ext rfl⟩

end Eigen
end Graded

end LFInfra.StratifiedSixFunctors
end
