import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedHeart
import Mathlib.LinearAlgebra.TensorProduct.Basis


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
/-- Convolution on finite support, including addition of cohomological degrees. -/
abbrev tensor (X Y : Space k Λ) : Space k Λ where
  V := X.V ⊗ Y.V
  I := X.I × Y.I
  b := X.b.tensorProduct Y.b
  wt i := X.wt i.1 + Y.wt i.2

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev line (k : Type) [Field k] (c : Colour Λ) : Space k Λ where
  V := ModuleCat.of k k
  I := Unit
  b := Basis.singleton _ _
  wt _ := c

section
omit [AddCommGroup Λ]
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Space.Pure.smul {c} {z : X.V} (h : X.Pure c z) (a : k) :
    X.Pure c (a • z) := by rw [Pure,map_smul,show X.pr c z = z from h]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pure_zero (X : Space k Λ) (c : Colour Λ) : X.Pure c 0 := map_zero _
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pure_sum {ι : Type} (s : Finset ι) {c} (f : ι → X.V)
    (h : ∀ i ∈ s, X.Pure c (f i)) : X.Pure c (∑ i ∈ s, f i) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl h)

end

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Space.Pure.tensor {a b} {x : X.V} {y : Y.V} (h : X.Pure a x) (l : Y.Pure b y) :
    (Graded.tensor X Y).Pure (a+b) (x ⊗ₜ[k] y) := by
  rw [← X.b.sum_repr x,← Y.b.sum_repr y]
  rw [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  refine pure_sum (X := Graded.tensor X Y) _ _ (fun i _ =>
    pure_sum (X := Graded.tensor X Y) _ _ fun j _ => ?_)
  by_cases p : X.wt i = a
  · by_cases q : Y.wt j = b
    · subst a b
      have t := (Graded.tensor X Y).pure_b (i,j)
      change (Graded.tensor X Y).Pure (X.wt i + Y.wt j) (X.b.tensorProduct Y.b (i,j)) at t
      rw [Basis.tensorProduct_apply] at t
      rw [← TensorProduct.smul_tmul',TensorProduct.tmul_smul]
      exact (t.smul (Y.b.repr y j)).smul (X.b.repr x i)
    rw [l.coord j q,zero_smul,TensorProduct.tmul_zero]
    exact pure_zero _ _
  rw [h.coord i p,zero_smul,TensorProduct.zero_tmul]
  exact pure_zero _ _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tensor_basis (i : X.I) (j : Y.I) :
    (tensor X Y).b (i,j) = X.b i ⊗ₜ[k] Y.b j := Basis.tensorProduct_apply _ _ _ _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def tensorMap {A B : Space k Λ} (f : X ⟶ A) (g : Y ⟶ B) : tensor X Y ⟶ tensor A B :=
  ⟨arrow f ⊗ₘ arrow g,maps_basis _ fun ⟨i,j⟩ => by
    rw [tensor_basis,tensorHom_tmul]
    exact (pure_map f (X.pure_b i)).tensor (pure_map g (Y.pure_b j))⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def liftIso (e : X.V ≅ Y.V) (m : e.hom ∈ Maps X Y) : X ≅ Y where
  hom := ⟨e.hom,m⟩
  inv := ⟨e.inv,fun c z => by
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    have t (a : Y.V) : e.hom (e.inv a) = a :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) a
    rw [← m c,t,t]⟩
  hom_inv_id := ext e.hom_inv_id
  inv_hom_id := ext e.inv_hom_id

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def assoc (X Y Z : Space k Λ) : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) := by
  refine liftIso (α_ X.V Y.V Z.V) (maps_basis _ fun ⟨⟨i,j⟩,l⟩ => ?_)
  rw [tensor_basis,tensor_basis,ModuleCat.MonoidalCategory.associator_hom_apply]
  change (tensor X (tensor Y Z)).Pure (X.wt i + Y.wt j + Z.wt l) _
  rw [add_assoc]
  exact (X.pure_b i).tensor ((Y.pure_b j).tensor (Z.pure_b l))

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def leftUnit (X : Space k Λ) : tensor (line k 0) X ≅ X := by
  refine liftIso (λ_ X.V) (maps_basis _ fun ⟨_,i⟩ => ?_)
  rw [tensor_basis,ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change X.Pure (0 + X.wt i) _
  rw [zero_add]
  exact (X.pure_b i).smul _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def rightUnit (X : Space k Λ) : tensor X (line k 0) ≅ X := by
  refine liftIso (ρ_ X.V) (maps_basis _ fun ⟨i,_⟩ => ?_)
  rw [tensor_basis,ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  change X.Pure (X.wt i + 0) _
  rw [add_zero]
  exact (X.pure_b i).smul _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def braid (X Y : Space k Λ) : tensor X Y ≅ tensor Y X := by
  refine liftIso (β_ X.V Y.V) (maps_basis _ fun ⟨i,j⟩ => ?_)
  rw [tensor_basis,ModuleCat.MonoidalCategory.braiding_hom_apply]
  change (tensor Y X).Pure (X.wt i + Y.wt j) _
  rw [add_comm]
  exact (Y.pure_b j).tensor (X.pure_b i)
end Graded

end LFInfra.StratifiedSixFunctors
end
