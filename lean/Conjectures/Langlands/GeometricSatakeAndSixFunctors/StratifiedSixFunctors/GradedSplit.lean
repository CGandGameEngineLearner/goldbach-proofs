import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedSpace


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Average a linear map over the finitely many homogeneous summands. -/
def block (g : X.V ⟶ Y.V) : X ⟶ Y :=
  let f : X.V →ₗ[k] Y.V := ∑ c ∈ X.grades, (Y.pr c).comp (g.hom.comp (X.pr c))
  ⟨ModuleCat.ofHom f,fun d z => by
    change Y.pr d (f z) = f (X.pr d z)
    simp only [f,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Y.orthogonal,X.orthogonal]
    by_cases h : c = d
    · simp [h]
    simp [h,Ne.symm h]⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem block_apply (g : X.V ⟶ Y.V) (z : X.V) :
    arrow (block (X := X) (Y := Y) g) z = ∑ c ∈ X.grades, Y.pr c (g (X.pr c z)) :=
  LinearMap.sum_apply _ _ _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def split (f : X ⟶ Y) : Y ⟶ X := block (Periodic.sec (arrow f))

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem split_spec (f : X ⟶ Y) (z : X.V) :
    arrow f (arrow (split f) (arrow f z)) = arrow f z := by
  rw [split,block_apply,map_sum]
  refine Eq.trans ?_ (Y.complete _)
  apply Finset.sum_congr rfl
  intro c _
  rw [← comm,comm f c z,Periodic.sec_spec,← comm f c z,Y.orthogonal,ite_eq_left rfl]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem split_id (f : X ⟶ Y) : f ≫ split f ≫ f = f :=
  eval_ext (split_spec f)

end Graded

end LFInfra.StratifiedSixFunctors
end
